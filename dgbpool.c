/*
 * dgbpool.c - DGB SHA256d Solo Mining Pool with Web Dashboard
 *
 * Public solo mining pool: block finder gets 99%, pool takes 1% fee.
 * Each miner authenticates as DGB_ADDRESS.workername.
 * Per-client coinbase outputs ensure direct payout to finder.
 *
 * Compile:
 *   gcc -O2 -o dgbpool dgbpool.c -lcurl -lpthread -lssl -lcrypto -lm -lsqlite3
 *
 * Usage:
 *   ./dgbpool <rpc_host> <rpc_port> <rpc_user> <rpc_pass> [stratum_port] [http_port] [db_path]
 *
 * Example:
 *   ./dgbpool 127.0.0.1 14022 dgbrpc dgbrpcpass 3333 8080 pool.db
 *
 * Features:
 *   - Full getblocktemplate integration for DigiByte SHA256d
 *   - Per-miner coinbase: 99% to finder, 1% pool fee
 *   - SQLite tracking of shares, blocks, workers
 *   - HTTP dashboard + JSON API on configurable port
 *   - Vardiff, BIP310 version rolling, segwit support
 *   - Block confirmation tracking
 *   - API compatible with miningpoolstats.stream
 */

#include <ctype.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <stdarg.h>
#include <unistd.h>
#include <errno.h>
#include <time.h>
#include <math.h>
#include <pthread.h>
#include <signal.h>
#include <sys/socket.h>
#include <sys/time.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <arpa/inet.h>
#include <openssl/sha.h>
#include <openssl/ripemd.h>
#include <curl/curl.h>
#include <sqlite3.h>

/* ─── DigiByte protocol constants ─────────────────────────────────────────── */
#define DGB_BLOCK_VERSION_ALGO      (15 << 8)
#define DGB_BLOCK_VERSION_SHA256D   (2 << 8)
#define DGB_VERSIONBITS_TOP_BITS    0x20000000UL
#define DGB_VERSIONBITS_TOP_MASK    0xF0000000UL
#define DGB_VERSION_ROLLING_MASK    0x1fffe000UL

/* ─── tunables ────────────────────────────────────────────────────────────── */
#define BLOCKSIG          "/mined by afflicted.sh/"
#define MAX_CLIENTS       256
#define EXTRANONCE1_BYTES 4
#define EXTRANONCE2_BYTES 4
#define POLL_MS           500
#define VARDIFF_TARGET_S  15.0
#define VARDIFF_MIN       1024.0
#define VARDIFF_MAX       16384.0
#define VARDIFF_ADJUST    0.25
#define MAX_TXN           4096
#define RECV_BUF_SIZE     16384
#define MAX_TX_HEX        65536
#define DUP_RING_SIZE     128
#define NTIME_MAX_FUTURE  7200
#define TMPL_REFRESH_S    30
#define POOL_FEE_PCT      1
#define CONFIRM_THRESHOLD 100
#define HTTP_MAX_RESP     (256 * 1024)

/* ─── Pool fee address (hardcoded) ────────────────────────────────────────── */
#define POOL_FEE_ADDR "DKgKE3VkvzQ9gAFUboanjPMVJinCNgQxgU"

/* ─── types ───────────────────────────────────────────────────────────────── */
typedef uint8_t  u8;
typedef uint16_t u16;
typedef uint32_t u32;
typedef uint64_t u64;

typedef struct {
    int    fd;
    int    active;
    int    subscribed;
    int    authorized;
    char   extranonce1[EXTRANONCE1_BYTES * 2 + 1];
    char   worker[128];
    double diff;
    double share_time_sum;
    int    share_count;
    time_t last_share;
    char   recv_buf[RECV_BUF_SIZE];
    int    recv_len;
    u64    accepted;
    u64    rejected;
    u64    dup_ring[DUP_RING_SIZE];
    int    dup_ring_idx;
    pthread_t tid;
    /* Pool extensions */
    char   miner_addr[64];
    char   miner_pkscript[70];
    int    addr_valid;
    char   ip_addr[INET_ADDRSTRLEN];
} client_t;

typedef struct {
    char   job_id[16];
    char   stratum_prevhash[65];
    u8     header_prevhash[32];
    char   coinb1[2048];
    /* coinb2 removed - built per-client */
    char   merkle_branch[64][65];
    int    merkle_count;
    char   version_hex[9];
    u32    version_le;
    char   nbits_hex[9];
    u32    nbits_le;
    char   ntime_hex[9];
    u32    ntime_le;
    u32    mintime;
    u32    height;
    u64    coinbasevalue;
    int    clean;
    char   witness_commitment[80];
    int    has_witness_commitment;
    int    txcount;
    char   (*tx_data)[MAX_TX_HEX];
    u8     (*tx_hash)[32];
} job_t;

/* ─── globals ─────────────────────────────────────────────────────────────── */
static char     g_rpc_host[128];
static int      g_rpc_port;
static char     g_rpc_user[128];
static char     g_rpc_pass[256];
static int      g_stratum_port = 3333;
static int      g_http_port = 8080;
static char     g_db_path[256] = "pool.db";

/* Fee address pre-computed */
static char     g_fee_pkscript[70];

static pthread_mutex_t g_job_lock = PTHREAD_MUTEX_INITIALIZER;
static pthread_mutex_t g_cli_lock = PTHREAD_MUTEX_INITIALIZER;
static job_t   *g_job = NULL;
static char     g_best_prev[65];

#define JOB_HISTORY_SIZE 8
static job_t   *g_job_history[JOB_HISTORY_SIZE];
static int      g_job_history_idx = 0;
static time_t   g_last_tmpl_time = 0;

static client_t g_clients[MAX_CLIENTS];
static u32      g_extranonce_counter = 0;

/* SQLite */
static sqlite3 *g_db = NULL;
static pthread_mutex_t g_db_lock = PTHREAD_MUTEX_INITIALIZER;

/* ─── statistics ──────────────────────────────────────────────────────────── */
static volatile u64 g_shares_accepted = 0;
static volatile u64 g_shares_rejected = 0;
static volatile u64 g_shares_stale    = 0;
static volatile u64 g_shares_duplicate= 0;
static volatile u64 g_blocks_found    = 0;
static volatile u64 g_blocks_accepted = 0;
#define BLOCK_LOG_SIZE 64
static volatile u32 g_found_heights[BLOCK_LOG_SIZE];
static volatile u32 g_accepted_heights[BLOCK_LOG_SIZE];
static volatile double g_best_diff    = 0;
static volatile u32   g_net_nbits    = 0;
static time_t       g_start_time      = 0;

/* Forward declarations */
static void print_stats(void);
static void dump_stats_and_exit(int sig);
static void db_record_share(const char *addr, const char *worker, double diff, u32 height);
static void db_record_block(u32 height, const char *hash, const char *addr,
                             const char *worker, u64 reward, u64 fee);
static void db_update_worker(const char *addr, const char *worker, double diff, int accepted);

/* ─── logging ─────────────────────────────────────────────────────────────── */
#define C_RESET   "\033[0m"
#define C_RED     "\033[1;31m"
#define C_GREEN   "\033[1;32m"
#define C_YELLOW  "\033[1;33m"
#define C_CYAN    "\033[1;36m"
#define C_PURPLE  "\033[1;35m"
#define C_WHITE   "\033[0m"

static void pool_log(const char *color, const char *level, const char *fmt, ...) {
    struct timeval tv;
    gettimeofday(&tv, NULL);
    struct tm *tm = localtime(&tv.tv_sec);
    printf("%s[%04d-%02d-%02d %02d:%02d:%02d.%03d] [%s] ",
           color,
           tm->tm_year + 1900, tm->tm_mon + 1, tm->tm_mday,
           tm->tm_hour, tm->tm_min, tm->tm_sec,
           (int)(tv.tv_usec / 1000), level);
    va_list ap;
    va_start(ap, fmt);
    vprintf(fmt, ap);
    va_end(ap);
    printf("%s\n", C_RESET);
    fflush(stdout);
}
#define LOGI(...)       pool_log(C_WHITE,  "INFO ", __VA_ARGS__)
#define LOGE(...)       pool_log(C_RED,    "ERROR", __VA_ARGS__)
#define LOGW(...)       pool_log(C_YELLOW, "WARN ", __VA_ARGS__)
#define LOG_ACCEPT(...) pool_log(C_GREEN,  "SHARE", __VA_ARGS__)
#define LOG_REJECT(...) pool_log(C_RED,    "SHARE", __VA_ARGS__)
#define LOG_TMPL(...)   pool_log(C_CYAN,   "TMPL ", __VA_ARGS__)
#define LOG_BLOCK(...)  pool_log(C_PURPLE, "BLOCK", __VA_ARGS__)
#define LOG_VDIFF(...)  pool_log(C_CYAN,   "VDIFF", __VA_ARGS__)

/* ─── binary / hex helpers ────────────────────────────────────────────────── */
static int hexval(char c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    if (c >= 'A' && c <= 'F') return c - 'A' + 10;
    return -1;
}

static void bin2hex(const u8 *b, size_t n, char *h) {
    static const char hx[] = "0123456789abcdef";
    for (size_t i = 0; i < n; i++) {
        h[i * 2]     = hx[b[i] >> 4];
        h[i * 2 + 1] = hx[b[i] & 0xf];
    }
    h[n * 2] = '\0';
}

static int hex2bin(const char *h, u8 *b, size_t maxn) {
    size_t slen = strlen(h);
    size_t n = slen / 2;
    if (n > maxn) n = maxn;
    for (size_t i = 0; i < n; i++) {
        int hi = hexval(h[i * 2]);
        int lo = hexval(h[i * 2 + 1]);
        if (hi < 0 || lo < 0) return -1;
        b[i] = (u8)((hi << 4) | lo);
    }
    return (int)n;
}

static void reverse_bytes(u8 *buf, int len) {
    for (int i = 0; i < len / 2; i++) {
        u8 t = buf[i];
        buf[i] = buf[len - 1 - i];
        buf[len - 1 - i] = t;
    }
}

static void write_le32(u8 *p, u32 v) {
    p[0] = v & 0xff;
    p[1] = (v >> 8) & 0xff;
    p[2] = (v >> 16) & 0xff;
    p[3] = (v >> 24) & 0xff;
}

static void write_le64(u8 *p, u64 v) {
    for (int i = 0; i < 8; i++)
        p[i] = (v >> (i * 8)) & 0xff;
}

static int write_varint(u8 *p, u64 v) {
    if (v < 0xfd) {
        p[0] = (u8)v;
        return 1;
    }
    if (v <= 0xffff) {
        p[0] = 0xfd;
        p[1] = v & 0xff;
        p[2] = (v >> 8) & 0xff;
        return 3;
    }
    if (v <= 0xffffffffULL) {
        p[0] = 0xfe;
        write_le32(p + 1, (u32)v);
        return 5;
    }
    p[0] = 0xff;
    write_le64(p + 1, v);
    return 9;
}

/* ─── SHA256d ─────────────────────────────────────────────────────────────── */
static void sha256d(const u8 *data, size_t n, u8 out[32]) {
    u8 tmp[32];
    SHA256(data, n, tmp);
    SHA256(tmp, 32, out);
}

/* ─── Base58check decode ──────────────────────────────────────────────────── */
static const char B58[] = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";

static int base58check_decode(const char *addr, u8 out25[25]) {
    u8 dec[64];
    memset(dec, 0, sizeof(dec));
    for (int i = 0; addr[i]; i++) {
        const char *p = strchr(B58, addr[i]);
        if (!p) return 0;
        int carry = (int)(p - B58);
        for (int j = 24; j >= 0; j--) {
            carry += 58 * dec[j];
            dec[j] = carry & 0xff;
            carry >>= 8;
        }
        if (carry) return 0;
    }
    u8 chk[32];
    SHA256(dec, 21, chk);
    SHA256(chk, 32, chk);
    if (memcmp(chk, dec + 21, 4) != 0) return 0;
    memcpy(out25, dec, 25);
    return 1;
}

static int addr_to_p2pkh(const char *addr, char *script_hex) {
    u8 dec[25];
    if (!base58check_decode(addr, dec)) return 0;
    if (dec[0] != 0x1e) return 0; /* DGB mainnet P2PKH version byte */
    u8 script[25];
    script[0]  = 0x76; /* OP_DUP */
    script[1]  = 0xa9; /* OP_HASH160 */
    script[2]  = 0x14; /* push 20 bytes */
    memcpy(script + 3, dec + 1, 20);
    script[23] = 0x88; /* OP_EQUALVERIFY */
    script[24] = 0xac; /* OP_CHECKSIG */
    bin2hex(script, 25, script_hex);
    return 1;
}

/* P2SH: OP_HASH160 <20-byte-hash> OP_EQUAL (DGB S... addresses, version 0x3f) */
static int addr_to_p2sh(const char *addr, char *script_hex) {
    u8 dec[25];
    if (!base58check_decode(addr, dec)) return 0;
    if (dec[0] != 0x3f) return 0; /* DGB mainnet P2SH version byte */
    u8 script[23];
    script[0] = 0xa9; /* OP_HASH160 */
    script[1] = 0x14; /* push 20 bytes */
    memcpy(script + 2, dec + 1, 20);
    script[22] = 0x87; /* OP_EQUAL */
    bin2hex(script, 23, script_hex);
    return 1;
}

/* ─── Bech32/Bech32m decode (BIP173/BIP350) ───────────────────────────────── */
static const char *BECH32_CHARSET = "qpzry9x8gf2tvdw0s3jn54khce6mua7l";

static u32 bech32_polymod(const u8 *values, size_t len) {
    const u32 gen[] = {0x3b6a57b2, 0x26508e6d, 0x1ea119fa, 0x3d4233dd, 0x2a1462b3};
    u32 chk = 1;
    for (size_t i = 0; i < len; i++) {
        u32 b = chk >> 25;
        chk = ((chk & 0x1ffffff) << 5) ^ values[i];
        for (int j = 0; j < 5; j++)
            if ((b >> j) & 1) chk ^= gen[j];
    }
    return chk;
}

static int bech32_verify(const char *hrp, const u8 *data, size_t data_len, int *is_m) {
    size_t hrp_len = strlen(hrp);
    size_t total = hrp_len * 2 + 1 + data_len;
    u8 *values = malloc(total);
    size_t p = 0;
    for (size_t i = 0; i < hrp_len; i++) values[p++] = hrp[i] >> 5;
    values[p++] = 0;
    for (size_t i = 0; i < hrp_len; i++) values[p++] = hrp[i] & 0x1f;
    for (size_t i = 0; i < data_len; i++) values[p++] = data[i];
    u32 chk = bech32_polymod(values, p);
    free(values);
    if (chk == 1) { *is_m = 0; return 1; }        /* bech32 */
    if (chk == 0x2bc830a3) { *is_m = 1; return 1; } /* bech32m */
    return 0;
}

/* Convert 5-bit groups to 8-bit bytes */
static int convert_bits(const u8 *in, size_t inlen, int frombits, int tobits,
                        int pad, u8 *out, size_t *outlen) {
    u32 acc = 0;
    int bits = 0;
    size_t o = 0;
    u32 maxv = (1 << tobits) - 1;
    for (size_t i = 0; i < inlen; i++) {
        if (in[i] >> frombits) return 0;
        acc = (acc << frombits) | in[i];
        bits += frombits;
        while (bits >= tobits) {
            bits -= tobits;
            out[o++] = (acc >> bits) & maxv;
        }
    }
    if (pad) {
        if (bits) out[o++] = (acc << (tobits - bits)) & maxv;
    } else if (bits >= frombits || ((acc << (tobits - bits)) & maxv)) {
        return 0;
    }
    *outlen = o;
    return 1;
}

/* Decode bech32 address to witness program. Returns script length or 0 on failure.
 * Supports P2WPKH (v0, 20 bytes), P2WSH (v0, 32 bytes), P2TR (v1, 32 bytes) */
static int addr_to_witness(const char *addr, const char *hrp, char *script_hex) {
    size_t addr_len = strlen(addr);
    size_t hrp_len = strlen(hrp);
    if (addr_len < hrp_len + 7 || addr_len > 90) return 0;

    /* Verify HRP and separator */
    for (size_t i = 0; i < hrp_len; i++) {
        char lo = (addr[i] >= 'A' && addr[i] <= 'Z') ? addr[i] + 32 : addr[i];
        if (lo != hrp[i]) return 0;
    }
    if (addr[hrp_len] != '1') return 0;

    /* Decode data part */
    const char *dp = addr + hrp_len + 1;
    size_t dp_len = addr_len - hrp_len - 1;
    u8 data5[84];
    if (dp_len > sizeof(data5)) return 0;
    for (size_t i = 0; i < dp_len; i++) {
        const char *p = strchr(BECH32_CHARSET, (dp[i] >= 'A' && dp[i] <= 'Z') ? dp[i] + 32 : dp[i]);
        if (!p) return 0;
        data5[i] = (u8)(p - BECH32_CHARSET);
    }

    /* Verify checksum */
    int is_m = 0;
    if (!bech32_verify(hrp, data5, dp_len, &is_m)) return 0;

    /* Witness version is first 5-bit value */
    int witver = data5[0];
    if (witver > 16) return 0;
    /* BIP350: v0 must use bech32, v1+ must use bech32m */
    if (witver == 0 && is_m) return 0;
    if (witver > 0 && !is_m) return 0;

    /* Convert remaining data (minus 6-byte checksum) from 5-bit to 8-bit */
    u8 prog[40];
    size_t prog_len = 0;
    if (!convert_bits(data5 + 1, dp_len - 7, 5, 8, 0, prog, &prog_len)) return 0;
    if (prog_len < 2 || prog_len > 40) return 0;
    /* v0: must be exactly 20 (P2WPKH) or 32 (P2WSH) bytes */
    if (witver == 0 && prog_len != 20 && prog_len != 32) return 0;

    /* Build scriptPubKey: OP_n <push prog_len> <program> */
    u8 script[42];
    script[0] = witver ? (0x50 + witver) : 0x00; /* OP_0 or OP_1..OP_16 */
    script[1] = (u8)prog_len;
    memcpy(script + 2, prog, prog_len);
    bin2hex(script, 2 + prog_len, script_hex);
    return 1;
}

/* Try all address formats: P2PKH (D...), P2SH (S...), bech32 (dgb1...) */
static int addr_to_script(const char *addr, char *script_hex) {
    if (addr_to_p2pkh(addr, script_hex)) return 1;
    if (addr_to_p2sh(addr, script_hex)) return 1;
    if (addr_to_witness(addr, "dgb", script_hex)) return 1;
    return 0;
}

/* ─── Stratum prevhash encoding ───────────────────────────────────────────── */
static void gbt_to_stratum_prevhash(const char *gbt_hex, char *stratum_hex) {
    for (int i = 0; i < 8; i++)
        memcpy(stratum_hex + i * 8, gbt_hex + (7 - i) * 8, 8);
    stratum_hex[64] = '\0';
}

static void prevhash_to_header_bytes(const char *gbt_hex, u8 header_bytes[32]) {
    u8 raw[32];
    hex2bin(gbt_hex, raw, 32);
    for (int i = 0; i < 32; i++)
        header_bytes[i] = raw[31 - i];
}

/* ─── Merkle tree ─────────────────────────────────────────────────────────── */
static void build_merkle_branch(u8 hashes[][32], int n,
                                 u8 branch[][32], int *bcount) {
    *bcount = 0;
    if (n <= 1) return;
    u8 (*work)[32] = malloc((n + 2) * 32);
    for (int i = 0; i < n; i++)
        memcpy(work[i], hashes[i], 32);
    int idx = 0;
    while (n > 1) {
        if (n & 1) {
            memcpy(work[n], work[n - 1], 32);
            n++;
        }
        int sib = idx ^ 1;
        memcpy(branch[*bcount], work[sib], 32);
        (*bcount)++;
        for (int i = 0; i < n; i += 2) {
            u8 cat[64];
            memcpy(cat, work[i], 32);
            memcpy(cat + 32, work[i + 1], 32);
            sha256d(cat, 64, work[i / 2]);
        }
        idx /= 2;
        n /= 2;
    }
    free(work);
}

static void merkle_root_from_branch(const u8 cb_hash[32],
                                     u8 branch[][32], int bcount,
                                     u8 root[32]) {
    u8 cur[32];
    memcpy(cur, cb_hash, 32);
    for (int i = 0; i < bcount; i++) {
        u8 cat[64];
        memcpy(cat, cur, 32);
        memcpy(cat + 32, branch[i], 32);
        sha256d(cat, 64, cur);
    }
    memcpy(root, cur, 32);
}

/* ─── CURL / JSON-RPC ─────────────────────────────────────────────────────── */
typedef struct {
    char  *data;
    size_t len;
    size_t cap;
} cbuf_t;

static size_t curl_write_cb(void *p, size_t sz, size_t nmemb, void *ud) {
    cbuf_t *b = (cbuf_t *)ud;
    size_t add = sz * nmemb;
    if (b->len + add >= b->cap) {
        b->cap = (b->len + add) * 2 + 1;
        b->data = realloc(b->data, b->cap);
    }
    memcpy(b->data + b->len, p, add);
    b->len += add;
    b->data[b->len] = '\0';
    return add;
}

static char *rpc_call(const char *method, const char *params) {
    CURL *c = curl_easy_init();
    if (!c) return NULL;
    char url[256];
    snprintf(url, sizeof(url), "http://%s:%d/", g_rpc_host, g_rpc_port);
    size_t post_sz = strlen(method) + strlen(params) + 128;
    char *post = malloc(post_sz);
    snprintf(post, post_sz,
             "{\"jsonrpc\":\"1.0\",\"id\":\"s\",\"method\":\"%s\",\"params\":%s}",
             method, params);
    char up[512];
    snprintf(up, sizeof(up), "%s:%s", g_rpc_user, g_rpc_pass);
    cbuf_t buf = { NULL, 0, 0 };
    struct curl_slist *hdrs = curl_slist_append(NULL, "Content-Type: text/plain");
    curl_easy_setopt(c, CURLOPT_URL, url);
    curl_easy_setopt(c, CURLOPT_USERPWD, up);
    curl_easy_setopt(c, CURLOPT_POSTFIELDS, post);
    curl_easy_setopt(c, CURLOPT_HTTPHEADER, hdrs);
    curl_easy_setopt(c, CURLOPT_WRITEFUNCTION, curl_write_cb);
    curl_easy_setopt(c, CURLOPT_WRITEDATA, &buf);
    curl_easy_setopt(c, CURLOPT_TIMEOUT, 30L);
    curl_easy_setopt(c, CURLOPT_NOSIGNAL, 1L);
    CURLcode res = curl_easy_perform(c);
    curl_slist_free_all(hdrs);
    curl_easy_cleanup(c);
    free(post);
    if (res != CURLE_OK) {
        free(buf.data);
        return NULL;
    }
    return buf.data;
}

/* ─── JSON helpers ────────────────────────────────────────────────────────── */
static const char *json_skip_ws(const char *p) {
    while (*p == ' ' || *p == '\n' || *p == '\r' || *p == '\t') p++;
    return p;
}

static const char *json_skip_value(const char *p) {
    p = json_skip_ws(p);
    if (*p == '"') {
        p++;
        while (*p && *p != '"') {
            if (*p == '\\') p++;
            p++;
        }
        if (*p == '"') p++;
        return p;
    }
    if (*p == '{') {
        int depth = 1; p++;
        while (*p && depth > 0) {
            if (*p == '{') depth++;
            else if (*p == '}') depth--;
            else if (*p == '"') {
                p++;
                while (*p && *p != '"') { if (*p == '\\') p++; p++; }
            }
            p++;
        }
        return p;
    }
    if (*p == '[') {
        int depth = 1; p++;
        while (*p && depth > 0) {
            if (*p == '[') depth++;
            else if (*p == ']') depth--;
            else if (*p == '"') {
                p++;
                while (*p && *p != '"') { if (*p == '\\') p++; p++; }
            }
            p++;
        }
        return p;
    }
    while (*p && *p != ',' && *p != '}' && *p != ']' && *p != ' '
           && *p != '\n' && *p != '\r' && *p != '\t')
        p++;
    return p;
}

static const char *json_find_key(const char *json, const char *key) {
    if (!json) return NULL;
    json = json_skip_ws(json);
    if (*json != '{') return NULL;
    const char *p = json + 1;
    while (1) {
        p = json_skip_ws(p);
        if (*p == '}' || !*p) return NULL;
        if (*p == ',') { p++; continue; }
        if (*p != '"') return NULL;
        p++;
        const char *kstart = p;
        while (*p && *p != '"') {
            if (*p == '\\') p++;
            p++;
        }
        int klen = (int)(p - kstart);
        if (*p == '"') p++;
        p = json_skip_ws(p);
        if (*p != ':') return NULL;
        p++;
        p = json_skip_ws(p);
        if ((int)strlen(key) == klen && memcmp(kstart, key, klen) == 0)
            return p;
        p = json_skip_value(p);
    }
}

static int json_get_string(const char *json, const char *key, char *out, int osz) {
    const char *v = json_find_key(json, key);
    if (!v || *v != '"') return 0;
    v++;
    int i = 0;
    while (*v && *v != '"' && i < osz - 1) {
        if (*v == '\\') { v++; if (!*v) break; }
        out[i++] = *v++;
    }
    out[i] = '\0';
    return 1;
}

static int json_get_number(const char *json, const char *key, char *out, int osz) {
    const char *v = json_find_key(json, key);
    if (!v) return 0;
    if (*v == '"')
        return json_get_string(json, key, out, osz);
    int i = 0;
    while (*v && *v != ',' && *v != '}' && *v != ']' && *v != ' '
           && *v != '\n' && *v != '\r' && i < osz - 1)
        out[i++] = *v++;
    out[i] = '\0';
    return i > 0;
}

static const char *json_get_array(const char *json, const char *key) {
    const char *v = json_find_key(json, key);
    if (!v || *v != '[') return NULL;
    return v;
}

static const char *json_array_obj(const char *arr, int idx) {
    if (!arr || *arr != '[') return NULL;
    const char *p = arr + 1;
    int cur = 0;
    while (1) {
        p = json_skip_ws(p);
        if (*p == ']' || !*p) return NULL;
        if (*p == ',') { p++; continue; }
        if (*p == '{') {
            if (cur == idx) return p;
            p = json_skip_value(p);
            cur++;
        } else {
            p = json_skip_value(p);
            cur++;
        }
    }
}

static const char *json_find_result(const char *resp) {
    return json_find_key(resp, "result");
}

/* ─── Coinbase builder (split: shared coinb1 + per-client coinb2) ─────────
 *
 * coinb1 = version + vin_count + prevout + scriptSig_len + height_push + blocksig
 *   (shared across all clients, extranonce inserted after)
 *
 * coinb2 = sequence + vout_count + outputs + locktime
 *   (per-client: 99% to finder, 1% to pool fee address)
 */
static int build_coinb1(u32 height, char *coinb1) {
    u8 buf[2048];
    int pos = 0;

    /* tx version = 2 (LE) */
    write_le32(buf + pos, 2);
    pos += 4;

    /* vin count = 1 */
    buf[pos++] = 1;

    /* prevout txid = 32 zero bytes */
    memset(buf + pos, 0, 32);
    pos += 32;

    /* prevout index = 0xffffffff */
    write_le32(buf + pos, 0xffffffff);
    pos += 4;

    /* Build scriptSig content (before extranonce) */
    u8 ss[256];
    int ss_pos = 0;

    /* BIP34: push block height */
    if (height == 0) {
        ss[ss_pos++] = 0x00;
    } else if (height <= 0xff) {
        if (height > 0x7f) {
            ss[ss_pos++] = 2;
            ss[ss_pos++] = height & 0xff;
            ss[ss_pos++] = 0x00;
        } else {
            ss[ss_pos++] = 1;
            ss[ss_pos++] = (u8)height;
        }
    } else if (height <= 0xffff) {
        if (height > 0x7fff) {
            ss[ss_pos++] = 3;
            ss[ss_pos++] = height & 0xff;
            ss[ss_pos++] = (height >> 8) & 0xff;
            ss[ss_pos++] = 0x00;
        } else {
            ss[ss_pos++] = 2;
            ss[ss_pos++] = height & 0xff;
            ss[ss_pos++] = (height >> 8) & 0xff;
        }
    } else if (height <= 0xffffff) {
        if (height > 0x7fffff) {
            ss[ss_pos++] = 4;
            ss[ss_pos++] = height & 0xff;
            ss[ss_pos++] = (height >> 8) & 0xff;
            ss[ss_pos++] = (height >> 16) & 0xff;
            ss[ss_pos++] = 0x00;
        } else {
            ss[ss_pos++] = 3;
            ss[ss_pos++] = height & 0xff;
            ss[ss_pos++] = (height >> 8) & 0xff;
            ss[ss_pos++] = (height >> 16) & 0xff;
        }
    } else {
        if (height > 0x7fffffff) {
            ss[ss_pos++] = 5;
            ss[ss_pos++] = height & 0xff;
            ss[ss_pos++] = (height >> 8) & 0xff;
            ss[ss_pos++] = (height >> 16) & 0xff;
            ss[ss_pos++] = (height >> 24) & 0xff;
            ss[ss_pos++] = 0x00;
        } else {
            ss[ss_pos++] = 4;
            ss[ss_pos++] = height & 0xff;
            ss[ss_pos++] = (height >> 8) & 0xff;
            ss[ss_pos++] = (height >> 16) & 0xff;
            ss[ss_pos++] = (height >> 24) & 0xff;
        }
    }

    /* Push blocksig string */
    int siglen = (int)strlen(BLOCKSIG);
    ss[ss_pos++] = (u8)siglen;
    memcpy(ss + ss_pos, BLOCKSIG, siglen);
    ss_pos += siglen;

    /* Total scriptSig length = ss_pos + extranonce1 + extranonce2 */
    int total_ss = ss_pos + EXTRANONCE1_BYTES + EXTRANONCE2_BYTES;
    pos += write_varint(buf + pos, (u64)total_ss);
    memcpy(buf + pos, ss, ss_pos);
    pos += ss_pos;

    bin2hex(buf, pos, coinb1);
    return 1;
}

/* Build per-client coinb2: 99% to miner, 1% to pool, optional witness commitment */
static int build_coinb2_for_client(u64 coinbasevalue,
                                    const char *miner_pkscript,
                                    const char *fee_pkscript,
                                    const char *witness_commitment,
                                    int has_wc,
                                    char *coinb2_out) {
    u8 buf[512];
    int pos = 0;

    /* sequence = 0xffffffff */
    write_le32(buf + pos, 0xffffffff);
    pos += 4;

    /* Fee split: 1% to pool, 99% to miner */
    u64 fee_sat   = coinbasevalue / 100;
    u64 miner_sat = coinbasevalue - fee_sat;

    /* Determine number of outputs: miner + fee + optional witness */
    int nout = has_wc ? 3 : 2;
    buf[pos++] = (u8)nout;

    /* Output 0: payout to miner (99%) */
    write_le64(buf + pos, miner_sat);
    pos += 8;
    {
        u8 pkb[35];
        int pklen = hex2bin(miner_pkscript, pkb, sizeof(pkb));
        pos += write_varint(buf + pos, (u64)pklen);
        memcpy(buf + pos, pkb, pklen);
        pos += pklen;
    }

    /* Output 1: pool fee (1%) */
    write_le64(buf + pos, fee_sat);
    pos += 8;
    {
        u8 pkb[35];
        int pklen = hex2bin(fee_pkscript, pkb, sizeof(pkb));
        pos += write_varint(buf + pos, (u64)pklen);
        memcpy(buf + pos, pkb, pklen);
        pos += pklen;
    }

    /* Output 2: witness commitment (if present) */
    if (has_wc) {
        write_le64(buf + pos, 0);
        pos += 8;
        u8 wc_bin[64];
        int wc_len = hex2bin(witness_commitment, wc_bin, sizeof(wc_bin));
        pos += write_varint(buf + pos, (u64)wc_len);
        memcpy(buf + pos, wc_bin, wc_len);
        pos += wc_len;
    }

    /* locktime = 0 */
    write_le32(buf + pos, 0);
    pos += 4;

    bin2hex(buf, pos, coinb2_out);
    return 1;
}

/* Compute the sha256d hash of the full coinbase tx (internal byte order) */
static void compute_coinbase_hash(const char *coinb1, const char *en1,
                                   const char *en2, const char *coinb2,
                                   u8 hash_out[32]) {
    size_t total_hex = strlen(coinb1) + strlen(en1) + strlen(en2) + strlen(coinb2);
    size_t binlen = total_hex / 2;
    char *full_hex = malloc(total_hex + 1);
    u8 *bin = malloc(binlen);
    strcpy(full_hex, coinb1);
    strcat(full_hex, en1);
    strcat(full_hex, en2);
    strcat(full_hex, coinb2);
    hex2bin(full_hex, bin, binlen);
    sha256d(bin, binlen, hash_out);
    free(full_hex);
    free(bin);
}

/* ─── Block template fetch ────────────────────────────────────────────────── */
static int fetch_template(void) {
    char *resp = rpc_call("getblocktemplate",
        "[{\"rules\":[\"segwit\"],\"capabilities\":[\"coinbasetxn\",\"workid\"]}, \"sha256d\"]");
    if (!resp) {
        LOGE("getblocktemplate RPC failed");
        return 0;
    }
    const char *result = json_find_result(resp);
    if (!result || *result == 'n') {
        LOGE("GBT returned null or missing result");
        free(resp);
        return 0;
    }
    char prev[65] = "";
    json_get_string(result, "previousblockhash", prev, sizeof(prev));
    if (!prev[0]) {
        LOGE("No previousblockhash in GBT");
        free(resp);
        return 0;
    }
    pthread_mutex_lock(&g_job_lock);
    int new_block = (strcmp(prev, g_best_prev) != 0);
    if (!new_block) {
        time_t now = time(NULL);
        if (now - g_last_tmpl_time < TMPL_REFRESH_S) {
            pthread_mutex_unlock(&g_job_lock);
            free(resp);
            return 0;
        }
    } else {
        strncpy(g_best_prev, prev, 64);
        g_best_prev[64] = '\0';
    }
    g_last_tmpl_time = time(NULL);

    char height_s[32] = "", cbval_s[32] = "", ver_s[32] = "";
    char bits_s[16] = "", time_s[16] = "", mintime_s[16] = "";
    json_get_number(result, "height", height_s, sizeof(height_s));
    json_get_number(result, "coinbasevalue", cbval_s, sizeof(cbval_s));
    json_get_number(result, "version", ver_s, sizeof(ver_s));
    json_get_string(result, "bits", bits_s, sizeof(bits_s));
    json_get_number(result, "curtime", time_s, sizeof(time_s));
    json_get_number(result, "mintime", mintime_s, sizeof(mintime_s));

    u32 height  = (u32)strtoul(height_s, NULL, 10);
    u64 cbval   = (u64)strtoull(cbval_s, NULL, 10);
    u32 version = (u32)strtoul(ver_s, NULL, 10);
    u32 curtime = (u32)strtoul(time_s, NULL, 10);

    LOG_TMPL("%s: height=%u prev=%.16s... bits=%s ver=0x%08x time=%u coinbase=%llu",
         new_block ? "New block" : "Template refresh",
         height, prev, bits_s, version, curtime, (unsigned long long)cbval);

    job_t *j = calloc(1, sizeof(job_t));
    static u32 job_counter = 0;
    snprintf(j->job_id, sizeof(j->job_id), "%08x", ++job_counter);
    j->height = height;
    j->coinbasevalue = cbval;
    j->clean = new_block;
    j->version_le = version;
    snprintf(j->version_hex, sizeof(j->version_hex), "%08x", version);
    strncpy(j->nbits_hex, bits_s, sizeof(j->nbits_hex) - 1);
    j->nbits_le = (u32)strtoul(bits_s, NULL, 16);
    g_net_nbits = j->nbits_le;
    j->ntime_le = curtime;
    snprintf(j->ntime_hex, sizeof(j->ntime_hex), "%08x", curtime);
    j->mintime = mintime_s[0] ? (u32)strtoul(mintime_s, NULL, 10) : curtime;
    gbt_to_stratum_prevhash(prev, j->stratum_prevhash);
    prevhash_to_header_bytes(prev, j->header_prevhash);

    if (!build_coinb1(height, j->coinb1)) {
        LOGE("Failed to build coinb1");
        free(j);
        pthread_mutex_unlock(&g_job_lock);
        free(resp);
        return 0;
    }

    char wc_hex[80] = "";
    json_get_string(result, "default_witness_commitment", wc_hex, sizeof(wc_hex));
    j->has_witness_commitment = (wc_hex[0] != '\0');
    if (j->has_witness_commitment) {
        strncpy(j->witness_commitment, wc_hex, sizeof(j->witness_commitment) - 1);
        j->witness_commitment[sizeof(j->witness_commitment) - 1] = '\0';
    }

    const char *txarr = json_get_array(result, "transactions");
    int txcount = 0;
    if (txarr) {
        for (int i = 0; json_array_obj(txarr, i) != NULL; i++)
            txcount++;
    }
    j->txcount = txcount;
    if (txcount > 0) {
        j->tx_data = calloc(txcount, MAX_TX_HEX);
        j->tx_hash = calloc(txcount, 32);
        for (int i = 0; i < txcount; i++) {
            const char *obj = json_array_obj(txarr, i);
            if (!obj) break;
            char txdata[MAX_TX_HEX] = "";
            json_get_string(obj, "data", txdata, sizeof(txdata));
            strncpy(j->tx_data[i], txdata, MAX_TX_HEX - 1);
            char txid_rpc[65] = "";
            if (!json_get_string(obj, "txid", txid_rpc, sizeof(txid_rpc)))
                json_get_string(obj, "hash", txid_rpc, sizeof(txid_rpc));
            u8 txid_bin[32];
            hex2bin(txid_rpc, txid_bin, 32);
            reverse_bytes(txid_bin, 32);
            memcpy(j->tx_hash[i], txid_bin, 32);
        }
    }

    {
        int total = txcount + 1;
        u8 (*all_hashes)[32] = malloc(total * 32);
        memset(all_hashes[0], 0, 32);
        for (int i = 0; i < txcount; i++)
            memcpy(all_hashes[i + 1], j->tx_hash[i], 32);
        u8 branch_bin[64][32];
        build_merkle_branch(all_hashes, total, branch_bin, &j->merkle_count);
        for (int i = 0; i < j->merkle_count; i++)
            bin2hex(branch_bin[i], 32, j->merkle_branch[i]);
        free(all_hashes);
    }

    LOG_TMPL("Template ready: height=%u txns=%d merkle_depth=%d witness_commit=%s",
         height, txcount, j->merkle_count, j->has_witness_commitment ? "yes" : "no");

    g_job = j;
    job_t *evicted = g_job_history[g_job_history_idx];
    g_job_history[g_job_history_idx] = j;
    g_job_history_idx = (g_job_history_idx + 1) % JOB_HISTORY_SIZE;
    pthread_mutex_unlock(&g_job_lock);

    if (evicted && evicted != j) {
        free(evicted->tx_data);
        free(evicted->tx_hash);
        free(evicted);
    }
    free(resp);
    return 1;
}

/* ─── Stratum send helpers ────────────────────────────────────────────────── */
static void send_all(int fd, const char *msg) {
    size_t len = strlen(msg), sent = 0;
    while (sent < len) {
        ssize_t n = send(fd, msg + sent, len - sent, MSG_NOSIGNAL);
        if (n <= 0) break;
        sent += n;
    }
}

static void send_result(int fd, int id, const char *result_json, const char *error_json) {
    char buf[4096];
    if (error_json)
        snprintf(buf, sizeof(buf),
                 "{\"id\":%d,\"result\":null,\"error\":%s}\n", id, error_json);
    else
        snprintf(buf, sizeof(buf),
                 "{\"id\":%d,\"result\":%s,\"error\":null}\n", id, result_json);
    send_all(fd, buf);
}

static void send_notify(client_t *c) {
    pthread_mutex_lock(&g_job_lock);
    if (!g_job) {
        pthread_mutex_unlock(&g_job_lock);
        return;
    }
    job_t *j = g_job;

    /* Build per-client coinb2: if addr invalid, all goes to pool */
    char coinb2[512];
    const char *miner_pk = c->addr_valid ? c->miner_pkscript : g_fee_pkscript;
    build_coinb2_for_client(j->coinbasevalue, miner_pk, g_fee_pkscript,
                            j->witness_commitment, j->has_witness_commitment, coinb2);

    char mb[8192];
    int mpos = 0;
    mb[mpos++] = '[';
    for (int i = 0; i < j->merkle_count; i++) {
        if (i) mb[mpos++] = ',';
        mpos += snprintf(mb + mpos, sizeof(mb) - mpos, "\"%s\"", j->merkle_branch[i]);
    }
    mb[mpos++] = ']';
    mb[mpos] = '\0';

    char msg[16384];
    snprintf(msg, sizeof(msg),
             "{\"id\":null,\"method\":\"mining.notify\","
             "\"params\":[\"%s\",\"%s\",\"%s\",\"%s\",%s,\"%s\",\"%s\",\"%s\",%s]}\n",
             j->job_id, j->stratum_prevhash, j->coinb1, coinb2, mb,
             j->version_hex, j->nbits_hex, j->ntime_hex,
             j->clean ? "true" : "false");

    pthread_mutex_unlock(&g_job_lock);
    send_all(c->fd, msg);
}

static void send_difficulty(client_t *c, double diff) {
    char msg[128];
    snprintf(msg, sizeof(msg),
             "{\"id\":null,\"method\":\"mining.set_difficulty\",\"params\":[%.4f]}\n", diff);
    send_all(c->fd, msg);
    c->diff = diff;
    c->share_count = 0;
    c->share_time_sum = 0;
}

/* ─── Vardiff ─────────────────────────────────────────────────────────────── */
static void vardiff_update(client_t *c) {
    if (c->share_count < 8) return;
    double avg = c->share_time_sum / c->share_count;
    double ratio = avg / VARDIFF_TARGET_S;
    if (ratio > 1.5 || ratio < 0.67) {
        if (ratio < 0.25) ratio = 0.25;
        if (ratio > 4.0) ratio = 4.0;
        double new_diff = c->diff / ratio;
        if (new_diff < VARDIFF_MIN) new_diff = VARDIFF_MIN;
        if (new_diff > VARDIFF_MAX) new_diff = VARDIFF_MAX;
        double p2 = pow(2.0, floor(log2(new_diff)));
        if (fabs(p2 - c->diff) / c->diff > VARDIFF_ADJUST) {
            LOG_VDIFF("%s: %.0f -> %.0f (avg share time %.1fs)",
                     c->worker, c->diff, p2, avg);
            send_difficulty(c, p2);
        }
        c->share_count = 0;
        c->share_time_sum = 0;
    }
}

/* ─── PoW check ───────────────────────────────────────────────────────────── */
static int check_pow(const u8 *header80, u32 nbits, double *out_diff) {
    u8 hash[32];
    sha256d(header80, 80, hash);
    u8 hash_be[32];
    for (int i = 0; i < 32; i++)
        hash_be[i] = hash[31 - i];
    u64 h64 = 0;
    for (int i = 0; i < 8; i++)
        h64 = (h64 << 8) | hash_be[i];
    if (h64 == 0) {
        *out_diff = 1e18;
    } else {
        *out_diff = (double)0x00000000ffff0000ULL / (double)h64;
    }
    int exp = (nbits >> 24) & 0xff;
    u32 mant = nbits & 0x7fffff;
    if ((nbits & 0x00800000) && mant != 0)
        mant = 0;
    u8 target[32];
    memset(target, 0, 32);
    if (mant != 0) {
        if (exp <= 3) {
            u32 val = mant >> (8 * (3 - exp));
            target[31] =  val        & 0xff;
            target[30] = (val >> 8)  & 0xff;
            target[29] = (val >> 16) & 0xff;
        } else if (exp <= 32) {
            int start = 32 - exp;
            target[start]     = (mant >> 16) & 0xff;
            target[start + 1] = (mant >> 8)  & 0xff;
            target[start + 2] = (mant)       & 0xff;
        } else {
            int overflow = (exp > 34) ||
                           (mant > 0xff && exp > 33) ||
                           (mant > 0xffff && exp > 32);
            if (!overflow) {
                int pos = 32 - exp;
                if (pos + 0 >= 0) target[pos]     = (mant >> 16) & 0xff;
                if (pos + 1 >= 0) target[pos + 1] = (mant >> 8)  & 0xff;
                if (pos + 2 >= 0) target[pos + 2] = (mant)       & 0xff;
            }
        }
    }
    for (int i = 0; i < 32; i++) {
        if (hash_be[i] < target[i]) return 1;
        if (hash_be[i] > target[i]) return 0;
    }
    return 1;
}

static u64 share_fingerprint(const char *job_id, const char *en2,
                              const char *ntime, const char *nonce,
                              const char *vbits) {
    u64 h = 14695981039346656037ULL;
    const char *parts[] = { job_id, en2, ntime, nonce, vbits ? vbits : "" };
    for (int p = 0; p < 5; p++) {
        for (const char *s = parts[p]; *s; s++) {
            h ^= (u8)*s;
            h *= 1099511628211ULL;
        }
        h ^= 0xff;
        h *= 1099511628211ULL;
    }
    return h;
}

/* ─── Process share (per-client coinb2) ───────────────────────────────────── */
static int process_share(client_t *c,
                          const char *job_id,
                          const char *en2_hex,
                          const char *ntime_hex,
                          const char *nonce_hex,
                          const char *vbits_hex) {
    u32 ntime = (u32)strtoul(ntime_hex, NULL, 16);
    u32 nonce = (u32)strtoul(nonce_hex, NULL, 16);
    u64 fp = share_fingerprint(job_id, en2_hex, ntime_hex, nonce_hex, vbits_hex);

    pthread_mutex_lock(&g_job_lock);
    if (!g_job) {
        pthread_mutex_unlock(&g_job_lock);
        LOG_REJECT("Share rejected: no active job");
        return -3;
    }

    job_t *j = NULL;
    if (g_job && strcmp(g_job->job_id, job_id) == 0) {
        j = g_job;
    } else {
        for (int i = 0; i < JOB_HISTORY_SIZE; i++) {
            if (g_job_history[i] && strcmp(g_job_history[i]->job_id, job_id) == 0) {
                j = g_job_history[i];
                break;
            }
        }
    }
    if (!j) {
        pthread_mutex_unlock(&g_job_lock);
        LOG_REJECT("Share rejected: unknown job_id %s (stale?)", job_id);
        __sync_fetch_and_add(&g_shares_stale, 1);
        return -3;
    }

    if (ntime < j->mintime || ntime > (u32)time(NULL) + NTIME_MAX_FUTURE) {
        pthread_mutex_unlock(&g_job_lock);
        LOG_REJECT("Share rejected: ntime %08x out of range [%u, %u]",
                   ntime, j->mintime, (u32)time(NULL) + NTIME_MAX_FUTURE);
        __sync_fetch_and_add(&g_shares_rejected, 1);
        c->rejected++;
        return -1;
    }

    for (int i = 0; i < DUP_RING_SIZE; i++) {
        if (c->dup_ring[i] == fp) {
            pthread_mutex_unlock(&g_job_lock);
            LOG_REJECT("Share rejected: duplicate from %s", c->worker);
            __sync_fetch_and_add(&g_shares_duplicate, 1);
            c->rejected++;
            return -2;
        }
    }

    /* Build per-client coinb2 for this share */
    char coinb2[512];
    const char *miner_pk = c->addr_valid ? c->miner_pkscript : g_fee_pkscript;
    build_coinb2_for_client(j->coinbasevalue, miner_pk, g_fee_pkscript,
                            j->witness_commitment, j->has_witness_commitment, coinb2);

    u8 cb_hash[32];
    compute_coinbase_hash(j->coinb1, c->extranonce1, en2_hex, coinb2, cb_hash);

    u8 merkle_root[32];
    if (j->merkle_count > 0) {
        u8 branch_bin[64][32];
        for (int i = 0; i < j->merkle_count; i++)
            hex2bin(j->merkle_branch[i], branch_bin[i], 32);
        merkle_root_from_branch(cb_hash, branch_bin, j->merkle_count, merkle_root);
    } else {
        memcpy(merkle_root, cb_hash, 32);
    }

    u8 header[80];
    u32 actual_version = j->version_le;
    if (vbits_hex && vbits_hex[0]) {
        u32 version_bits = (u32)strtoul(vbits_hex, NULL, 16);
        u32 mask = DGB_VERSION_ROLLING_MASK;
        actual_version = (j->version_le & ~mask) | (version_bits & mask);
    }
    write_le32(header, actual_version);
    memcpy(header + 4, j->header_prevhash, 32);
    memcpy(header + 36, merkle_root, 32);
    write_le32(header + 68, ntime);
    write_le32(header + 72, j->nbits_le);
    write_le32(header + 76, nonce);

    /* Snapshot data before unlock */
    int txcount = j->txcount;
    char (*tx_data_snap)[MAX_TX_HEX] = NULL;
    if (txcount > 0) {
        tx_data_snap = malloc(txcount * MAX_TX_HEX);
        memcpy(tx_data_snap, j->tx_data, txcount * MAX_TX_HEX);
    }
    char coinb1_snap[2048];
    strncpy(coinb1_snap, j->coinb1, sizeof(coinb1_snap) - 1);
    coinb1_snap[sizeof(coinb1_snap) - 1] = '\0';
    u32 nbits_snap = j->nbits_le;
    u32 height_snap = j->height;
    u64 cbval_snap = j->coinbasevalue;
    int has_wc = j->has_witness_commitment;

    pthread_mutex_unlock(&g_job_lock);

    double share_diff;
    int valid_block = check_pow(header, nbits_snap, &share_diff);

    const char *db_addr = c->addr_valid ? c->miner_addr : POOL_FEE_ADDR;
    char worker_name[128];
    strncpy(worker_name, "default", sizeof(worker_name));
    {
        const char *dot = strchr(c->worker, '.');
        if (dot && dot[1]) {
            strncpy(worker_name, dot + 1, sizeof(worker_name) - 1);
            worker_name[sizeof(worker_name) - 1] = '\0';
        }
    }

    {
        u8 hash[32], hash_be[32];
        sha256d(header, 80, hash);
        for (int i = 0; i < 32; i++) hash_be[i] = hash[31 - i];
        char hash_hex[65];
        bin2hex(hash_be, 32, hash_hex);

        if (share_diff < c->diff * 0.99) {
            __sync_fetch_and_add(&g_shares_rejected, 1);
            c->rejected++;
            free(tx_data_snap);
            return 0;
        } else {
            c->accepted++;
            c->dup_ring[c->dup_ring_idx] = fp;
            c->dup_ring_idx = (c->dup_ring_idx + 1) % DUP_RING_SIZE;
            LOG_ACCEPT("Share from %s: diff=%.2f target=%.0f hash=%.16s... [%llu]",
                 c->worker, share_diff, c->diff, hash_hex, (unsigned long long)c->accepted);
            __sync_fetch_and_add(&g_shares_accepted, 1);
            if (share_diff > g_best_diff) g_best_diff = share_diff;

            db_record_share(db_addr, worker_name, c->diff, height_snap);
            db_update_worker(db_addr, worker_name, c->diff, 1);

            time_t now = time(NULL);
            if (c->last_share) {
                double dt = (double)(now - c->last_share);
                c->share_time_sum += dt;
                c->share_count++;
            }
            c->last_share = now;
            vardiff_update(c);
        }
    }

    if (!valid_block) {
        free(tx_data_snap);
        return 1;
    }

    /* === BLOCK FOUND! === */
    {
        u8 hash[32], hash_be[32];
        sha256d(header, 80, hash);
        for (int i = 0; i < 32; i++) hash_be[i] = hash[31 - i];
        char hash_hex[65];
        bin2hex(hash_be, 32, hash_hex);
        LOG_BLOCK("==============================================================");
        LOG_BLOCK("  *** BLOCK FOUND by %s ***", c->worker);
        LOG_BLOCK("  Height: %u", height_snap);
        LOG_BLOCK("  Hash: %s", hash_hex);
        {
            char d[64];
            if (share_diff >= 1e12)       snprintf(d, sizeof(d), "%.2fT", share_diff / 1e12);
            else if (share_diff >= 1e9)   snprintf(d, sizeof(d), "%.2fB", share_diff / 1e9);
            else if (share_diff >= 1e6)   snprintf(d, sizeof(d), "%.2fM", share_diff / 1e6);
            else if (share_diff >= 1e3)   snprintf(d, sizeof(d), "%.2fK", share_diff / 1e3);
            else                          snprintf(d, sizeof(d), "%.2f",   share_diff);
            LOG_BLOCK("  Diff: %s", d);
        }
        LOG_BLOCK("  Finder: %s (%s)", db_addr, worker_name);
        LOG_BLOCK("==============================================================");

        u64 fee_sat = cbval_snap / 100;
        u64 miner_sat = cbval_snap - fee_sat;
        db_record_block(height_snap, hash_hex, db_addr, worker_name, miner_sat, fee_sat);

        {
            u64 idx = __sync_fetch_and_add(&g_blocks_found, 1);
            g_found_heights[idx % BLOCK_LOG_SIZE] = height_snap;
        }
    }

    /* Assemble full block hex */
    size_t block_alloc = 1024 * 1024 * 4;
    char *block = malloc(block_alloc);
    int bpos = 0;

    char header_hex[161];
    bin2hex(header, 80, header_hex);
    bpos += snprintf(block + bpos, block_alloc - bpos, "%s", header_hex);

    u8 vi_buf[9];
    int vi_len = write_varint(vi_buf, (u64)(txcount + 1));
    char vi_hex[20];
    bin2hex(vi_buf, vi_len, vi_hex);
    bpos += snprintf(block + bpos, block_alloc - bpos, "%s", vi_hex);

    if (has_wc) {
        size_t cb1len = strlen(coinb1_snap);
        size_t en1len = strlen(c->extranonce1);
        size_t en2len = strlen(en2_hex);
        size_t cb2len = strlen(coinb2);
        char *legacy_hex = malloc(cb1len + en1len + en2len + cb2len + 1);
        strcpy(legacy_hex, coinb1_snap);
        strcat(legacy_hex, c->extranonce1);
        strcat(legacy_hex, en2_hex);
        strcat(legacy_hex, coinb2);

        size_t legacy_hex_len = strlen(legacy_hex);
        size_t legacy_bin_len = legacy_hex_len / 2;
        u8 *legacy_bin = malloc(legacy_bin_len);
        hex2bin(legacy_hex, legacy_bin, legacy_bin_len);

        size_t mid_len = legacy_bin_len - 4 - 4;
        size_t sw_len = 4 + 2 + mid_len + 1 + 1 + 32 + 4;
        u8 *sw_bin = malloc(sw_len);
        int sp = 0;
        memcpy(sw_bin + sp, legacy_bin, 4); sp += 4;
        sw_bin[sp++] = 0x00;
        sw_bin[sp++] = 0x01;
        memcpy(sw_bin + sp, legacy_bin + 4, mid_len); sp += mid_len;
        sw_bin[sp++] = 0x01;
        sw_bin[sp++] = 0x20;
        memset(sw_bin + sp, 0, 32); sp += 32;
        memcpy(sw_bin + sp, legacy_bin + legacy_bin_len - 4, 4); sp += 4;

        char *sw_hex = malloc(sp * 2 + 1);
        bin2hex(sw_bin, sp, sw_hex);
        bpos += snprintf(block + bpos, block_alloc - bpos, "%s", sw_hex);

        free(legacy_hex);
        free(legacy_bin);
        free(sw_bin);
        free(sw_hex);
    } else {
        bpos += snprintf(block + bpos, block_alloc - bpos, "%s%s%s%s",
                         coinb1_snap, c->extranonce1, en2_hex, coinb2);
    }

    for (int i = 0; i < txcount; i++)
        bpos += snprintf(block + bpos, block_alloc - bpos, "%s", tx_data_snap[i]);
    free(tx_data_snap);

    size_t params_sz = bpos + 32;
    char *params = malloc(params_sz);
    snprintf(params, params_sz, "[\"%s\"]", block);

    LOG_BLOCK("Submitting block (%d bytes hex, %d txns)...", bpos, txcount + 1);
    char *resp = rpc_call("submitblock", params);
    if (resp) {
        const char *r = json_find_result(resp);
        if (r && *r == 'n') {
            LOG_BLOCK("Block ACCEPTED by node! (height %u)", height_snap);
            {
                u64 idx = __sync_fetch_and_add(&g_blocks_accepted, 1);
                g_accepted_heights[idx % BLOCK_LOG_SIZE] = height_snap;
            }
        } else {
            LOGW("submitblock response: %s", resp);
        }
        free(resp);
    } else {
        LOGE("submitblock RPC call failed!");
    }

    free(params);
    free(block);
    return 2;
}

/* ─── Stratum message handler ─────────────────────────────────────────────── */
static void handle_message(client_t *c, const char *line) {
    char id_s[32] = "";
    {
        const char *p = strstr(line, "\"id\"");
        if (p) {
            p += 4;
            while (*p == ' ' || *p == ':') p++;
            if (*p == '"') {
                p++;
                int i = 0;
                while (*p && *p != '"' && i < 31) id_s[i++] = *p++;
                id_s[i] = '\0';
            } else {
                int i = 0;
                while (*p && *p != ',' && *p != '}' && *p != ' ' && i < 31)
                    id_s[i++] = *p++;
                id_s[i] = '\0';
            }
        }
    }
    int id = atoi(id_s);

    char method[64] = "";
    {
        const char *p = strstr(line, "\"method\"");
        if (p) {
            p += 8;
            while (*p == ' ' || *p == ':') p++;
            if (*p == '"') {
                p++;
                int i = 0;
                while (*p && *p != '"' && i < 63) method[i++] = *p++;
                method[i] = '\0';
            }
        }
    }

    /* mining.subscribe */
    if (strcmp(method, "mining.subscribe") == 0) {
        c->subscribed = 1;
        char resp[512];
        snprintf(resp, sizeof(resp),
                 "[[[\"mining.set_difficulty\",\"deadbeef\"],[\"mining.notify\",\"deadbeef\"]],\"%s\",%d]",
                 c->extranonce1, EXTRANONCE2_BYTES);
        send_result(c->fd, id, resp, NULL);
        LOGI("Client subscribed: en1=%s", c->extranonce1);
        return;
    }

    /* mining.authorize - parse ADDRESS.workername */
    if (strcmp(method, "mining.authorize") == 0) {
        const char *pp = strstr(line, "\"params\"");
        if (pp) {
            const char *pb = strchr(pp, '[');
            if (pb) {
                pb++;
                while (*pb == ' ' || *pb == '\n') pb++;
                if (*pb == '"') {
                    pb++;
                    int i = 0;
                    while (*pb && *pb != '"' && i < (int)sizeof(c->worker) - 1)
                        c->worker[i++] = *pb++;
                    c->worker[i] = '\0';
                }
            }
        }
        if (!c->worker[0])
            strncpy(c->worker, "anonymous", sizeof(c->worker) - 1);

        /* Parse ADDRESS.workername format */
        {
            char addr_part[64] = "";
            const char *dot = strchr(c->worker, '.');
            if (dot) {
                size_t alen = (size_t)(dot - c->worker);
                if (alen > 0 && alen < sizeof(addr_part)) {
                    memcpy(addr_part, c->worker, alen);
                    addr_part[alen] = '\0';
                }
            } else {
                /* No dot - entire worker field might be an address */
                strncpy(addr_part, c->worker, sizeof(addr_part) - 1);
                addr_part[sizeof(addr_part) - 1] = '\0';
            }

            if (addr_part[0] && addr_to_script(addr_part, c->miner_pkscript)) {
                strncpy(c->miner_addr, addr_part, sizeof(c->miner_addr) - 1);
                c->miner_addr[sizeof(c->miner_addr) - 1] = '\0';
                c->addr_valid = 1;
                LOGI("Worker authorized: %s (addr=%s, valid=YES)", c->worker, c->miner_addr);
            } else {
                c->addr_valid = 0;
                LOGW("Worker authorized: %s (addr=%s, valid=NO - blocks pay to pool)",
                     c->worker, addr_part[0] ? addr_part : "none");
            }
        }

        c->authorized = 1;
        send_result(c->fd, id, "true", NULL);

        send_difficulty(c, c->diff);
        send_notify(c);
        return;
    }

    /* mining.submit */
    if (strcmp(method, "mining.submit") == 0) {
        if (!c->authorized) {
            send_result(c->fd, id, NULL, "[24,\"Unauthorized\",null]");
            return;
        }

        char job_id[32] = "", en2[32] = "", ntime[16] = "", nonce[16] = "", vbits[16] = "";
        {
            const char *pp = strstr(line, "\"params\"");
            if (pp) {
                const char *pb = strchr(pp, '[');
                if (pb) {
                    const char *p = pb + 1;
                    static __thread char part_bufs[6][256];
                    int nparts = 0;

                    while (*p && nparts < 6) {
                        while (*p && *p != '"') p++;
                        if (!*p) break;
                        p++;
                        int i = 0;
                        while (*p && *p != '"' && i < 255) {
                            if (*p == '\\') { p++; if (!*p) break; }
                            part_bufs[nparts][i++] = *p++;
                        }
                        part_bufs[nparts][i] = '\0';
                        nparts++;
                        if (*p == '"') p++;
                    }

                    if (nparts >= 5) {
                        strncpy(job_id, part_bufs[1], sizeof(job_id) - 1);
                        strncpy(en2,   part_bufs[2], sizeof(en2) - 1);
                        strncpy(ntime, part_bufs[3], sizeof(ntime) - 1);
                        strncpy(nonce, part_bufs[4], sizeof(nonce) - 1);
                        if (nparts >= 6)
                            strncpy(vbits, part_bufs[5], sizeof(vbits) - 1);
                    } else {
                        LOGW("Malformed mining.submit from %s (got %d params)",
                             c->worker, nparts);
                        send_result(c->fd, id, NULL, "[20,\"Malformed submit\",null]");
                        return;
                    }
                }
            }
        }

        int rc = process_share(c, job_id, en2, ntime, nonce, vbits);
        if (rc >= 1)
            send_result(c->fd, id, "true", NULL);
        else if (rc == -3)
            send_result(c->fd, id, NULL, "[21,\"Job not found\",null]");
        else if (rc == -2)
            send_result(c->fd, id, NULL, "[22,\"Duplicate share\",null]");
        else if (rc == -1)
            send_result(c->fd, id, NULL, "[20,\"Invalid ntime\",null]");
        else
            send_result(c->fd, id, NULL, "[23,\"Low difficulty share\",null]");
        return;
    }

    /* mining.configure (BIP310 version rolling) */
    if (strcmp(method, "mining.configure") == 0) {
        char cfg_resp[256];
        snprintf(cfg_resp, sizeof(cfg_resp),
                 "{\"version-rolling\":true,\"version-rolling.mask\":\"%08x\"}",
                 (u32)DGB_VERSION_ROLLING_MASK);
        send_result(c->fd, id, cfg_resp, NULL);
        return;
    }

    /* mining.extranonce.subscribe */
    if (strcmp(method, "mining.extranonce.subscribe") == 0) {
        send_result(c->fd, id, "true", NULL);
        return;
    }

    /* mining.suggest_difficulty */
    if (strcmp(method, "mining.suggest_difficulty") == 0) {
        const char *pp = strstr(line, "\"params\"");
        if (pp) {
            const char *pb = strchr(pp, '[');
            if (pb) {
                double suggested = atof(pb + 1);
                if (suggested >= VARDIFF_MIN && suggested <= VARDIFF_MAX) {
                    LOGI("Worker %s suggests diff %.0f (accepted)", c->worker, suggested);
                    send_difficulty(c, suggested);
                } else {
                    LOGI("Worker %s suggests diff %.0f (ignored, using %.0f)",
                         c->worker, suggested, c->diff);
                }
            }
        }
        return;
    }

    if (method[0])
        LOGW("Unknown method: %s", method);
}

/* ─── Client thread ───────────────────────────────────────────────────────── */
static void *client_thread(void *arg) {
    client_t *c = (client_t *)arg;
    LOGI("Client connected fd=%d from %s", c->fd, c->ip_addr);

    int one = 1;
    setsockopt(c->fd, IPPROTO_TCP, TCP_NODELAY, &one, sizeof(one));
    setsockopt(c->fd, SOL_SOCKET, SO_KEEPALIVE, &one, sizeof(one));

    struct timeval tv = { .tv_sec = 300, .tv_usec = 0 };
    setsockopt(c->fd, SOL_SOCKET, SO_RCVTIMEO, &tv, sizeof(tv));

    u8 rbuf[4096];
    while (c->active) {
        ssize_t n = recv(c->fd, rbuf, sizeof(rbuf) - 1, 0);
        if (n <= 0) {
            if (n < 0 && (errno == EAGAIN || errno == EWOULDBLOCK))
                continue;
            break;
        }
        rbuf[n] = '\0';

        if (c->recv_len + (int)n >= RECV_BUF_SIZE - 1) {
            LOGW("Client %s recv buffer overflow, disconnecting", c->worker);
            break;
        }
        memcpy(c->recv_buf + c->recv_len, rbuf, n);
        c->recv_len += (int)n;
        c->recv_buf[c->recv_len] = '\0';

        char *line_start = c->recv_buf, *nl;
        while ((nl = strchr(line_start, '\n')) != NULL) {
            *nl = '\0';
            if (nl > line_start && *(nl - 1) == '\r')
                *(nl - 1) = '\0';
            if (strlen(line_start) > 2)
                handle_message(c, line_start);
            line_start = nl + 1;
        }

        int rem = (int)(c->recv_buf + c->recv_len - line_start);
        if (rem > 0)
            memmove(c->recv_buf, line_start, rem);
        else
            rem = 0;
        c->recv_len = rem;
        c->recv_buf[rem] = '\0';
    }

    LOGI("Client disconnected: %s (fd=%d) [accepted=%llu rejected=%llu]",
         c->worker[0] ? c->worker : "unknown", c->fd,
         (unsigned long long)c->accepted, (unsigned long long)c->rejected);
    close(c->fd);
    pthread_mutex_lock(&g_cli_lock);
    c->active = 0;
    pthread_mutex_unlock(&g_cli_lock);
    return NULL;
}

/* ─── Notify all clients ──────────────────────────────────────────────────── */
static void notify_all(void) {
    pthread_mutex_lock(&g_cli_lock);
    for (int i = 0; i < MAX_CLIENTS; i++) {
        if (g_clients[i].active && g_clients[i].authorized)
            send_notify(&g_clients[i]);
    }
    pthread_mutex_unlock(&g_cli_lock);
}

/* ─── SQLite Database Layer ───────────────────────────────────────────────── */
static int db_init(const char *path) {
    int rc = sqlite3_open(path, &g_db);
    if (rc != SQLITE_OK) {
        LOGE("Failed to open database %s: %s", path, sqlite3_errmsg(g_db));
        return 0;
    }

    /* WAL mode for concurrent reads */
    sqlite3_exec(g_db, "PRAGMA journal_mode=WAL;", NULL, NULL, NULL);
    sqlite3_exec(g_db, "PRAGMA synchronous=NORMAL;", NULL, NULL, NULL);

    const char *schema =
        "CREATE TABLE IF NOT EXISTS shares ("
        "  id INTEGER PRIMARY KEY AUTOINCREMENT,"
        "  timestamp INTEGER NOT NULL,"
        "  address TEXT NOT NULL,"
        "  worker TEXT NOT NULL,"
        "  difficulty REAL NOT NULL,"
        "  height INTEGER NOT NULL"
        ");"
        "CREATE INDEX IF NOT EXISTS idx_shares_addr_time ON shares(address, timestamp);"
        "CREATE INDEX IF NOT EXISTS idx_shares_time ON shares(timestamp);"
        "CREATE TABLE IF NOT EXISTS blocks ("
        "  id INTEGER PRIMARY KEY AUTOINCREMENT,"
        "  height INTEGER NOT NULL,"
        "  hash TEXT NOT NULL,"
        "  address TEXT NOT NULL,"
        "  worker TEXT NOT NULL,"
        "  reward INTEGER NOT NULL,"
        "  fee INTEGER NOT NULL,"
        "  status TEXT DEFAULT 'submitted',"
        "  timestamp INTEGER NOT NULL,"
        "  confirmations INTEGER DEFAULT 0"
        ");"
        "CREATE TABLE IF NOT EXISTS workers ("
        "  address TEXT NOT NULL,"
        "  worker_name TEXT NOT NULL,"
        "  last_share INTEGER NOT NULL,"
        "  difficulty REAL NOT NULL,"
        "  shares_accepted INTEGER DEFAULT 0,"
        "  shares_rejected INTEGER DEFAULT 0,"
        "  best_diff REAL DEFAULT 0,"
        "  PRIMARY KEY (address, worker_name)"
        ");";

    char *err = NULL;
    rc = sqlite3_exec(g_db, schema, NULL, NULL, &err);
    if (rc != SQLITE_OK) {
        LOGE("Failed to create schema: %s", err);
        sqlite3_free(err);
        return 0;
    }
    LOGI("Database initialized: %s", path);
    return 1;
}

static void db_record_share(const char *addr, const char *worker, double diff, u32 height) {
    pthread_mutex_lock(&g_db_lock);
    sqlite3_stmt *stmt;
    const char *sql = "INSERT INTO shares (timestamp, address, worker, difficulty, height) VALUES (?, ?, ?, ?, ?)";
    if (sqlite3_prepare_v2(g_db, sql, -1, &stmt, NULL) == SQLITE_OK) {
        sqlite3_bind_int64(stmt, 1, (sqlite3_int64)time(NULL));
        sqlite3_bind_text(stmt, 2, addr, -1, SQLITE_TRANSIENT);
        sqlite3_bind_text(stmt, 3, worker, -1, SQLITE_TRANSIENT);
        sqlite3_bind_double(stmt, 4, diff);
        sqlite3_bind_int(stmt, 5, (int)height);
        sqlite3_step(stmt);
        sqlite3_finalize(stmt);
    }
    pthread_mutex_unlock(&g_db_lock);
}

static void db_record_block(u32 height, const char *hash, const char *addr,
                             const char *worker, u64 reward, u64 fee) {
    pthread_mutex_lock(&g_db_lock);
    sqlite3_stmt *stmt;
    const char *sql = "INSERT INTO blocks (height, hash, address, worker, reward, fee, timestamp) VALUES (?, ?, ?, ?, ?, ?, ?)";
    if (sqlite3_prepare_v2(g_db, sql, -1, &stmt, NULL) == SQLITE_OK) {
        sqlite3_bind_int(stmt, 1, (int)height);
        sqlite3_bind_text(stmt, 2, hash, -1, SQLITE_TRANSIENT);
        sqlite3_bind_text(stmt, 3, addr, -1, SQLITE_TRANSIENT);
        sqlite3_bind_text(stmt, 4, worker, -1, SQLITE_TRANSIENT);
        sqlite3_bind_int64(stmt, 5, (sqlite3_int64)reward);
        sqlite3_bind_int64(stmt, 6, (sqlite3_int64)fee);
        sqlite3_bind_int64(stmt, 7, (sqlite3_int64)time(NULL));
        sqlite3_step(stmt);
        sqlite3_finalize(stmt);
    }
    pthread_mutex_unlock(&g_db_lock);
}

static void db_update_worker(const char *addr, const char *worker, double diff, int accepted) {
    pthread_mutex_lock(&g_db_lock);
    sqlite3_stmt *stmt;
    const char *sql =
        "INSERT INTO workers (address, worker_name, last_share, difficulty, shares_accepted, best_diff)"
        " VALUES (?, ?, ?, ?, 1, ?)"
        " ON CONFLICT(address, worker_name) DO UPDATE SET"
        " last_share=excluded.last_share,"
        " difficulty=excluded.difficulty,"
        " shares_accepted=shares_accepted + 1,"
        " best_diff=MAX(best_diff, excluded.best_diff)";
    if (sqlite3_prepare_v2(g_db, sql, -1, &stmt, NULL) == SQLITE_OK) {
        sqlite3_bind_text(stmt, 1, addr, -1, SQLITE_TRANSIENT);
        sqlite3_bind_text(stmt, 2, worker, -1, SQLITE_TRANSIENT);
        sqlite3_bind_int64(stmt, 3, (sqlite3_int64)time(NULL));
        sqlite3_bind_double(stmt, 4, diff);
        sqlite3_bind_double(stmt, 5, diff);
        sqlite3_step(stmt);
        sqlite3_finalize(stmt);
    }
    (void)accepted;
    pthread_mutex_unlock(&g_db_lock);
}

/* Update block confirmations from RPC */
static void db_check_confirmations(void) {
    pthread_mutex_lock(&g_db_lock);
    sqlite3_stmt *stmt;
    const char *sql = "SELECT id, hash FROM blocks WHERE status != 'confirmed' AND status != 'orphaned'";
    if (sqlite3_prepare_v2(g_db, sql, -1, &stmt, NULL) != SQLITE_OK) {
        pthread_mutex_unlock(&g_db_lock);
        return;
    }

    /* Collect blocks to check */
    typedef struct { int id; char hash[65]; } pending_block_t;
    pending_block_t pending[64];
    int count = 0;
    while (sqlite3_step(stmt) == SQLITE_ROW && count < 64) {
        pending[count].id = sqlite3_column_int(stmt, 0);
        const char *h = (const char *)sqlite3_column_text(stmt, 1);
        if (h) strncpy(pending[count].hash, h, 64);
        pending[count].hash[64] = '\0';
        count++;
    }
    sqlite3_finalize(stmt);
    pthread_mutex_unlock(&g_db_lock);

    /* Check each block via RPC (outside db lock) */
    for (int i = 0; i < count; i++) {
        char params[128];
        snprintf(params, sizeof(params), "[\"%s\"]", pending[i].hash);
        char *resp = rpc_call("getblock", params);
        if (!resp) continue;

        const char *result = json_find_result(resp);
        if (result && *result != 'n') {
            char conf_s[32] = "";
            json_get_number(result, "confirmations", conf_s, sizeof(conf_s));
            int confirmations = atoi(conf_s);

            pthread_mutex_lock(&g_db_lock);
            const char *update_sql;
            if (confirmations < 0) {
                update_sql = "UPDATE blocks SET status='orphaned', confirmations=? WHERE id=?";
            } else if (confirmations >= CONFIRM_THRESHOLD) {
                update_sql = "UPDATE blocks SET status='confirmed', confirmations=? WHERE id=?";
            } else {
                update_sql = "UPDATE blocks SET confirmations=? WHERE id=?";
            }
            sqlite3_stmt *upd;
            if (sqlite3_prepare_v2(g_db, update_sql, -1, &upd, NULL) == SQLITE_OK) {
                sqlite3_bind_int(upd, 1, confirmations);
                sqlite3_bind_int(upd, 2, pending[i].id);
                sqlite3_step(upd);
                sqlite3_finalize(upd);
            }
            pthread_mutex_unlock(&g_db_lock);
        }
        free(resp);
    }
}

/* ─── HTTP Server + JSON API ──────────────────────────────────────────────── */

/* Helper: compute pool hashrate from shares in time window */
static double compute_hashrate(int window_seconds) {
    double sum_diff = 0;
    time_t cutoff = time(NULL) - window_seconds;
    pthread_mutex_lock(&g_db_lock);
    sqlite3_stmt *stmt;
    const char *sql = "SELECT SUM(difficulty) FROM shares WHERE timestamp > ?";
    if (sqlite3_prepare_v2(g_db, sql, -1, &stmt, NULL) == SQLITE_OK) {
        sqlite3_bind_int64(stmt, 1, (sqlite3_int64)cutoff);
        if (sqlite3_step(stmt) == SQLITE_ROW)
            sum_diff = sqlite3_column_double(stmt, 0);
        sqlite3_finalize(stmt);
    }
    pthread_mutex_unlock(&g_db_lock);
    if (window_seconds <= 0) return 0;
    return (sum_diff * 4294967296.0) / (double)window_seconds;
}

/* Helper: compute hashrate for a specific address */
static double compute_addr_hashrate(const char *addr, int window_seconds) {
    double sum_diff = 0;
    time_t cutoff = time(NULL) - window_seconds;
    pthread_mutex_lock(&g_db_lock);
    sqlite3_stmt *stmt;
    const char *sql = "SELECT SUM(difficulty) FROM shares WHERE address = ? AND timestamp > ?";
    if (sqlite3_prepare_v2(g_db, sql, -1, &stmt, NULL) == SQLITE_OK) {
        sqlite3_bind_text(stmt, 1, addr, -1, SQLITE_TRANSIENT);
        sqlite3_bind_int64(stmt, 2, (sqlite3_int64)cutoff);
        if (sqlite3_step(stmt) == SQLITE_ROW)
            sum_diff = sqlite3_column_double(stmt, 0);
        sqlite3_finalize(stmt);
    }
    pthread_mutex_unlock(&g_db_lock);
    if (window_seconds <= 0) return 0;
    return (sum_diff * 4294967296.0) / (double)window_seconds;
}

static int count_active_miners(void) {
    int n = 0;
    pthread_mutex_lock(&g_cli_lock);
    for (int i = 0; i < MAX_CLIENTS; i++)
        if (g_clients[i].active && g_clients[i].authorized) n++;
    pthread_mutex_unlock(&g_cli_lock);
    return n;
}

static int count_active_workers(void) {
    int n = 0;
    time_t cutoff = time(NULL) - 600; /* active in last 10 min */
    pthread_mutex_lock(&g_db_lock);
    sqlite3_stmt *stmt;
    if (sqlite3_prepare_v2(g_db, "SELECT COUNT(DISTINCT address) FROM workers WHERE last_share > ?", -1, &stmt, NULL) == SQLITE_OK) {
        sqlite3_bind_int64(stmt, 1, (sqlite3_int64)cutoff);
        if (sqlite3_step(stmt) == SQLITE_ROW)
            n = sqlite3_column_int(stmt, 0);
        sqlite3_finalize(stmt);
    }
    pthread_mutex_unlock(&g_db_lock);
    return n;
}

static double compute_net_diff(void) {
    u32 nb = g_net_nbits;
    if (!nb) return 0;
    int exp = (nb >> 24) & 0xff;
    u32 mant = nb & 0x7fffff;
    return (double)0xffff * pow(2.0, 8.0 * (0x1d - exp)) / (double)mant;
}

/* Format hashrate as human-readable string */
static void format_hashrate(double hr, char *buf, size_t sz) {
    if (hr >= 1e15)      snprintf(buf, sz, "%.2f PH/s", hr / 1e15);
    else if (hr >= 1e12) snprintf(buf, sz, "%.2f TH/s", hr / 1e12);
    else if (hr >= 1e9)  snprintf(buf, sz, "%.2f GH/s", hr / 1e9);
    else if (hr >= 1e6)  snprintf(buf, sz, "%.2f MH/s", hr / 1e6);
    else if (hr >= 1e3)  snprintf(buf, sz, "%.2f KH/s", hr / 1e3);
    else                 snprintf(buf, sz, "%.2f H/s", hr);
}

/* JSON API: /api/stats */
static int api_stats(char *out, size_t osz) {
    double hr = compute_hashrate(3600);
    int miners = count_active_miners();
    int workers = count_active_workers();
    double net_diff = compute_net_diff();
    time_t uptime = time(NULL) - g_start_time;

    int total_blocks = 0;
    pthread_mutex_lock(&g_db_lock);
    sqlite3_stmt *stmt;
    if (sqlite3_prepare_v2(g_db, "SELECT COUNT(*) FROM blocks", -1, &stmt, NULL) == SQLITE_OK) {
        if (sqlite3_step(stmt) == SQLITE_ROW) total_blocks = sqlite3_column_int(stmt, 0);
        sqlite3_finalize(stmt);
    }
    pthread_mutex_unlock(&g_db_lock);

    u32 current_height = 0;
    pthread_mutex_lock(&g_job_lock);
    if (g_job) current_height = g_job->height;
    pthread_mutex_unlock(&g_job_lock);

    return snprintf(out, osz,
        "{\"hashrate\":%.2f,\"hashrate_units\":\"H/s\","
        "\"miners\":%d,\"workers\":%d,"
        "\"shares_accepted\":%llu,\"shares_rejected\":%llu,"
        "\"blocks_found\":%d,"
        "\"network_difficulty\":%.2f,"
        "\"fee\":%d,"
        "\"uptime\":%lld,"
        "\"pool_fee_address\":\"%s\","
        "\"current_height\":%u,"
        "\"coin\":\"DGB\",\"algorithm\":\"sha256d\"}",
        hr, miners, workers,
        (unsigned long long)g_shares_accepted,
        (unsigned long long)g_shares_rejected,
        total_blocks, net_diff, POOL_FEE_PCT,
        (long long)uptime, POOL_FEE_ADDR,
        current_height);
}

/* JSON API: /api/blocks */
static int api_blocks(char *out, size_t osz) {
    int pos = 0;
    pos += snprintf(out + pos, osz - pos, "[");

    pthread_mutex_lock(&g_db_lock);
    sqlite3_stmt *stmt;
    const char *sql = "SELECT height, hash, address, worker, reward, fee, status, timestamp, confirmations FROM blocks ORDER BY id DESC LIMIT 50";
    if (sqlite3_prepare_v2(g_db, sql, -1, &stmt, NULL) == SQLITE_OK) {
        int first = 1;
        while (sqlite3_step(stmt) == SQLITE_ROW && pos < (int)osz - 512) {
            if (!first) pos += snprintf(out + pos, osz - pos, ",");
            first = 0;
            pos += snprintf(out + pos, osz - pos,
                "{\"height\":%d,\"hash\":\"%s\",\"address\":\"%s\","
                "\"worker\":\"%s\",\"reward\":%lld,\"fee\":%lld,"
                "\"status\":\"%s\",\"timestamp\":%lld,\"confirmations\":%d}",
                sqlite3_column_int(stmt, 0),
                (const char *)sqlite3_column_text(stmt, 1),
                (const char *)sqlite3_column_text(stmt, 2),
                (const char *)sqlite3_column_text(stmt, 3),
                (long long)sqlite3_column_int64(stmt, 4),
                (long long)sqlite3_column_int64(stmt, 5),
                (const char *)sqlite3_column_text(stmt, 6),
                (long long)sqlite3_column_int64(stmt, 7),
                sqlite3_column_int(stmt, 8));
        }
        sqlite3_finalize(stmt);
    }
    pthread_mutex_unlock(&g_db_lock);

    pos += snprintf(out + pos, osz - pos, "]");
    return pos;
}

/* JSON API: /api/miners */
static int api_miners(char *out, size_t osz) {
    int pos = 0;
    pos += snprintf(out + pos, osz - pos, "[");

    /* Collect miner data and compute hashrates in a single query to avoid
       deadlock (compute_addr_hashrate would re-lock g_db_lock) */
    time_t cutoff = time(NULL) - 3600;
    time_t now = time(NULL);
    pthread_mutex_lock(&g_db_lock);
    sqlite3_stmt *stmt;
    const char *sql =
        "SELECT w.address, SUM(w.shares_accepted) as total_shares, "
        "MAX(w.last_share) as last, MAX(w.best_diff) as best, "
        "COALESCE(s.sum_diff, 0) as sum_diff "
        "FROM workers w "
        "LEFT JOIN (SELECT address, SUM(difficulty) as sum_diff FROM shares WHERE timestamp > ? GROUP BY address) s "
        "ON w.address = s.address "
        "WHERE w.last_share > ? GROUP BY w.address ORDER BY total_shares DESC LIMIT 100";
    if (sqlite3_prepare_v2(g_db, sql, -1, &stmt, NULL) == SQLITE_OK) {
        sqlite3_bind_int64(stmt, 1, (sqlite3_int64)(now - 3600));
        sqlite3_bind_int64(stmt, 2, (sqlite3_int64)cutoff);
        int first = 1;
        while (sqlite3_step(stmt) == SQLITE_ROW && pos < (int)osz - 512) {
            if (!first) pos += snprintf(out + pos, osz - pos, ",");
            first = 0;
            double sum_diff = sqlite3_column_double(stmt, 4);
            double hr = (sum_diff * 4294967296.0) / 3600.0;
            pos += snprintf(out + pos, osz - pos,
                "{\"address\":\"%s\",\"shares\":%d,\"last_share\":%lld,"
                "\"best_diff\":%.2f,\"hashrate\":%.2f}",
                (const char *)sqlite3_column_text(stmt, 0),
                sqlite3_column_int(stmt, 1),
                (long long)sqlite3_column_int64(stmt, 2),
                sqlite3_column_double(stmt, 3),
                hr);
        }
        sqlite3_finalize(stmt);
    }
    pthread_mutex_unlock(&g_db_lock);

    pos += snprintf(out + pos, osz - pos, "]");
    return pos;
}

/* JSON API: /api/account/<address> */
static int api_account(const char *addr, char *out, size_t osz) {
    double hr_1h = compute_addr_hashrate(addr, 3600);
    double hr_24h = compute_addr_hashrate(addr, 86400);

    int pos = 0;
    pos += snprintf(out + pos, osz - pos,
        "{\"address\":\"%s\",\"hashrate_1h\":%.2f,\"hashrate_24h\":%.2f,\"workers\":[", addr, hr_1h, hr_24h);

    pthread_mutex_lock(&g_db_lock);
    sqlite3_stmt *stmt;
    const char *sql = "SELECT worker_name, last_share, difficulty, shares_accepted, best_diff FROM workers WHERE address = ?";
    if (sqlite3_prepare_v2(g_db, sql, -1, &stmt, NULL) == SQLITE_OK) {
        sqlite3_bind_text(stmt, 1, addr, -1, SQLITE_TRANSIENT);
        int first = 1;
        while (sqlite3_step(stmt) == SQLITE_ROW && pos < (int)osz - 256) {
            if (!first) pos += snprintf(out + pos, osz - pos, ",");
            first = 0;
            pos += snprintf(out + pos, osz - pos,
                "{\"name\":\"%s\",\"last_share\":%lld,\"difficulty\":%.0f,"
                "\"shares\":%d,\"best_diff\":%.2f}",
                (const char *)sqlite3_column_text(stmt, 0),
                (long long)sqlite3_column_int64(stmt, 1),
                sqlite3_column_double(stmt, 2),
                sqlite3_column_int(stmt, 3),
                sqlite3_column_double(stmt, 4));
        }
        sqlite3_finalize(stmt);
    }

    /* Count blocks found by this address */
    int blocks_found = 0;
    sqlite3_stmt *bstmt;
    if (sqlite3_prepare_v2(g_db, "SELECT COUNT(*) FROM blocks WHERE address = ?", -1, &bstmt, NULL) == SQLITE_OK) {
        sqlite3_bind_text(bstmt, 1, addr, -1, SQLITE_TRANSIENT);
        if (sqlite3_step(bstmt) == SQLITE_ROW) blocks_found = sqlite3_column_int(bstmt, 0);
        sqlite3_finalize(bstmt);
    }
    pthread_mutex_unlock(&g_db_lock);

    pos += snprintf(out + pos, osz - pos, "],\"blocks_found\":%d}", blocks_found);
    return pos;
}

/* ─── Embedded Web Frontend ───────────────────────────────────────────────── */
static const char *HTML_PAGE =
"<!DOCTYPE html>\n"
"<html lang=\"en\">\n"
"<head>\n"
"<meta charset=\"utf-8\">\n"
"<meta name=\"viewport\" content=\"width=device-width, initial-scale=1\">\n"
"<title>DGB SHA256d Solo Mining Pool</title>\n"
"<style>\n"
"@keyframes scanline { 0% { top: -100%; } 100% { top: 100%; } }\n"
"@keyframes blink { 0%,100% { opacity: 1; } 50% { opacity: 0; } }\n"
"@keyframes glitch {\n"
"  0% { text-shadow: 2px 0 #ff0040, -2px 0 #00ffff; }\n"
"  25% { text-shadow: -2px 0 #ff0040, 2px 0 #00ffff; }\n"
"  50% { text-shadow: 2px 2px #ff0040, -2px -2px #00ffff; }\n"
"  75% { text-shadow: -2px -1px #ff0040, 2px 1px #00ffff; }\n"
"  100% { text-shadow: 2px 0 #ff0040, -2px 0 #00ffff; }\n"
"}\n"
"* { margin: 0; padding: 0; box-sizing: border-box; }\n"
"body {\n"
"  background: #0a0a0a; color: #00ff41;\n"
"  font-family: 'Courier New', monospace;\n"
"  letter-spacing: 1px; line-height: 1.6;\n"
"  overflow-x: hidden; position: relative;\n"
"}\n"
"body::after {\n"
"  content: ''; position: fixed; top: 0; left: 0;\n"
"  width: 100%; height: 100%; pointer-events: none; z-index: 999;\n"
"  background: repeating-linear-gradient(\n"
"    0deg, transparent, transparent 2px, rgba(0,255,65,0.03) 2px, rgba(0,255,65,0.03) 4px\n"
"  );\n"
"}\n"
".scanline {\n"
"  position: fixed; top: -100%; left: 0;\n"
"  width: 100%; height: 50%; pointer-events: none; z-index: 998;\n"
"  background: linear-gradient(transparent, rgba(0,255,65,0.05), transparent);\n"
"  animation: scanline 8s linear infinite;\n"
"}\n"
".container { max-width: 1100px; margin: 0 auto; padding: 20px; }\n"
".header {\n"
"  text-align: center; padding: 30px 0; border-bottom: 1px solid #00ff41;\n"
"  margin-bottom: 30px;\n"
"}\n"
".header pre {\n"
"  color: #00ff41; font-size: 10px; line-height: 1.1;\n"
"  animation: glitch 3s infinite;\n"
"}\n"
".header h2 { color: #00ffff; font-size: 14px; margin-top: 10px; }\n"
".header .fee { color: #ff0040; font-size: 12px; margin-top: 5px; }\n"
".section {\n"
"  border: 1px solid #333; margin-bottom: 20px;\n"
"  background: rgba(0,255,65,0.02);\n"
"}\n"
".section-title {\n"
"  background: #111; padding: 8px 15px;\n"
"  border-bottom: 1px solid #333;\n"
"  color: #00ffff; font-size: 13px;\n"
"}\n"
".section-body { padding: 15px; }\n"
".stats-grid { display: grid; grid-template-columns: repeat(auto-fit, minmax(200px, 1fr)); gap: 15px; }\n"
".stat-box {\n"
"  border: 1px solid #222; padding: 12px; text-align: center;\n"
"  background: rgba(0,0,0,0.3);\n"
"}\n"
".stat-box .label { color: #666; font-size: 11px; text-transform: uppercase; }\n"
".stat-box .value { color: #00ff41; font-size: 20px; margin-top: 5px; }\n"
".stat-box .value.pink { color: #ff0040; }\n"
".stat-box .value.cyan { color: #00ffff; }\n"
"table { width: 100%; border-collapse: collapse; font-size: 12px; }\n"
"th { color: #00ffff; text-align: left; padding: 8px; border-bottom: 1px solid #333; }\n"
"td { padding: 8px; border-bottom: 1px solid #1a1a1a; color: #00ff41; }\n"
"tr:hover td { background: rgba(0,255,65,0.05); }\n"
".hash { font-size: 11px; opacity: 0.8; }\n"
".status-submitted { color: #ffaa00; }\n"
".status-confirmed { color: #00ff41; }\n"
".status-orphaned { color: #ff0040; }\n"
".lookup { display: flex; gap: 10px; margin-bottom: 15px; }\n"
".lookup input {\n"
"  flex: 1; background: #111; border: 1px solid #333;\n"
"  color: #00ff41; padding: 10px; font-family: inherit;\n"
"  font-size: 13px; letter-spacing: 1px;\n"
"}\n"
".lookup input::placeholder { color: #444; }\n"
".lookup input:focus { outline: none; border-color: #00ff41; }\n"
".lookup button {\n"
"  background: #00ff41; color: #0a0a0a; border: none;\n"
"  padding: 10px 20px; font-family: inherit;\n"
"  font-weight: bold; cursor: pointer; letter-spacing: 2px;\n"
"}\n"
".lookup button:hover { background: #00ffff; }\n"
"#account-result { display: none; }\n"
".connect-info {\n"
"  font-size: 12px; color: #888;\n"
"}\n"
".connect-info code { color: #00ffff; background: #111; padding: 2px 6px; }\n"
".cursor { animation: blink 1s infinite; }\n"
".footer {\n"
"  text-align: center; padding: 20px; color: #333;\n"
"  font-size: 11px; border-top: 1px solid #1a1a1a; margin-top: 30px;\n"
"}\n"
".footer a { color: #ff0040; text-decoration: none; }\n"
"</style>\n"
"</head>\n"
"<body>\n"
"<div class=\"scanline\"></div>\n"
"<div class=\"container\">\n"
"<div class=\"header\">\n"
"<pre>\n"
" ____   _____ ____    ____   ___   ___  _     \n"
"|  _ \\ / ____|  _ \\  |  _ \\ / _ \\ / _ \\| |    \n"
"| | | | |  __| |_) | | |_) | | | | | | | |    \n"
"| | | | | |_ |  _ <  |  __/| | | | | | | |    \n"
"| |_| | |__| | |_) | | |   | |_| | |_| | |___ \n"
"|____/ \\_____|____/  |_|    \\___/ \\___/|_____|\n"
"</pre>\n"
"<h2>&gt; DGB SHA256d Solo Mining Pool_<span class=\"cursor\">|</span></h2>\n"
"<div class=\"fee\">[ 1% pool fee // 99% to block finder ]</div>\n"
"</div>\n"
"\n"
"<div class=\"section\">\n"
"<div class=\"section-title\">&gt; POOL_STATS</div>\n"
"<div class=\"section-body\">\n"
"<div class=\"stats-grid\">\n"
"<div class=\"stat-box\"><div class=\"label\">Hashrate</div><div class=\"value\" id=\"s-hashrate\">--</div></div>\n"
"<div class=\"stat-box\"><div class=\"label\">Miners</div><div class=\"value cyan\" id=\"s-miners\">--</div></div>\n"
"<div class=\"stat-box\"><div class=\"label\">Blocks Found</div><div class=\"value pink\" id=\"s-blocks\">--</div></div>\n"
"<div class=\"stat-box\"><div class=\"label\">Network Diff</div><div class=\"value\" id=\"s-netdiff\">--</div></div>\n"
"<div class=\"stat-box\"><div class=\"label\">Shares</div><div class=\"value\" id=\"s-shares\">--</div></div>\n"
"<div class=\"stat-box\"><div class=\"label\">Block Height</div><div class=\"value cyan\" id=\"s-height\">--</div></div>\n"
"<div class=\"stat-box\"><div class=\"label\">Uptime</div><div class=\"value cyan\" id=\"s-uptime\">--</div></div>\n"
"</div></div></div>\n"
"\n"
"<div class=\"section\">\n"
"<div class=\"section-title\">&gt; RECENT_BLOCKS</div>\n"
"<div class=\"section-body\">\n"
"<table><thead><tr><th>Height</th><th>Hash</th><th>Finder</th><th>Reward</th><th>Status</th><th>Conf</th></tr></thead>\n"
"<tbody id=\"blocks-table\"><tr><td colspan=\"6\">Loading...</td></tr></tbody></table>\n"
"</div></div>\n"
"\n"
"<div class=\"section\">\n"
"<div class=\"section-title\">&gt; ACCOUNT_LOOKUP</div>\n"
"<div class=\"section-body\">\n"
"<div class=\"lookup\">\n"
"<input type=\"text\" id=\"addr-input\" placeholder=\"Enter DGB address...\">\n"
"<button onclick=\"lookupAccount()\">LOOKUP</button>\n"
"</div>\n"
"<div id=\"account-result\"></div>\n"
"</div></div>\n"
"\n"
"<div class=\"section\">\n"
"<div class=\"section-title\">&gt; HOW_TO_CONNECT</div>\n"
"<div class=\"section-body connect-info\">\n"
"<p>Stratum URL: <code>stratum+tcp://pool.afflicted.sh:4444</code></p>\n"
"<p>Username: <code>YOUR_DGB_ADDRESS.workername</code></p>\n"
"<p>Password: <code>x</code> (anything)</p>\n"
"<br>\n"
"<p>This is a <strong style=\"color:#ff0040\">solo mining pool</strong>. "
"When you find a block, 99% goes directly to your address.</p>\n"
"<p>The pool takes a 1% fee to <code>" POOL_FEE_ADDR "</code></p>\n"
"</div></div>\n"
"\n"
"<div class=\"footer\">\n"
"<p>" BLOCKSIG " // DGB SHA256d Solo Pool</p>\n"
"<p><a href=\"/api/stats\">/api/stats</a> | <a href=\"/api/blocks\">/api/blocks</a> | <a href=\"/api/miners\">/api/miners</a></p>\n"
"</div>\n"
"</div>\n"
"\n"
"<script>\n"
"function fmtHash(h){return h?h.substring(0,12)+'...'+h.substring(56):'-';}\n"
"function fmtAddr(a){return a?a.substring(0,8)+'...'+a.substring(a.length-6):'-';}\n"
"function fmtHR(h){\n"
"  if(h>=1e15)return(h/1e15).toFixed(2)+' PH/s';\n"
"  if(h>=1e12)return(h/1e12).toFixed(2)+' TH/s';\n"
"  if(h>=1e9)return(h/1e9).toFixed(2)+' GH/s';\n"
"  if(h>=1e6)return(h/1e6).toFixed(2)+' MH/s';\n"
"  if(h>=1e3)return(h/1e3).toFixed(2)+' KH/s';\n"
"  return h.toFixed(2)+' H/s';\n"
"}\n"
"function fmtDiff(d){\n"
"  if(d>=1e12)return(d/1e12).toFixed(2)+'T';\n"
"  if(d>=1e9)return(d/1e9).toFixed(2)+'G';\n"
"  if(d>=1e6)return(d/1e6).toFixed(2)+'M';\n"
"  if(d>=1e3)return(d/1e3).toFixed(2)+'K';\n"
"  return d.toFixed(2);\n"
"}\n"
"function fmtUptime(s){\n"
"  var d=Math.floor(s/86400),h=Math.floor((s%86400)/3600),m=Math.floor((s%3600)/60);\n"
"  return d+'d '+h+'h '+m+'m';\n"
"}\n"
"function fmtDGB(sat){return (sat/1e8).toFixed(4)+' DGB';}\n"
"function fmtTime(ts){\n"
"  var d=new Date(ts*1000);\n"
"  return d.toLocaleString();\n"
"}\n"
"\n"
"function loadStats(){\n"
"  fetch('/api/stats').then(r=>r.json()).then(d=>{\n"
"    document.getElementById('s-hashrate').textContent=fmtHR(d.hashrate);\n"
"    document.getElementById('s-miners').textContent=d.miners+' / '+d.workers+' workers';\n"
"    document.getElementById('s-blocks').textContent=d.blocks_found;\n"
"    document.getElementById('s-netdiff').textContent=fmtDiff(d.network_difficulty);\n"
"    document.getElementById('s-shares').textContent=d.shares_accepted.toLocaleString();\n"
"    document.getElementById('s-height').textContent=d.current_height?d.current_height.toLocaleString():'--';\n"
"    document.getElementById('s-uptime').textContent=fmtUptime(d.uptime);\n"
"  }).catch(e=>console.error('Stats error:',e));\n"
"}\n"
"\n"
"function loadBlocks(){\n"
"  fetch('/api/blocks').then(r=>r.json()).then(blocks=>{\n"
"    var tb=document.getElementById('blocks-table');\n"
"    if(!blocks.length){tb.innerHTML='<tr><td colspan=\"6\" style=\"color:#666\">No blocks found yet</td></tr>';return;}\n"
"    tb.innerHTML=blocks.map(b=>\n"
"      '<tr><td>'+b.height+'</td>'\n"
"      +'<td class=\"hash\">'+fmtHash(b.hash)+'</td>'\n"
"      +'<td>'+fmtAddr(b.address)+'</td>'\n"
"      +'<td>'+fmtDGB(b.reward)+'</td>'\n"
"      +'<td class=\"status-'+b.status+'\">'+b.status+'</td>'\n"
"      +'<td>'+b.confirmations+'</td></tr>'\n"
"    ).join('');\n"
"  }).catch(e=>console.error('Blocks error:',e));\n"
"}\n"
"\n"
"function lookupAccount(){\n"
"  var addr=document.getElementById('addr-input').value.trim();\n"
"  if(!addr)return;\n"
"  var el=document.getElementById('account-result');\n"
"  el.style.display='block';\n"
"  el.innerHTML='<p style=\"color:#666\">Looking up '+addr+'...</p>';\n"
"  fetch('/api/account/'+addr).then(r=>r.json()).then(d=>{\n"
"    var html='<div class=\"stats-grid\" style=\"margin-bottom:15px\">'\n"
"      +'<div class=\"stat-box\"><div class=\"label\">Hashrate (1h)</div><div class=\"value\">'+fmtHR(d.hashrate_1h)+'</div></div>'\n"
"      +'<div class=\"stat-box\"><div class=\"label\">Hashrate (24h)</div><div class=\"value\">'+fmtHR(d.hashrate_24h)+'</div></div>'\n"
"      +'<div class=\"stat-box\"><div class=\"label\">Blocks Found</div><div class=\"value pink\">'+d.blocks_found+'</div></div>'\n"
"      +'</div>';\n"
"    if(d.workers&&d.workers.length){\n"
"      html+='<table><thead><tr><th>Worker</th><th>Diff</th><th>Shares</th><th>Best Diff</th><th>Last Share</th></tr></thead><tbody>';\n"
"      d.workers.forEach(w=>{\n"
"        html+='<tr><td>'+w.name+'</td><td>'+w.difficulty+'</td><td>'+w.shares+'</td>'\n"
"          +'<td>'+fmtDiff(w.best_diff)+'</td><td>'+fmtTime(w.last_share)+'</td></tr>';\n"
"      });\n"
"      html+='</tbody></table>';\n"
"    } else { html+='<p style=\"color:#666\">No workers found for this address</p>'; }\n"
"    el.innerHTML=html;\n"
"  }).catch(e=>{el.innerHTML='<p style=\"color:#ff0040\">Error looking up address</p>';});\n"
"}\n"
"\n"
"document.getElementById('addr-input').addEventListener('keypress',function(e){\n"
"  if(e.key==='Enter')lookupAccount();\n"
"});\n"
"\n"
"loadStats(); loadBlocks();\n"
"setInterval(loadStats, 10000);\n"
"setInterval(loadBlocks, 15000);\n"
"</script>\n"
"</body>\n"
"</html>\n";

/* ─── HTTP request handler ────────────────────────────────────────────────── */
static void http_handle_request(int fd) {
    char req[4096];
    ssize_t n = recv(fd, req, sizeof(req) - 1, 0);
    if (n <= 0) { close(fd); return; }
    req[n] = '\0';

    /* Parse method and path */
    char method[8] = "", path[512] = "";
    sscanf(req, "%7s %511s", method, path);

    if (strcmp(method, "GET") != 0) {
        const char *r = "HTTP/1.1 405 Method Not Allowed\r\nContent-Length: 0\r\n\r\n";
        send(fd, r, strlen(r), 0);
        close(fd);
        return;
    }

    char *resp_body = malloc(HTTP_MAX_RESP);
    int body_len = 0;
    const char *content_type = "application/json";

    if (strcmp(path, "/") == 0 || strcmp(path, "/index.html") == 0) {
        content_type = "text/html; charset=utf-8";
        body_len = snprintf(resp_body, HTTP_MAX_RESP, "%s", HTML_PAGE);
    } else if (strcmp(path, "/api/stats") == 0) {
        body_len = api_stats(resp_body, HTTP_MAX_RESP);
    } else if (strcmp(path, "/api/blocks") == 0) {
        body_len = api_blocks(resp_body, HTTP_MAX_RESP);
    } else if (strcmp(path, "/api/miners") == 0) {
        body_len = api_miners(resp_body, HTTP_MAX_RESP);
    } else if (strncmp(path, "/api/account/", 13) == 0) {
        const char *addr = path + 13;
        if (strlen(addr) > 0 && strlen(addr) < 64) {
            body_len = api_account(addr, resp_body, HTTP_MAX_RESP);
        } else {
            body_len = snprintf(resp_body, HTTP_MAX_RESP, "{\"error\":\"invalid address\"}");
        }
    } else {
        const char *r = "HTTP/1.1 404 Not Found\r\nContent-Length: 14\r\n\r\n{\"error\":\"404\"}";
        send(fd, r, strlen(r), 0);
        free(resp_body);
        close(fd);
        return;
    }

    /* Send HTTP response */
    char header[512];
    int hlen = snprintf(header, sizeof(header),
        "HTTP/1.1 200 OK\r\n"
        "Content-Type: %s\r\n"
        "Content-Length: %d\r\n"
        "Access-Control-Allow-Origin: *\r\n"
        "Cache-Control: no-cache\r\n"
        "Connection: close\r\n"
        "\r\n", content_type, body_len);

    send(fd, header, hlen, 0);
    /* Send body in chunks to handle large responses */
    size_t sent = 0;
    while (sent < (size_t)body_len) {
        ssize_t w = send(fd, resp_body + sent, body_len - sent, 0);
        if (w <= 0) break;
        sent += w;
    }

    free(resp_body);
    close(fd);
}

/* ─── HTTP worker thread (one per request) ────────────────────────────────── */
static void *http_worker(void *arg) {
    int fd = (int)(intptr_t)arg;
    http_handle_request(fd);
    return NULL;
}

/* ─── HTTP server thread ──────────────────────────────────────────────────── */
static void *http_thread(void *arg) {
    (void)arg;
    int srv = socket(AF_INET, SOCK_STREAM, 0);
    if (srv < 0) {
        LOGE("HTTP socket() failed: %s", strerror(errno));
        return NULL;
    }
    int opt = 1;
    setsockopt(srv, SOL_SOCKET, SO_REUSEADDR, &opt, sizeof(opt));

    struct sockaddr_in sa;
    memset(&sa, 0, sizeof(sa));
    sa.sin_family = AF_INET;
    sa.sin_addr.s_addr = INADDR_ANY;
    sa.sin_port = htons(g_http_port);

    if (bind(srv, (struct sockaddr *)&sa, sizeof(sa)) < 0) {
        LOGE("HTTP bind() failed on port %d: %s", g_http_port, strerror(errno));
        close(srv);
        return NULL;
    }
    listen(srv, 64);
    LOGI("HTTP dashboard listening on port %d", g_http_port);

    while (1) {
        struct sockaddr_in client_sa;
        socklen_t slen = sizeof(client_sa);
        int fd = accept(srv, (struct sockaddr *)&client_sa, &slen);
        if (fd < 0) {
            usleep(10000);
            continue;
        }
        /* Set a short timeout for HTTP recv and send */
        struct timeval tv = { .tv_sec = 5, .tv_usec = 0 };
        setsockopt(fd, SOL_SOCKET, SO_RCVTIMEO, &tv, sizeof(tv));
        setsockopt(fd, SOL_SOCKET, SO_SNDTIMEO, &tv, sizeof(tv));

        pthread_t t;
        if (pthread_create(&t, NULL, http_worker, (void *)(intptr_t)fd) == 0) {
            pthread_detach(t);
        } else {
            /* Thread creation failed, handle inline as fallback */
            http_handle_request(fd);
        }
    }
    return NULL;
}

/* ─── Poll thread (template + block confirmations) ────────────────────────── */
static void *poll_thread(void *arg) {
    (void)arg;
    time_t last_stats = time(NULL);
    time_t last_confirm = time(NULL);
    while (1) {
        if (fetch_template())
            notify_all();

        time_t now = time(NULL);
        if (now - last_stats >= 300) {
            print_stats();
            last_stats = now;
        }

        /* Check block confirmations every 60s */
        if (now - last_confirm >= 60) {
            db_check_confirmations();
            last_confirm = now;
        }

        usleep(POLL_MS * 1000);
    }
    return NULL;
}

/* ─── Accept loop ─────────────────────────────────────────────────────────── */
static void accept_loop(int srv) {
    while (1) {
        struct sockaddr_in sa;
        socklen_t slen = sizeof(sa);
        int fd = accept(srv, (struct sockaddr *)&sa, &slen);
        if (fd < 0) {
            usleep(10000);
            continue;
        }

        pthread_mutex_lock(&g_cli_lock);

        int slot = -1;
        for (int i = 0; i < MAX_CLIENTS; i++) {
            if (!g_clients[i].active) { slot = i; break; }
        }
        if (slot < 0) {
            LOGW("Max clients reached, rejecting");
            close(fd);
            pthread_mutex_unlock(&g_cli_lock);
            continue;
        }

        client_t *c = &g_clients[slot];
        memset(c, 0, sizeof(*c));
        c->fd = fd;
        c->active = 1;
        c->diff = VARDIFF_MIN;

        /* Store client IP */
        strncpy(c->ip_addr, inet_ntoa(sa.sin_addr), INET_ADDRSTRLEN - 1);
        c->ip_addr[INET_ADDRSTRLEN - 1] = '\0';

        u32 en1_val = __sync_fetch_and_add(&g_extranonce_counter, 1);
        snprintf(c->extranonce1, sizeof(c->extranonce1), "%08x", en1_val);

        pthread_create(&c->tid, NULL, client_thread, c);
        pthread_detach(c->tid);
        pthread_mutex_unlock(&g_cli_lock);

        LOGI("Accepted connection from %s slot=%d en1=%s",
             c->ip_addr, slot, c->extranonce1);
    }
}

/* ─── Stats ───────────────────────────────────────────────────────────────── */
static void print_stats(void) {
    time_t now = time(NULL);
    int uptime = (int)(now - g_start_time);
    int days = uptime / 86400;
    int hours = (uptime % 86400) / 3600;
    int mins = (uptime % 3600) / 60;
    int secs = uptime % 60;

    int miners = 0;
    pthread_mutex_lock(&g_cli_lock);
    for (int i = 0; i < MAX_CLIENTS; i++)
        if (g_clients[i].active) miners++;
    pthread_mutex_unlock(&g_cli_lock);

    double hr = compute_hashrate(3600);
    char hr_str[64];
    format_hashrate(hr, hr_str, sizeof(hr_str));

    printf("\n");
    pool_log(C_CYAN, "STATS", "==============================================");
    pool_log(C_CYAN, "STATS", "  Uptime:   %dd %dh %dm %ds", days, hours, mins, secs);
    pool_log(C_CYAN, "STATS", "  Hashrate: %s", hr_str);
    pool_log(C_CYAN, "STATS", "  Miners:   %d connected", miners);
    pool_log(C_GREEN,"STATS", "  Accepted: %llu shares", (unsigned long long)g_shares_accepted);
    pool_log(C_RED,  "STATS", "  Rejected: %llu shares", (unsigned long long)g_shares_rejected);
    pool_log(C_YELLOW,"STATS","  Stale:    %llu shares", (unsigned long long)g_shares_stale);
    pool_log(C_YELLOW,"STATS","  Dupes:    %llu shares", (unsigned long long)g_shares_duplicate);

    char best_str[64];
    if (g_best_diff >= 1e12)       snprintf(best_str, sizeof(best_str), "%.2fT", g_best_diff / 1e12);
    else if (g_best_diff >= 1e9)   snprintf(best_str, sizeof(best_str), "%.2fB", g_best_diff / 1e9);
    else if (g_best_diff >= 1e6)   snprintf(best_str, sizeof(best_str), "%.2fM", g_best_diff / 1e6);
    else if (g_best_diff >= 1e3)   snprintf(best_str, sizeof(best_str), "%.2fK", g_best_diff / 1e3);
    else                           snprintf(best_str, sizeof(best_str), "%.2f",   g_best_diff);

    pool_log(C_WHITE,"STATS", "  Best:     %s", best_str);
    {
        double net_diff = compute_net_diff();
        if (net_diff > 0) {
            char nd[64];
            if (net_diff >= 1e12)       snprintf(nd, sizeof(nd), "%.2fT", net_diff / 1e12);
            else if (net_diff >= 1e9)   snprintf(nd, sizeof(nd), "%.2fB", net_diff / 1e9);
            else if (net_diff >= 1e6)   snprintf(nd, sizeof(nd), "%.2fM", net_diff / 1e6);
            else if (net_diff >= 1e3)   snprintf(nd, sizeof(nd), "%.2fK", net_diff / 1e3);
            else                        snprintf(nd, sizeof(nd), "%.2f",  net_diff);
            pool_log(C_WHITE,"STATS", "  Network:  %s diff", nd);
        }
    }
    pool_log(C_PURPLE,"STATS","  Blocks:   %llu found, %llu accepted",
             (unsigned long long)g_blocks_found, (unsigned long long)g_blocks_accepted);
    if (g_blocks_found > 0) {
        char buf[512];
        int bp = 0;
        u64 count = g_blocks_found;
        u64 start = (count > BLOCK_LOG_SIZE) ? count - BLOCK_LOG_SIZE : 0;
        for (u64 i = start; i < count && bp < (int)sizeof(buf) - 12; i++) {
            if (bp > 0) bp += snprintf(buf + bp, sizeof(buf) - bp, ", ");
            bp += snprintf(buf + bp, sizeof(buf) - bp, "%u", g_found_heights[i % BLOCK_LOG_SIZE]);
        }
        buf[bp] = '\0';
        pool_log(C_PURPLE,"STATS","  Found:    [%s]", buf);
    }
    if (g_blocks_accepted > 0) {
        char buf[512];
        int bp = 0;
        u64 count = g_blocks_accepted;
        u64 start = (count > BLOCK_LOG_SIZE) ? count - BLOCK_LOG_SIZE : 0;
        for (u64 i = start; i < count && bp < (int)sizeof(buf) - 12; i++) {
            if (bp > 0) bp += snprintf(buf + bp, sizeof(buf) - bp, ", ");
            bp += snprintf(buf + bp, sizeof(buf) - bp, "%u", g_accepted_heights[i % BLOCK_LOG_SIZE]);
        }
        buf[bp] = '\0';
        pool_log(C_GREEN, "STATS","  Accepted: [%s]", buf);
    }
    pool_log(C_CYAN, "STATS", "==============================================");
    printf("\n");
}

static void dump_stats_and_exit(int sig) {
    (void)sig;
    print_stats();
    pool_log(C_YELLOW, "SHUT", "Caught signal %d, shutting down...", sig);
    if (g_db) sqlite3_close(g_db);
    exit(0);
}

/* ─── main ────────────────────────────────────────────────────────────────── */
int main(int argc, char **argv) {
    if (argc < 5) {
        fprintf(stderr,
                "Usage: %s <rpc_host> <rpc_port> <rpc_user> <rpc_pass> [stratum_port] [http_port] [db_path]\n"
                "\n"
                "DGB SHA256d Solo Mining Pool - 1%% fee to " POOL_FEE_ADDR "\n"
                "\n"
                "Example:\n"
                "  %s 127.0.0.1 14022 dgbrpc dgbrpcpass 3333 8080 pool.db\n"
                "\n"
                "Defaults: stratum=3333, http=8080, db=pool.db\n"
                "Miners connect as: DGB_ADDRESS.workername\n",
                argv[0], argv[0]);
        return 1;
    }

    strncpy(g_rpc_host, argv[1], sizeof(g_rpc_host) - 1);
    g_rpc_port = atoi(argv[2]);
    strncpy(g_rpc_user, argv[3], sizeof(g_rpc_user) - 1);
    strncpy(g_rpc_pass, argv[4], sizeof(g_rpc_pass) - 1);
    if (argc >= 6) g_stratum_port = atoi(argv[5]);
    if (argc >= 7) g_http_port = atoi(argv[6]);
    if (argc >= 8) strncpy(g_db_path, argv[7], sizeof(g_db_path) - 1);

    signal(SIGPIPE, SIG_IGN);
    signal(SIGINT,  dump_stats_and_exit);
    signal(SIGTERM, dump_stats_and_exit);
    curl_global_init(CURL_GLOBAL_ALL);
    memset(g_clients, 0, sizeof(g_clients));

    g_start_time = time(NULL);
    LOGI("DGB SHA256d Solo Mining Pool");
    LOGI("Block signature: %s", BLOCKSIG);
    LOGI("Pool fee: %d%% to %s", POOL_FEE_PCT, POOL_FEE_ADDR);

    /* Pre-compute fee address scriptPubKey */
    if (!addr_to_script(POOL_FEE_ADDR, g_fee_pkscript)) {
        LOGE("Invalid pool fee address: %s", POOL_FEE_ADDR);
        return 1;
    }
    LOGI("Fee address verified: %s", POOL_FEE_ADDR);

    /* Initialize SQLite database */
    if (!db_init(g_db_path)) {
        LOGE("Failed to initialize database");
        return 1;
    }

    /* Verify RPC connection */
    LOGI("Testing RPC connection to %s:%d...", g_rpc_host, g_rpc_port);
    char *test = rpc_call("getblockcount", "[]");
    if (!test) {
        LOGE("RPC connection failed. Check credentials and node status.");
        return 1;
    }
    {
        const char *r = json_find_result(test);
        if (r) {
            char count[32] = "";
            int i = 0;
            while (*r && *r != ',' && *r != '}' && *r != ' ' && i < 31)
                count[i++] = *r++;
            count[i] = '\0';
            LOGI("Connected. Block count: %s", count);
        }
    }
    free(test);

    /* Fetch first template */
    LOGI("Fetching initial block template...");
    int retries = 0;
    while (!fetch_template()) {
        retries++;
        if (retries % 10 == 0)
            LOGI("Still waiting for block template... (%d attempts)", retries);
        sleep(2);
    }

    /* Start poll thread */
    pthread_t ptid;
    pthread_create(&ptid, NULL, poll_thread, NULL);
    pthread_detach(ptid);

    /* Start HTTP server thread */
    pthread_t htid;
    pthread_create(&htid, NULL, http_thread, NULL);
    pthread_detach(htid);

    /* Listen for stratum connections */
    int srv = socket(AF_INET, SOCK_STREAM, 0);
    if (srv < 0) {
        LOGE("socket() failed: %s", strerror(errno));
        return 1;
    }
    int opt = 1;
    setsockopt(srv, SOL_SOCKET, SO_REUSEADDR, &opt, sizeof(opt));
    setsockopt(srv, IPPROTO_TCP, TCP_NODELAY, &opt, sizeof(opt));

    struct sockaddr_in sa;
    memset(&sa, 0, sizeof(sa));
    sa.sin_family = AF_INET;
    sa.sin_addr.s_addr = INADDR_ANY;
    sa.sin_port = htons(g_stratum_port);

    if (bind(srv, (struct sockaddr *)&sa, sizeof(sa)) < 0) {
        LOGE("bind() failed on port %d: %s", g_stratum_port, strerror(errno));
        return 1;
    }
    listen(srv, 64);

    LOGI("===================================================");
    LOGI("  Stratum server on port %d", g_stratum_port);
    LOGI("  HTTP dashboard on port %d", g_http_port);
    LOGI("  Connect: stratum+tcp://YOUR_IP:%d", g_stratum_port);
    LOGI("  Worker:  DGB_ADDRESS.workername");
    LOGI("  Fee:     %d%% to %s", POOL_FEE_PCT, POOL_FEE_ADDR);
    LOGI("===================================================");

    accept_loop(srv);
    return 0;
}
