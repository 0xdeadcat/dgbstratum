/*
 * dgbstratum.c - Full Stratum V1 server for DigiByte SHA256d solo mining
 *
 * Compile:
 *   gcc -O2 -o dgbstratum dgbstratum.c -lcurl -lpthread -lssl -lcrypto -lm
 *
 * Usage:
 *   ./dgbstratum <rpc_host> <rpc_port> <rpc_user> <rpc_pass> <wallet_addr> [stratum_port]
 *
 * Example:
 *   ./dgbstratum 127.0.0.1 14022 dgbrpc secretpass DKgKE3VkvzQ9gAFUboanjPMVJinCNgQxgU 3333
 *
 * Features:
 *   - Full getblocktemplate integration
 *   - Correct coinbase with BIP34 height, blocksig, extranonce
 *   - Real base58check decode -> P2PKH scriptPubKey
 *   - Full merkle tree construction from all transactions
 *   - Block header PoW check before submitblock
 *   - vardiff per client
 *   - submitblock on valid solution
 *   - mining.notify on new block
 *   - Threads per client
 *
 * Byte order conventions (critical!):
 *   - GBT gives: prevhash, txid "hash" in RPC display order (reversed from internal)
 *   - Stratum sends prevhash in standard format (GBT 8-char groups reversed)
 *   - Server reconstructs header prevhash by full 32-byte reversal of GBT hex
 *   - Merkle tree operates on INTERNAL byte order (natural sha256d output, NOT reversed)
 *   - Block header integer fields (version, ntime, nbits, nonce) are little-endian
 *   - Block header hash fields (prevhash, merkle root) are raw uint256 m_data bytes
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

/* ─── DigiByte protocol constants ───────────────────────────────────────────
 *
 * Source: DigiByte-Core/digibyte (v8.26.2, Jan 2026)
 *   src/primitives/block.h    — algo enums, version bit layout
 *   src/primitives/block.cpp  — GetAlgo(), GetPoWAlgoHash()
 *   src/pow.cpp               — CheckProofOfWork()
 *   src/versionbits.h         — VERSIONBITS_TOP_BITS, VERSIONBITS_TOP_MASK
 *   src/versionbits.cpp       — ComputeBlockVersion()
 *   src/kernel/chainparams.cpp — consensus params, deployment bit assignments
 *   src/rpc/mining.cpp        — getblocktemplate, submitblock
 *
 * Block header: 80 bytes
 *   nVersion(4 LE) + hashPrevBlock(32 raw) + hashMerkleRoot(32 raw) +
 *   nTime(4 LE) + nBits(4 LE) + nNonce(4 LE)
 *
 * PoW for SHA256D: SHA256d(header_80) <= target_from_nbits
 *   block.cpp: GetPoWAlgoHash() case ALGO_SHA256D returns GetHash()
 *   pow.cpp:   CheckProofOfWork(hash, nBits, params)
 */

/* Algo identification: nVersion bits 8-11
 *
 * block.h:
 *   BLOCK_VERSION_DEFAULT  = 2
 *   BLOCK_VERSION_ALGO     = (15 << 8)   = 0xF00  (mask for bits 8-11)
 *   BLOCK_VERSION_SHA256D  = (2 << 8)    = 0x200
 *   ALGO_SHA256D           = 0
 *
 * block.cpp GetAlgo():
 *   return algo enum based on (nVersion & BLOCK_VERSION_ALGO)
 *
 * block.cpp GetPoWAlgoHash():
 *   case ALGO_SHA256D: return GetHash()   (plain SHA256d of 80-byte header)
 */
#define DGB_BLOCK_VERSION_ALGO      (15 << 8)   /* 0xF00 */
#define DGB_BLOCK_VERSION_SHA256D   (2 << 8)    /* 0x200 */

/* BIP9 versionbits (versionbits.h):
 *   VERSIONBITS_TOP_BITS  = 0x20000000UL   (bit 29 set = BIP9 active)
 *   VERSIONBITS_TOP_MASK  = 0xF0000000UL   (bits 28-31)
 *   VERSIONBITS_NUM_BITS  = 29
 *
 * versionbits.cpp ComputeBlockVersion():
 *   nVersion = VERSIONBITS_TOP_BITS | BLOCK_VERSION_DEFAULT
 *   then OR in any active/locked-in deployment bit masks
 *   then OR in GetVersionForAlgo(algo)
 *   For SHA256D base (no deployments): 0x20000000 | 0x2 | 0x200 = 0x20000202
 *
 * kernel/chainparams.cpp deployment bits (mainnet):
 *   DEPLOYMENT_TESTDUMMY  bit = 27
 *   DEPLOYMENT_TAPROOT    bit = 2
 */
#define DGB_VERSIONBITS_TOP_BITS    0x20000000UL
#define DGB_VERSIONBITS_TOP_MASK    0xF0000000UL

/* Version rolling mask for stratum (BIP310 / overt ASICBoost).
 *
 * Rollable:  bits 13-28 (0x1fffe000) — 16 bits for miner nonce space
 * Protected: bits 0-7   (BLOCK_VERSION_DEFAULT = 2)
 *            bits 8-11  (BLOCK_VERSION_ALGO, algo selector)
 *            bit  12    (reserved)
 *            bits 29-31 (includes VERSIONBITS_TOP_BITS = 0x20000000)
 *
 * Note: bit 28 is rollable despite being in VERSIONBITS_TOP_MASK (0xF0000000).
 * The BIP9 condition (versionbits.cpp) checks (nVersion & TOP_MASK) == TOP_BITS,
 * meaning bit 28 must be 0 for BIP9 signaling. Miners rolling bit 28 to 1 will
 * not break consensus but will prevent that block from being seen as BIP9-signaling.
 * In practice this is fine for SHA256D solo mining.
 */
#define DGB_VERSION_ROLLING_MASK    0x1fffe000UL

/* ─── tunables ──────────────────────────────────────────────────────────────── */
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
#define NTIME_MAX_FUTURE  7200   /* MAX_FUTURE_BLOCK_TIME per validation.cpp */
#define TMPL_REFRESH_S    30     /* same-prevhash template refresh interval */

/* ─── types ─────────────────────────────────────────────────────────────────── */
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
} client_t;

/*
 * job_t holds everything needed to reconstruct a block from a stratum submit.
 * All hashes stored in INTERNAL byte order (natural sha256d) unless noted.
 */
typedef struct {
    char   job_id[16];

    /* Prevhash sent to miners via stratum (standard format, 64 hex chars) */
    char   stratum_prevhash[65];

    /* Internal byte order prevhash for block header (32 bytes binary) */
    u8     header_prevhash[32];

    char   coinb1[2048];
    char   coinb2[512];

    /* Merkle branch hashes in INTERNAL byte order hex */
    char   merkle_branch[64][65];
    int    merkle_count;

    /* version as 8-char hex (block.h: nVersion is int32_t LE in header) */
    char   version_hex[9];
    u32    version_le;

    /* nbits as 8-char hex string (as GBT gives it) */
    char   nbits_hex[9];
    u32    nbits_le;

    /* ntime as 8-char hex of the 32-bit value (big-endian print, like version/nbits) */
    char   ntime_hex[9];
    u32    ntime_le;

    /* Minimum allowed ntime from GBT (MTP + 1).
     * DGB Core: ContextualCheckBlockHeader() rejects block.nTime <= MTP.
     * GBT "mintime" = MTP + 1, so ntime >= mintime is valid. */
    u32    mintime;

    u32    height;
    u64    coinbasevalue;
    int    clean;

    /* SegWit witness commitment from GBT (hex string of the full scriptPubKey).
     * Required for blocks containing segwit transactions.
     * Format: OP_RETURN(6a) + push_36(24) + commitment_header(aa21a9ed) + hash(32)
     * Total scriptPubKey: 38 bytes (1 + 1 + 4 + 32) */
    char   witness_commitment[80]; /* up to 38 bytes = 76 hex chars + null */
    int    has_witness_commitment;

    /* Snapshot of transaction data for block assembly */
    int    txcount;
    /* We store tx data hex and internal-order txids separately */
    char   (*tx_data)[MAX_TX_HEX];   /* raw tx hex from GBT */
    u8     (*tx_hash)[32];     /* internal byte order tx hashes for merkle */
} job_t;

/* ─── globals ───────────────────────────────────────────────────────────────── */
static char     g_rpc_host[128];
static int      g_rpc_port;
static char     g_rpc_user[128];
static char     g_rpc_pass[256];
static char     g_wallet[128];
static int      g_stratum_port = 3333;

static pthread_mutex_t g_job_lock = PTHREAD_MUTEX_INITIALIZER;
static pthread_mutex_t g_cli_lock = PTHREAD_MUTEX_INITIALIZER;
static job_t   *g_job = NULL;
static char     g_best_prev[65];  /* RPC display order prevhash for dedup */

/* Job ring buffer — keep recent jobs so stale shares can still be validated */
#define JOB_HISTORY_SIZE 8
static job_t   *g_job_history[JOB_HISTORY_SIZE];
static int      g_job_history_idx = 0;
static time_t   g_last_tmpl_time = 0;

static client_t g_clients[MAX_CLIENTS];
static u32      g_extranonce_counter = 0;

/* ─── statistics ────────────────────────────────────────────────────────────── */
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

/* ─── logging ───────────────────────────────────────────────────────────────── */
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

/* ─── binary / hex helpers ──────────────────────────────────────────────────── */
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

/* Reverse bytes in place */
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

/* ─── SHA256d ───────────────────────────────────────────────────────────────── */
static void sha256d(const u8 *data, size_t n, u8 out[32]) {
    u8 tmp[32];
    SHA256(data, n, tmp);
    SHA256(tmp, 32, out);
}

/* ─── Base58check decode ────────────────────────────────────────────────────── */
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

/* Build P2PKH scriptPubKey hex from a DGB address (version 0x1e) */
static int addr_to_p2pkh(const char *addr, char *script_hex) {
    u8 dec[25];
    if (!base58check_decode(addr, dec)) return 0;
    if (dec[0] != 0x1e) return 0; /* DGB mainnet P2PKH version byte */
    u8 script[25];
    script[0]  = 0x76; /* OP_DUP */
    script[1]  = 0xa9; /* OP_HASH160 */
    script[2]  = 0x14; /* push 20 */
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

/* Decode bech32 address to witness program. Returns 1 on success or 0 on failure.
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

/* ─── Stratum prevhash encoding ─────────────────────────────────────────────
 *
 * GBT previousblockhash = uint256::GetHex() = full byte reversal of m_data.
 *   (src/uint256.cpp: GetHex reverses all 32 bytes then hex-encodes)
 *
 * Block header hashPrevBlock = uint256::Serialize() = m_data bytes as-is.
 *   (src/uint256.h: Serialize writes m_data directly)
 *
 * Therefore: header bytes = full byte reversal of decoded GBT hex.
 *
 * Stratum V1 prevhash convention (standard, per cgminer/Bitaxe/BFGMiner):
 *   Send the 32 internal bytes with each 4-byte word byte-reversed, hex-encoded.
 *   Equivalently: take GBT hex, reverse the order of the eight 8-char groups.
 *   The miner hex-decodes, then byte-swaps each 4-byte word -> correct header bytes.
 *
 * Server-side header reconstruction: full 32-byte reversal of GBT hex.
 */

/* Convert GBT prevhash (display order) to standard stratum prevhash format.
 * Reverses the order of eight 4-byte (8 hex char) groups.
 *   GBT:     G0 G1 G2 G3 G4 G5 G6 G7
 *   Stratum: G7 G6 G5 G4 G3 G2 G1 G0
 * Miner byte-swaps each 4-byte word to recover internal byte order. */
static void gbt_to_stratum_prevhash(const char *gbt_hex, char *stratum_hex) {
    for (int i = 0; i < 8; i++)
        memcpy(stratum_hex + i * 8, gbt_hex + (7 - i) * 8, 8);
    stratum_hex[64] = '\0';
}

/* Convert GBT prevhash to the bytes that go in the block header.
 * Full 32-byte reversal: GBT hex is GetHex() output (reversed m_data),
 * so reversing it back gives the original m_data = serialized header bytes. */
static void prevhash_to_header_bytes(const char *gbt_hex, u8 header_bytes[32]) {
    u8 raw[32];
    hex2bin(gbt_hex, raw, 32);
    for (int i = 0; i < 32; i++)
        header_bytes[i] = raw[31 - i];
}

/* ─── Merkle tree ───────────────────────────────────────────────────────────
 *
 * All hashes in INTERNAL byte order (raw sha256d output).
 * This is critical — Bitcoin/DGB merkle trees use the natural hash, not the
 * display-reversed txid.
 */

/* Build merkle branch: the list of sibling hashes needed to compute the root
 * starting from the coinbase (index 0). */
static void build_merkle_branch(u8 hashes[][32], int n,
                                 u8 branch[][32], int *bcount) {
    *bcount = 0;
    if (n <= 1) return;

    /* Working copy */
    u8 (*work)[32] = malloc((n + 2) * 32);
    for (int i = 0; i < n; i++)
        memcpy(work[i], hashes[i], 32);

    int idx = 0;
    while (n > 1) {
        /* If odd, duplicate last */
        if (n & 1) {
            memcpy(work[n], work[n - 1], 32);
            n++;
        }
        /* Save sibling of current index */
        int sib = idx ^ 1;
        memcpy(branch[*bcount], work[sib], 32);
        (*bcount)++;

        /* Hash pairs */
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

/* Compute merkle root from coinbase hash + branch (all internal order) */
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

/* ─── CURL / JSON-RPC ────────────────────────────────────────────────────────── */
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

    /* Build JSON-RPC request — use dynamic allocation for large params */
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

/* ─── JSON helpers ───────────────────────────────────────────────────────────
 *
 * Minimal but correct JSON parsing. We need to handle GBT responses which
 * can be quite large with many transactions.
 */

/* Skip whitespace */
static const char *json_skip_ws(const char *p) {
    while (*p == ' ' || *p == '\n' || *p == '\r' || *p == '\t') p++;
    return p;
}

/* Skip a JSON value (string, number, object, array, bool, null).
 * Returns pointer past the value. */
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
    /* number, bool, null */
    while (*p && *p != ',' && *p != '}' && *p != ']' && *p != ' '
           && *p != '\n' && *p != '\r' && *p != '\t')
        p++;
    return p;
}

/* Find a key at the top level of a JSON object.
 * `json` must point at '{'.
 * Returns pointer to the value (after the ':'), or NULL. */
static const char *json_find_key(const char *json, const char *key) {
    if (!json) return NULL;
    json = json_skip_ws(json);
    if (*json != '{') return NULL;
    const char *p = json + 1;

    while (1) {
        p = json_skip_ws(p);
        if (*p == '}' || !*p) return NULL;
        if (*p == ',') { p++; continue; }

        /* Expect a string key */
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

        /* Check if this key matches */
        if ((int)strlen(key) == klen && memcmp(kstart, key, klen) == 0) {
            return p;
        }

        /* Skip this value */
        p = json_skip_value(p);
    }
}

/* Extract a string value. Returns 1 on success. */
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

/* Extract a numeric value as string. Returns 1 on success. */
static int json_get_number(const char *json, const char *key, char *out, int osz) {
    const char *v = json_find_key(json, key);
    if (!v) return 0;
    /* Could be a number or a string containing a number */
    if (*v == '"') {
        return json_get_string(json, key, out, osz);
    }
    int i = 0;
    while (*v && *v != ',' && *v != '}' && *v != ']' && *v != ' '
           && *v != '\n' && *v != '\r' && i < osz - 1)
        out[i++] = *v++;
    out[i] = '\0';
    return i > 0;
}

/* Get pointer to array value for key. Returns pointer to '['. */
static const char *json_get_array(const char *json, const char *key) {
    const char *v = json_find_key(json, key);
    if (!v || *v != '[') return NULL;
    return v;
}

/* Iterate objects in a JSON array. Returns pointer to nth '{' object, or NULL. */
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

/* Find "result" object in RPC response */
static const char *json_find_result(const char *resp) {
    /* The response is a top-level object with "result" key */
    const char *v = json_find_key(resp, "result");
    return v;
}

/* ─── Coinbase builder ───────────────────────────────────────────────────────
 *
 * Builds the coinbase transaction split into coinb1 and coinb2 hex strings.
 * The split point is where extranonce1 + extranonce2 go:
 *   full_coinbase = coinb1_hex + extranonce1_hex + extranonce2_hex + coinb2_hex
 *
 * coinb1 = version + vin_count + prevout + scriptSig_len + height_push + blocksig
 * coinb2 = sequence + vout_count + outputs + locktime
 *
 * If witness_commitment is provided (from GBT's default_witness_commitment),
 * we add it as a second output with value=0. The coinbase tx itself is then
 * a segwit tx: the block submission format includes marker+flag+witness, but
 * the txid (for merkle tree) uses the legacy non-witness serialization.
 *
 * The coinb1/coinb2 split contains the LEGACY (non-witness) serialization.
 * When assembling the block for submitblock, we reconstruct the full segwit
 * serialization with witness data.
 */
static int build_coinbase(u32 height, u64 cbval, const char *addr,
                           const char *witness_commitment,
                           char *coinb1, char *coinb2) {
    char pkscript[90];
    if (!addr_to_script(addr, pkscript)) {
        LOGE("Failed to decode wallet address: %s", addr);
        return 0;
    }

    u8 buf[2048];
    int pos = 0;

    /* tx version = 2 (LE) — BIP68 requires version >= 2 for nSequence semantics */
    write_le32(buf + pos, 2);
    pos += 4;

    /* coinb1/coinb2 are LEGACY serialization (no marker/flag/witness).
     * The segwit marker (0x00) + flag (0x01) are added at block assembly
     * time in process_share(), because the merkle tree uses txid which
     * is the hash of the legacy (non-witness) serialization. */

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

    /* BIP34: push block height (little-endian, minimal encoding) */
    if (height == 0) {
        /* Special case: height 0 -> OP_0 */
        ss[ss_pos++] = 0x00;
    } else if (height <= 0xff) {
        /* NOTE: if high bit set, need 2 bytes to avoid sign extension */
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
            ss[ss_pos++] = 0x00; /* sign extension: prevent negative in script */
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

    /* End of coinb1 */
    bin2hex(buf, pos, coinb1);

    /* ─── coinb2: sequence + vout + locktime ─── */
    u8 buf2[512];
    int p2 = 0;

    /* sequence = 0xffffffff */
    write_le32(buf2 + p2, 0xffffffff);
    p2 += 4;

    /* Determine number of outputs */
    int has_wc = (witness_commitment && witness_commitment[0]);
    int nout = has_wc ? 2 : 1;
    buf2[p2++] = (u8)nout;

    /* Output 0: payout to miner */
    write_le64(buf2 + p2, cbval);
    p2 += 8;
    u8 pkb[25];
    int pklen = hex2bin(pkscript, pkb, 25);
    p2 += write_varint(buf2 + p2, (u64)pklen);
    memcpy(buf2 + p2, pkb, pklen);
    p2 += pklen;

    /* Output 1: witness commitment (if present) */
    if (has_wc) {
        /* value = 0 */
        write_le64(buf2 + p2, 0);
        p2 += 8;

        /* scriptPubKey = the witness commitment from GBT */
        u8 wc_bin[64];
        int wc_len = hex2bin(witness_commitment, wc_bin, sizeof(wc_bin));
        p2 += write_varint(buf2 + p2, (u64)wc_len);
        memcpy(buf2 + p2, wc_bin, wc_len);
        p2 += wc_len;
    }

    /* locktime = 0 */
    write_le32(buf2 + p2, 0);
    p2 += 4;

    bin2hex(buf2, p2, coinb2);
    return 1;
}

/* Compute the sha256d hash of the full coinbase tx (internal byte order).
 * Returns the hash that goes into the merkle tree. */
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

    /* This is the INTERNAL byte order hash — do NOT reverse.
     * This goes directly into the merkle tree. */

    free(full_hex);
    free(bin);
}

/* ─── Block template fetch ───────────────────────────────────────────────────
 * DGB GBT accepts algo as second parameter (rpc/mining.cpp):
 *   getblocktemplate([{rules, capabilities}, "sha256d"])
 * Returns template with version containing BLOCK_VERSION_SHA256D (0x200).
 */
static int fetch_template(void) {
    char *resp = rpc_call("getblocktemplate",
        "[{\"rules\":[\"segwit\"],\"capabilities\":[\"coinbasetxn\",\"workid\"]}, \"sha256d\"]");
    if (!resp) {
        LOGE("getblocktemplate RPC failed");
        return 0;
    }

    /* Find result object */
    const char *result = json_find_result(resp);
    if (!result || *result == 'n') {
        LOGE("GBT returned null or missing result");
        free(resp);
        return 0;
    }

    /* Parse key fields */
    char prev[65] = "";
    json_get_string(result, "previousblockhash", prev, sizeof(prev));
    if (!prev[0]) {
        LOGE("No previousblockhash in GBT");
        free(resp);
        return 0;
    }

    pthread_mutex_lock(&g_job_lock);

    /* Check if this is a new block or a same-block template refresh.
     * New block (prevhash changed): always accept, clean=true.
     * Same prevhash: accept every TMPL_REFRESH_S seconds, clean=false.
     *   Picks up mempool changes (new/higher-fee transactions). */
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

    /* Parse fields */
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

    /* Allocate new job */
    job_t *j = calloc(1, sizeof(job_t));

    /* Monotonic job ID counter to avoid collisions on same-second refreshes */
    static u32 job_counter = 0;
    snprintf(j->job_id, sizeof(j->job_id), "%08x", ++job_counter);
    j->height = height;
    j->coinbasevalue = cbval;

    /* New block: miners must discard old work (clean=true).
     * Same-prevhash refresh: miners may keep scanning old job (clean=false). */
    j->clean = new_block;

    /*
     * Version: GBT returns decimal integer of nVersion.
     * DGB source (versionbits.cpp ComputeBlockVersion):
     *   nVersion = VERSIONBITS_TOP_BITS | BLOCK_VERSION_DEFAULT
     *   then OR in active/locked-in deployment bits
     *   then OR in GetVersionForAlgo(algo)
     * For SHA256D (no deployments): 0x20000000 | 0x2 | 0x200 = 0x20000202
     *
     * Stratum sends version as "%08x" hex string.
     * Miner writes it as 4-byte LE field in the header.
     */
    j->version_le = version;
    snprintf(j->version_hex, sizeof(j->version_hex), "%08x", version);

    /* nBits: GBT gives as 8-char hex string, big-endian representation.
     * Stratum sends it as-is. Miner writes it to header as LE bytes. */
    strncpy(j->nbits_hex, bits_s, sizeof(j->nbits_hex) - 1);
    j->nbits_le = (u32)strtoul(bits_s, NULL, 16);
    g_net_nbits = j->nbits_le;

    /* nTime: like version */
    j->ntime_le = curtime;
    snprintf(j->ntime_hex, sizeof(j->ntime_hex), "%08x", curtime);

    /* Minimum ntime from GBT (MTP + 1) for share ntime validation.
     * Ref: rpc/mining.cpp sets "mintime" = pindexPrev->GetMedianTimePast() + 1 */
    j->mintime = mintime_s[0] ? (u32)strtoul(mintime_s, NULL, 10) : curtime;

    /* Prevhash: GBT gives in RPC display order (full byte reversal of internal).
     * Stratum sends in standard format: 8-char group order reversed from GBT.
     * Miners byte-swap each 4-byte word to recover correct header bytes. */
    gbt_to_stratum_prevhash(prev, j->stratum_prevhash);

    /* Compute header prevhash bytes (full byte reversal of GBT prevhash) */
    prevhash_to_header_bytes(prev, j->header_prevhash);

    /* Build coinbase */
    /* Read witness commitment from GBT (required for blocks with segwit txns).
     * DGB source (rpc/mining.cpp): if vchCoinbaseCommitment is non-empty,
     * returns "default_witness_commitment" = hex of the full scriptPubKey
     * (OP_RETURN 0x24 0xaa 0x21 0xa9 0xed + 32-byte commitment hash). */
    char wc_hex[80] = "";
    json_get_string(result, "default_witness_commitment", wc_hex, sizeof(wc_hex));

    if (!build_coinbase(height, cbval, g_wallet, wc_hex, j->coinb1, j->coinb2)) {
        LOGE("Failed to build coinbase");
        free(j);
        pthread_mutex_unlock(&g_job_lock);
        free(resp);
        return 0;
    }

    /* Store witness commitment for block assembly */
    j->has_witness_commitment = (wc_hex[0] != '\0');
    if (j->has_witness_commitment) {
        strncpy(j->witness_commitment, wc_hex, sizeof(j->witness_commitment) - 1);
        j->witness_commitment[sizeof(j->witness_commitment) - 1] = '\0';
    }

    /* Parse transactions */
    const char *txarr = json_get_array(result, "transactions");
    int txcount = 0;

    /* Count transactions first */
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

            /* Get transaction data (raw hex) */
            char txdata[MAX_TX_HEX] = "";
            json_get_string(obj, "data", txdata, sizeof(txdata));
            strncpy(j->tx_data[i], txdata, MAX_TX_HEX - 1);

            /* Get txid - GBT "txid" field is in RPC display order (reversed).
             * We need internal order for the merkle tree.
             * NOTE: GBT has both "hash" (wtxid) and "txid". For the merkle
             * tree in the block header, we use "txid" (non-witness). */
            char txid_rpc[65] = "";
            if (!json_get_string(obj, "txid", txid_rpc, sizeof(txid_rpc))) {
                /* Fallback to "hash" */
                json_get_string(obj, "hash", txid_rpc, sizeof(txid_rpc));
            }

            /* Convert RPC display order -> internal byte order */
            u8 txid_bin[32];
            hex2bin(txid_rpc, txid_bin, 32);
            reverse_bytes(txid_bin, 32);
            memcpy(j->tx_hash[i], txid_bin, 32);
        }
    }

    /* Build merkle branch.
     * We need: [coinbase_hash, tx1_hash, tx2_hash, ...]
     * But since the coinbase changes per-miner (extranonce), we build the
     * branch from a placeholder coinbase and store just the branch.
     * The branch is the same regardless of what the coinbase hash is. */
    {
        int total = txcount + 1;
        u8 (*all_hashes)[32] = malloc(total * 32);

        /* Placeholder coinbase hash (we use all zeros — doesn't matter for branch) */
        memset(all_hashes[0], 0, 32);

        /* Copy tx hashes (already in internal order) */
        for (int i = 0; i < txcount; i++)
            memcpy(all_hashes[i + 1], j->tx_hash[i], 32);

        u8 branch_bin[64][32];
        build_merkle_branch(all_hashes, total, branch_bin, &j->merkle_count);

        /* Convert branch to hex for stratum notify */
        for (int i = 0; i < j->merkle_count; i++)
            bin2hex(branch_bin[i], 32, j->merkle_branch[i]);

        free(all_hashes);
    }

    LOG_TMPL("Template ready: height=%u txns=%d merkle_depth=%d witness_commit=%s",
         height, txcount, j->merkle_count, j->has_witness_commitment ? "yes" : "no");

    /* Replace old job — store in ring buffer instead of freeing immediately */
    g_job = j;

    /* Free the oldest entry in the ring buffer, then store current job */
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

/* ─── Stratum send helpers ───────────────────────────────────────────────────── */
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

    /* Build merkle branch JSON array */
    char mb[8192];
    int mpos = 0;
    mb[mpos++] = '[';
    for (int i = 0; i < j->merkle_count; i++) {
        if (i) mb[mpos++] = ',';
        mpos += snprintf(mb + mpos, sizeof(mb) - mpos, "\"%s\"", j->merkle_branch[i]);
    }
    mb[mpos++] = ']';
    mb[mpos] = '\0';

    /*
     * mining.notify params:
     *   [job_id, prevhash, coinb1, coinb2, merkle_branch[], version, nbits, ntime, clean]
     *
     * prevhash: standard stratum format (GBT 8-char groups reversed; miner
     *           byte-swaps each 4-byte word to get correct header bytes)
     * version, nbits, ntime: 8-char hex of the 32-bit value (big-endian print)
     * coinb1, coinb2: hex of legacy coinbase split at extranonce insertion point
     * merkle_branch: array of 64-char hex strings (internal byte order)
     */

    char msg[16384];
    snprintf(msg, sizeof(msg),
             "{\"id\":null,\"method\":\"mining.notify\","
             "\"params\":[\"%s\",\"%s\",\"%s\",\"%s\",%s,\"%s\",\"%s\",\"%s\",%s]}\n",
             j->job_id,
             j->stratum_prevhash,
             j->coinb1,
             j->coinb2,
             mb,
             j->version_hex,
             j->nbits_hex,
             j->ntime_hex,
             j->clean ? "true" : "false");

    pthread_mutex_unlock(&g_job_lock);

    send_all(c->fd, msg);
}

static void send_difficulty(client_t *c, double diff) {
    char msg[128];
    snprintf(msg, sizeof(msg),
             "{\"id\":null,\"method\":\"mining.set_difficulty\",\"params\":[%.4f]}\n",
             diff);
    send_all(c->fd, msg);
    c->diff = diff;
    /* Reset vardiff counters so old-diff shares don't pollute the new average */
    c->share_count = 0;
    c->share_time_sum = 0;
}

/* ─── Vardiff ────────────────────────────────────────────────────────────────── */
static void vardiff_update(client_t *c) {
    if (c->share_count < 8) return;
    double avg = c->share_time_sum / c->share_count;
    double ratio = avg / VARDIFF_TARGET_S;
    if (ratio > 1.5 || ratio < 0.67) {
        /* Clamp ratio to prevent wild jumps (max 4x change per adjustment) */
        if (ratio < 0.25) ratio = 0.25;
        if (ratio > 4.0) ratio = 4.0;
        double new_diff = c->diff / ratio;
        if (new_diff < VARDIFF_MIN) new_diff = VARDIFF_MIN;
        if (new_diff > VARDIFF_MAX) new_diff = VARDIFF_MAX;
        /* Round to power of 2 */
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

/* ─── PoW check ──────────────────────────────────────────────────────────────
 *
 * SHA256D PoW per DGB source (block.cpp, pow.cpp):
 *   hash = GetPoWAlgoHash(block) = GetHash() = SHA256d(header_80)
 *   CheckProofOfWork: SetCompact(nBits) -> target; reject if hash > target
 *
 * Returns 1 if hash <= target (valid block).
 */
static int check_pow(const u8 *header80, u32 nbits, double *out_diff) {
    u8 hash[32];
    sha256d(header80, 80, hash);

    /* sha256d output is in internal byte order (least significant byte first).
     * Reverse to big-endian for numeric comparison against target. */
    u8 hash_be[32];
    for (int i = 0; i < 32; i++)
        hash_be[i] = hash[31 - i];

    /* Compute share difficulty from hash.
     * diff = diff1_target / hash_as_bignum
     * diff1 = 0x00000000FFFF << 208 (Bitcoin pdiff convention)
     *
     * Scan past leading zero bytes so high-diff shares (where the
     * first 8 bytes are all zero) still get an accurate reading. */
    int zoff = 0;
    while (zoff < 24 && hash_be[zoff] == 0) zoff++;

    u64 h64 = 0;
    for (int i = zoff; i < zoff + 8 && i < 32; i++)
        h64 = (h64 << 8) | hash_be[i];

    if (h64 == 0) {
        *out_diff = 1e18;
    } else {
        /* diff1's significant bytes (0xFFFF...) start at byte 4.
         * Hash significant bytes start at byte zoff.
         * Each extra byte of offset = hash 256x smaller = diff 256x higher. */
        *out_diff = (double)0xFFFF000000000000ULL / (double)h64 *
                    pow(256.0, (double)(zoff - 4));
    }

    /* Decode nbits to 256-bit target (matches arith_uint256::SetCompact exactly).
     *
     * SetCompact reference (arith_uint256.cpp):
     *   nSize <= 3: nWord >>= 8*(3-nSize); value = nWord
     *   nSize >  3: value = nWord << 8*(nSize-3)
     *   negative if bit 23 set and nWord != 0
     *   overflow if nWord != 0 && (nSize>34 || (nWord>0xff && nSize>33)
     *                              || (nWord>0xffff && nSize>32))
     */
    int exp = (nbits >> 24) & 0xff;
    u32 mant = nbits & 0x7fffff;
    if ((nbits & 0x00800000) && mant != 0)
        mant = 0; /* negative, treat as 0 */

    u8 target[32];
    memset(target, 0, 32);

    if (mant != 0) {
        if (exp <= 3) {
            /* Right-shift mantissa: only top exp bytes survive */
            u32 val = mant >> (8 * (3 - exp));
            /* val fits in the lowest bytes of target (big-endian) */
            target[31] =  val        & 0xff;
            target[30] = (val >> 8)  & 0xff;
            target[29] = (val >> 16) & 0xff;
        } else if (exp <= 32) {
            /* Normal case: place 3 mantissa bytes at position 32-exp */
            int start = 32 - exp;
            target[start]     = (mant >> 16) & 0xff;
            target[start + 1] = (mant >> 8)  & 0xff;
            target[start + 2] = (mant)       & 0xff;
        } else {
            /* exp > 32: mantissa extends beyond 256 bits.
             * Check overflow per SetCompact: nSize>34, or nWord>0xff && nSize>33,
             * or nWord>0xffff && nSize>32.  If not overflow, place surviving bytes. */
            int overflow = (exp > 34) ||
                           (mant > 0xff && exp > 33) ||
                           (mant > 0xffff && exp > 32);
            if (!overflow) {
                int pos = 32 - exp; /* negative: some mantissa bytes overflow */
                if (pos + 0 >= 0) target[pos]     = (mant >> 16) & 0xff;
                if (pos + 1 >= 0) target[pos + 1] = (mant >> 8)  & 0xff;
                if (pos + 2 >= 0) target[pos + 2] = (mant)       & 0xff;
            }
            /* overflow: target stays zero — block is invalid */
        }
    }

    /* Compare hash_be <= target (big-endian) */
    for (int i = 0; i < 32; i++) {
        if (hash_be[i] < target[i]) return 1;
        if (hash_be[i] > target[i]) return 0;
    }
    return 1; /* equal */
}

/* FNV-1a hash of share parameters for duplicate detection.
 * Key = (job_id, en2, ntime, nonce, vbits) — en1 is implicit (per-client). */
static u64 share_fingerprint(const char *job_id, const char *en2,
                              const char *ntime, const char *nonce,
                              const char *vbits) {
    u64 h = 14695981039346656037ULL; /* FNV offset basis */
    const char *parts[] = { job_id, en2, ntime, nonce, vbits ? vbits : "" };
    for (int p = 0; p < 5; p++) {
        for (const char *s = parts[p]; *s; s++) {
            h ^= (u8)*s;
            h *= 1099511628211ULL; /* FNV prime */
        }
        h ^= 0xff; /* separator */
        h *= 1099511628211ULL;
    }
    return h;
}

/* ─── Submit block ───────────────────────────────────────────────────────────── */
static int process_share(client_t *c,
                          const char *job_id,
                          const char *en2_hex,
                          const char *ntime_hex,
                          const char *nonce_hex,
                          const char *vbits_hex) {
    /* Pre-parse share parameters (used for validation and header construction) */
    u32 ntime = (u32)strtoul(ntime_hex, NULL, 16);
    u32 nonce = (u32)strtoul(nonce_hex, NULL, 16);
    u64 fp = share_fingerprint(job_id, en2_hex, ntime_hex, nonce_hex, vbits_hex);

    pthread_mutex_lock(&g_job_lock);
    if (!g_job) {
        pthread_mutex_unlock(&g_job_lock);
        LOG_REJECT("Share rejected: no active job");
        return -3;
    }

    /* Look up job by ID from ring buffer */
    job_t *j = NULL;
    if (g_job && strcmp(g_job->job_id, job_id) == 0) {
        j = g_job;  /* fast path: current job */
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

    /* Validate ntime range per DGB Core consensus:
     *   ntime >= mintime       (MTP + 1, from GBT "mintime")
     *   ntime <= now + 7200    (MAX_FUTURE_BLOCK_TIME)
     * Ref: src/validation.cpp ContextualCheckBlockHeader() */
    if (ntime < j->mintime || ntime > (u32)time(NULL) + NTIME_MAX_FUTURE) {
        pthread_mutex_unlock(&g_job_lock);
        LOG_REJECT("Share rejected: ntime %08x out of range [%u, %u]",
                   ntime, j->mintime, (u32)time(NULL) + NTIME_MAX_FUTURE);
        __sync_fetch_and_add(&g_shares_rejected, 1);
        c->rejected++;
        return -1;
    }

    /* Duplicate share detection (per-client FNV-1a fingerprint ring) */
    for (int i = 0; i < DUP_RING_SIZE; i++) {
        if (c->dup_ring[i] == fp) {
            pthread_mutex_unlock(&g_job_lock);
            LOG_REJECT("Share rejected: duplicate from %s", c->worker);
            __sync_fetch_and_add(&g_shares_duplicate, 1);
            c->rejected++;
            return -2;
        }
    }

    /* Compute coinbase hash with this client's extranonce */
    u8 cb_hash[32];
    compute_coinbase_hash(j->coinb1, c->extranonce1, en2_hex, j->coinb2, cb_hash);

    /* Compute merkle root from coinbase hash + branch */
    u8 merkle_root[32];
    if (j->merkle_count > 0) {
        /* Convert hex branch back to binary */
        u8 branch_bin[64][32];
        for (int i = 0; i < j->merkle_count; i++)
            hex2bin(j->merkle_branch[i], branch_bin[i], 32);
        merkle_root_from_branch(cb_hash, branch_bin, j->merkle_count, merkle_root);
    } else {
        memcpy(merkle_root, cb_hash, 32);
    }

    /* Build 80-byte block header (block.h SERIALIZE_METHODS:
     *   nVersion(4 LE) + hashPrevBlock(32 raw) + hashMerkleRoot(32 raw) +
     *   nTime(4 LE) + nBits(4 LE) + nNonce(4 LE)) */
    u8 header[80];

    /* nVersion (4 bytes LE) — apply BIP310 version rolling if present.
     * Mask protects algo bits 8-11 (block.h BLOCK_VERSION_ALGO). */
    u32 actual_version = j->version_le;
    if (vbits_hex && vbits_hex[0]) {
        u32 version_bits = (u32)strtoul(vbits_hex, NULL, 16);
        u32 mask = DGB_VERSION_ROLLING_MASK;
        actual_version = (j->version_le & ~mask) | (version_bits & mask);
    }
    write_le32(header, actual_version);

    /* prevhash (32 bytes, internal m_data — precomputed from full byte reversal of GBT hex) */
    memcpy(header + 4, j->header_prevhash, 32);

    /* merkle root (32 bytes, internal byte order) */
    memcpy(header + 36, merkle_root, 32);

    /* ntime (4 bytes LE) — pre-parsed and validated above */
    write_le32(header + 68, ntime);

    /* nbits (4 bytes LE) */
    write_le32(header + 72, j->nbits_le);

    /* nonce (4 bytes LE) — pre-parsed above */
    write_le32(header + 76, nonce);

    /* Snapshot tx data before releasing lock */
    int txcount = j->txcount;
    char (*tx_data_snap)[MAX_TX_HEX] = NULL;
    if (txcount > 0) {
        tx_data_snap = malloc(txcount * MAX_TX_HEX);
        memcpy(tx_data_snap, j->tx_data, txcount * MAX_TX_HEX);
    }
    char coinb1[2048], coinb2[512];
    strncpy(coinb1, j->coinb1, sizeof(coinb1) - 1);
    coinb1[sizeof(coinb1) - 1] = '\0';
    strncpy(coinb2, j->coinb2, sizeof(coinb2) - 1);
    coinb2[sizeof(coinb2) - 1] = '\0';
    u32 nbits_snap = j->nbits_le;
    u32 height_snap = j->height;
    int has_wc = j->has_witness_commitment;

    pthread_mutex_unlock(&g_job_lock);

    /* Check PoW */
    double share_diff;
    int valid_block = check_pow(header, nbits_snap, &share_diff);

    /* Log share info */
    {
        u8 hash[32], hash_be[32];
        sha256d(header, 80, hash);
        for (int i = 0; i < 32; i++) hash_be[i] = hash[31 - i];
        char hash_hex[65];
        bin2hex(hash_be, 32, hash_hex);

        if (share_diff < c->diff * 0.99) {
            /* Below pool target — reject so Bitaxe tracks it properly */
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

            /* Track timing only for above-target shares (vardiff) */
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
        return 1; /* share accepted but not a block */
    }

    /* ═══ BLOCK FOUND! ═══ */
    {
        u8 hash[32], hash_be[32];
        sha256d(header, 80, hash);
        for (int i = 0; i < 32; i++) hash_be[i] = hash[31 - i];
        char hash_hex[65];
        bin2hex(hash_be, 32, hash_hex);
        LOG_BLOCK("╔════════════════════════════════════════════════════════════╗");
        LOG_BLOCK("║  *** BLOCK FOUND by %s ***", c->worker);
        LOG_BLOCK("║  Height: %u", height_snap);
        LOG_BLOCK("║  Hash: %s", hash_hex);
        {
            char d[64];
            if (share_diff >= 1e12)       snprintf(d, sizeof(d), "%.2fT", share_diff / 1e12);
            else if (share_diff >= 1e9)   snprintf(d, sizeof(d), "%.2fG", share_diff / 1e9);
            else if (share_diff >= 1e6)   snprintf(d, sizeof(d), "%.2fM", share_diff / 1e6);
            else if (share_diff >= 1e3)   snprintf(d, sizeof(d), "%.2fK", share_diff / 1e3);
            else                          snprintf(d, sizeof(d), "%.2f",   share_diff);
            LOG_BLOCK("║  Diff: %s", d);
        }
        LOG_BLOCK("╚════════════════════════════════════════════════════════════╝");
        {
            u64 idx = __sync_fetch_and_add(&g_blocks_found, 1);
            g_found_heights[idx % BLOCK_LOG_SIZE] = height_snap;
        }
    }

    /* Assemble full block hex */
    size_t block_alloc = 1024 * 1024 * 4;  /* 4MB should be enough */
    char *block = malloc(block_alloc);
    int bpos = 0;

    /* Header hex */
    char header_hex[161];
    bin2hex(header, 80, header_hex);
    bpos += snprintf(block + bpos, block_alloc - bpos, "%s", header_hex);

    /* Transaction count varint */
    u8 vi_buf[9];
    int vi_len = write_varint(vi_buf, (u64)(txcount + 1));
    char vi_hex[20];
    bin2hex(vi_buf, vi_len, vi_hex);
    bpos += snprintf(block + bpos, block_alloc - bpos, "%s", vi_hex);

    /* Coinbase tx — if witness commitment present, serialize as segwit tx.
     *
     * BIP141 segwit serialization:
     *   [version(4)] [marker(0x00)] [flag(0x01)] [vin...] [vout...] [witness...] [locktime(4)]
     *
     * The txid (used in merkle tree) is hash of legacy serialization (no marker/flag/witness).
     * The wtxid includes everything. For the coinbase, wtxid is defined as 0x00...00.
     *
     * coinb1+en1+en2+coinb2 contains the LEGACY serialization (version+vin+vout+locktime).
     * For submitblock, we need to inject marker+flag after version, and append witness.
     *
     * Legacy layout of coinb1+en1+en2+coinb2:
     *   [version(4)] [vin_count(1)] [prevout(36)] [scriptSig_len(varint)] [scriptSig...] [sequence(4)] [vout...] [locktime(4)]
     *
     * Segwit layout for submitblock:
     *   [version(4)] [0x00] [0x01] [vin_count(1)] ... [sequence(4)] [vout...] [witness_count(1)=0x01] [witness_item_len(1)=0x20] [32 zero bytes] [locktime(4)]
     */
    if (has_wc) {
        /* Build legacy coinbase binary first */
        char *legacy_hex = malloc(strlen(coinb1) + strlen(c->extranonce1) + strlen(en2_hex) + strlen(coinb2) + 1);
        strcpy(legacy_hex, coinb1);
        strcat(legacy_hex, c->extranonce1);
        strcat(legacy_hex, en2_hex);
        strcat(legacy_hex, coinb2);

        size_t legacy_hex_len = strlen(legacy_hex);
        size_t legacy_bin_len = legacy_hex_len / 2;
        u8 *legacy_bin = malloc(legacy_bin_len);
        hex2bin(legacy_hex, legacy_bin, legacy_bin_len);

        /* Segwit coinbase = version + marker+flag + vin...vout + witness + locktime
         * Split: version is first 4 bytes, locktime is last 4 bytes,
         *        middle is vin_count through last vout byte */
        size_t mid_len = legacy_bin_len - 4 - 4; /* everything between version and locktime */

        /* Allocate segwit coinbase: legacy + 2 (marker+flag) + 1+1+32 (witness) */
        size_t sw_len = 4 + 2 + mid_len + 1 + 1 + 32 + 4;
        u8 *sw_bin = malloc(sw_len);
        int sp = 0;

        /* version */
        memcpy(sw_bin + sp, legacy_bin, 4); sp += 4;
        /* marker + flag */
        sw_bin[sp++] = 0x00;
        sw_bin[sp++] = 0x01;
        /* vin...vout (middle section) */
        memcpy(sw_bin + sp, legacy_bin + 4, mid_len); sp += mid_len;
        /* witness: 1 item for the single input */
        sw_bin[sp++] = 0x01;        /* number of witness items for vin[0] */
        sw_bin[sp++] = 0x20;        /* length of witness item: 32 bytes */
        memset(sw_bin + sp, 0, 32); /* witness reserved value: 32 zero bytes */
        sp += 32;
        /* locktime */
        memcpy(sw_bin + sp, legacy_bin + legacy_bin_len - 4, 4); sp += 4;

        /* Convert to hex and append */
        char *sw_hex = malloc(sp * 2 + 1);
        bin2hex(sw_bin, sp, sw_hex);
        bpos += snprintf(block + bpos, block_alloc - bpos, "%s", sw_hex);

        free(legacy_hex);
        free(legacy_bin);
        free(sw_bin);
        free(sw_hex);
    } else {
        /* No witness commitment — legacy coinbase */
        bpos += snprintf(block + bpos, block_alloc - bpos, "%s%s%s%s",
                         coinb1, c->extranonce1, en2_hex, coinb2);
    }

    /* Other transactions */
    for (int i = 0; i < txcount; i++)
        bpos += snprintf(block + bpos, block_alloc - bpos, "%s", tx_data_snap[i]);

    free(tx_data_snap);

    /* Submit to node */
    size_t params_sz = bpos + 32;
    char *params = malloc(params_sz);
    snprintf(params, params_sz, "[\"%s\"]", block);

    LOG_BLOCK("Submitting block (%d bytes hex, %d txns)...", bpos, txcount + 1);
    char *resp = rpc_call("submitblock", params);
    if (resp) {
        /* A successful submitblock returns null result */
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
    return 2; /* block found */
}

/* ─── Stratum message handler ────────────────────────────────────────────────── */
static void handle_message(client_t *c, const char *line) {
    /* Parse id */
    char id_s[32] = "";
    /* Find "id" in the message — it can be a number or string */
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

    /* ── mining.subscribe ── */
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

    /* ── mining.authorize ── */
    if (strcmp(method, "mining.authorize") == 0) {
        /* Extract worker name from params array */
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

        c->authorized = 1;
        LOGI("Worker authorized: %s", c->worker);
        send_result(c->fd, id, "true", NULL);

        /* Send initial difficulty and job */
        send_difficulty(c, c->diff);
        send_notify(c);
        return;
    }

    /* ── mining.submit ── */
    if (strcmp(method, "mining.submit") == 0) {
        if (!c->authorized) {
            send_result(c->fd, id, NULL, "[24,\"Unauthorized\",null]");
            return;
        }

        /* params: [worker, job_id, extranonce2, ntime, nonce, version_bits?] */
        char job_id[32] = "", en2[32] = "", ntime[16] = "", nonce[16] = "", vbits[16] = "";
        {
            const char *pp = strstr(line, "\"params\"");
            if (pp) {
                const char *pb = strchr(pp, '[');
                if (pb) {
                    /* Extract up to 6 quoted strings */
                    const char *p = pb + 1;
                    char *parts[6] = { NULL };
                    static __thread char part_bufs[6][256];
                    int nparts = 0;

                    while (*p && nparts < 6) {
                        while (*p && *p != '"') p++;
                        if (!*p) break;
                        p++; /* skip opening quote */
                        int i = 0;
                        while (*p && *p != '"' && i < 255) {
                            if (*p == '\\') { p++; if (!*p) break; }
                            part_bufs[nparts][i++] = *p++;
                        }
                        part_bufs[nparts][i] = '\0';
                        parts[nparts] = part_bufs[nparts];
                        nparts++;
                        if (*p == '"') p++;
                    }

                    if (nparts >= 5) {
                        strncpy(job_id, parts[1], sizeof(job_id) - 1);
                        strncpy(en2,   parts[2], sizeof(en2) - 1);
                        strncpy(ntime, parts[3], sizeof(ntime) - 1);
                        strncpy(nonce, parts[4], sizeof(nonce) - 1);
                        if (nparts >= 6)
                            strncpy(vbits, parts[5], sizeof(vbits) - 1);
                    } else {
                        LOGW("Malformed mining.submit from %s (got %d params)",
                             c->worker, nparts);
                        send_result(c->fd, id, NULL,
                                    "[20,\"Malformed submit\",null]");
                        return;
                    }
                }
            }
        }

        /* Note: vardiff tracking is done inside process_share(), 
         * only counting shares that meet the target difficulty. */

        int rc = process_share(c, job_id, en2, ntime, nonce, vbits);
        if (rc >= 1) {
            /* Share meets target (1=accepted, 2=block found) */
            send_result(c->fd, id, "true", NULL);
        } else if (rc == -3) {
            send_result(c->fd, id, NULL, "[21,\"Job not found\",null]");
        } else if (rc == -2) {
            send_result(c->fd, id, NULL, "[22,\"Duplicate share\",null]");
        } else if (rc == -1) {
            send_result(c->fd, id, NULL, "[20,\"Invalid ntime\",null]");
        } else {
            send_result(c->fd, id, NULL, "[23,\"Low difficulty share\",null]");
        }
        return;
    }

    /* ── mining.configure (BIP310 version rolling) ── */
    if (strcmp(method, "mining.configure") == 0) {
        char cfg_resp[256];
        snprintf(cfg_resp, sizeof(cfg_resp),
                 "{\"version-rolling\":true,\"version-rolling.mask\":\"%08x\"}",
                 (u32)DGB_VERSION_ROLLING_MASK);
        send_result(c->fd, id, cfg_resp, NULL);
        return;
    }

    /* ── mining.extranonce.subscribe ── */
    if (strcmp(method, "mining.extranonce.subscribe") == 0) {
        send_result(c->fd, id, "true", NULL);
        return;
    }

    /* ── mining.suggest_difficulty ── */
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

    /* unknown method */
    if (method[0]) {
        LOGW("Unknown method: %s", method);
    }
}

/* ─── Client thread ──────────────────────────────────────────────────────────── */
static void *client_thread(void *arg) {
    client_t *c = (client_t *)arg;
    LOGI("Client connected fd=%d", c->fd);

    /* Low latency + keepalive */
    int one = 1;
    setsockopt(c->fd, IPPROTO_TCP, TCP_NODELAY, &one, sizeof(one));
    setsockopt(c->fd, SOL_SOCKET, SO_KEEPALIVE, &one, sizeof(one));

    /* Set socket timeouts so recv/send don't block forever */
    struct timeval tv = { .tv_sec = 300, .tv_usec = 0 };
    setsockopt(c->fd, SOL_SOCKET, SO_RCVTIMEO, &tv, sizeof(tv));
    struct timeval stv = { .tv_sec = 30, .tv_usec = 0 };
    setsockopt(c->fd, SOL_SOCKET, SO_SNDTIMEO, &stv, sizeof(stv));

    u8 rbuf[4096];
    while (c->active) {
        ssize_t n = recv(c->fd, rbuf, sizeof(rbuf) - 1, 0);
        if (n <= 0) {
            if (n < 0 && (errno == EAGAIN || errno == EWOULDBLOCK)) {
                /* Timeout — check if still active */
                continue;
            }
            break;
        }
        rbuf[n] = '\0';

        /* Append to line buffer */
        if (c->recv_len + (int)n >= RECV_BUF_SIZE - 1) {
            LOGW("Client %s recv buffer overflow, disconnecting", c->worker);
            break;
        }
        memcpy(c->recv_buf + c->recv_len, rbuf, n);
        c->recv_len += (int)n;
        c->recv_buf[c->recv_len] = '\0';

        /* Process complete lines */
        char *line = c->recv_buf, *nl;
        while ((nl = strchr(line, '\n')) != NULL) {
            *nl = '\0';
            /* Strip trailing CR */
            if (nl > line && *(nl - 1) == '\r')
                *(nl - 1) = '\0';
            if (strlen(line) > 2)
                handle_message(c, line);
            line = nl + 1;
        }

        /* Move remainder to front of buffer */
        int rem = (int)(c->recv_buf + c->recv_len - line);
        if (rem > 0)
            memmove(c->recv_buf, line, rem);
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

/* ─── Notify all clients ─────────────────────────────────────────────────────── */
static void notify_all(void) {
    pthread_mutex_lock(&g_cli_lock);
    for (int i = 0; i < MAX_CLIENTS; i++) {
        if (g_clients[i].active && g_clients[i].authorized)
            send_notify(&g_clients[i]);
    }
    pthread_mutex_unlock(&g_cli_lock);
}

/* ─── Poll thread ────────────────────────────────────────────────────────────── */
static void *poll_thread(void *arg) {
    (void)arg;
    time_t last_stats = time(NULL);
    while (1) {
        if (fetch_template())
            notify_all();

        /* Print stats every 5 minutes */
        time_t now = time(NULL);
        if (now - last_stats >= 300) {
            print_stats();
            last_stats = now;
        }

        usleep(POLL_MS * 1000);
    }
    return NULL;
}

/* ─── Accept loop ────────────────────────────────────────────────────────────── */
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

        /* Generate unique extranonce1 using atomic counter */
        u32 en1_val = __sync_fetch_and_add(&g_extranonce_counter, 1);
        snprintf(c->extranonce1, sizeof(c->extranonce1), "%08x", en1_val);

        pthread_create(&c->tid, NULL, client_thread, c);
        pthread_detach(c->tid);
        pthread_mutex_unlock(&g_cli_lock);

        LOGI("Accepted connection from %s slot=%d en1=%s",
             inet_ntoa(sa.sin_addr), slot, c->extranonce1);
    }
}

/* ─── main ───────────────────────────────────────────────────────────────────── */
/* ─── Stats ──────────────────────────────────────────────────────────────────── */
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

    printf("\n");
    pool_log(C_CYAN, "STATS", "══════════════════════════════════════════════");
    pool_log(C_CYAN, "STATS", "  Uptime:   %dd %dh %dm %ds", days, hours, mins, secs);
    pool_log(C_CYAN, "STATS", "  Miners:   %d connected", miners);
    pool_log(C_GREEN,"STATS", "  Accepted: %llu shares", (unsigned long long)g_shares_accepted);
    pool_log(C_RED,  "STATS", "  Rejected: %llu shares (low diff)", (unsigned long long)g_shares_rejected);
    pool_log(C_YELLOW,"STATS","  Stale:    %llu shares", (unsigned long long)g_shares_stale);
    pool_log(C_YELLOW,"STATS","  Dupes:    %llu shares", (unsigned long long)g_shares_duplicate);
    /* Format best diff human-readable */
    char best_str[64];
    if (g_best_diff >= 1e12)       snprintf(best_str, sizeof(best_str), "%.2fT", g_best_diff / 1e12);
    else if (g_best_diff >= 1e9)   snprintf(best_str, sizeof(best_str), "%.2fG", g_best_diff / 1e9);
    else if (g_best_diff >= 1e6)   snprintf(best_str, sizeof(best_str), "%.2fM", g_best_diff / 1e6);
    else if (g_best_diff >= 1e3)   snprintf(best_str, sizeof(best_str), "%.2fK", g_best_diff / 1e3);
    else                           snprintf(best_str, sizeof(best_str), "%.2f",   g_best_diff);

    pool_log(C_WHITE,"STATS", "  Best:     %s", best_str);
    /* Compute network diff from nbits */
    {
        u32 nb = g_net_nbits;
        if (nb) {
            int exp = (nb >> 24) & 0xff;
            u32 mant = nb & 0x7fffff;
            /* diff = 0xffff * 2^(8*(0x1d-exp)) / mant */
            double net_diff = (double)0xffff * pow(2.0, 8.0 * (0x1d - exp)) / (double)mant;
            char nd[64];
            if (net_diff >= 1e12)       snprintf(nd, sizeof(nd), "%.2fT", net_diff / 1e12);
            else if (net_diff >= 1e9)   snprintf(nd, sizeof(nd), "%.2fG", net_diff / 1e9);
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
    pool_log(C_CYAN, "STATS", "══════════════════════════════════════════════");
    printf("\n");
}

static void dump_stats_and_exit(int sig) {
    (void)sig;
    print_stats();
    pool_log(C_YELLOW, "SHUT", "Caught signal %d, shutting down...", sig);
    exit(0);
}

int main(int argc, char **argv) {
    if (argc < 6) {
        fprintf(stderr,
                "Usage: %s <rpc_host> <rpc_port> <rpc_user> <rpc_pass> <wallet_addr> [stratum_port]\n"
                "Example:\n"
                "  %s 127.0.0.1 14022 dgbrpc mysecret DKgKE3VkvzQ9gAFUboanjPMVJinCNgQxgU 3333\n"
                "Tip: run inside 'screen -S stratum' to detach/reattach\n",
                argv[0], argv[0]);
        return 1;
    }

    strncpy(g_rpc_host, argv[1], sizeof(g_rpc_host) - 1);
    g_rpc_port = atoi(argv[2]);
    strncpy(g_rpc_user, argv[3], sizeof(g_rpc_user) - 1);
    strncpy(g_rpc_pass, argv[4], sizeof(g_rpc_pass) - 1);
    strncpy(g_wallet,   argv[5], sizeof(g_wallet) - 1);
    if (argc >= 7) g_stratum_port = atoi(argv[6]);

    signal(SIGPIPE, SIG_IGN);
    signal(SIGINT,  dump_stats_and_exit);
    signal(SIGTERM, dump_stats_and_exit);
    curl_global_init(CURL_GLOBAL_ALL);
    memset(g_clients, 0, sizeof(g_clients));

    g_start_time = time(NULL);
    LOGI("DigiByte SHA256d Stratum Server");
    LOGI("Block signature: %s", BLOCKSIG);

    /* Verify wallet address decodes */
    {
        char test_script[90];
        if (!addr_to_script(g_wallet, test_script)) {
            LOGE("Invalid wallet address: %s", g_wallet);
            LOGE("Address must be a valid DigiByte address (P2PKH, P2SH, or bech32)");
            return 1;
        }
        LOGI("Payout address: %s (verified)", g_wallet);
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

    /* Listen */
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

    LOGI("═══════════════════════════════════════════════════");
    LOGI("  Stratum server listening on port %d", g_stratum_port);
    LOGI("  Connect: stratum+tcp://YOUR_IP:%d", g_stratum_port);
    LOGI("  Worker:  %s.workername", g_wallet);
    LOGI("═══════════════════════════════════════════════════");

    accept_loop(srv);
    return 0;
}
