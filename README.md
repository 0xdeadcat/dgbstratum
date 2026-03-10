# dgbstratum

Single-file DigiByte SHA256d Stratum V1 servers written in C. No frameworks, no dependencies beyond standard system libraries. Two variants included:

- **dgbstratum.c** - Private solo mining stratum server. All block rewards go to a single wallet address. No web interface, no database. Designed for personal mining rigs or a small farm pointing at your own full node.

- **dgbpool.c** - Public solo mining pool with web dashboard. Each miner authenticates with their own DGB address and receives 99% of any block they find. Includes an HTTP dashboard, JSON API, SQLite worker/share/block tracking, and block confirmation monitoring.

Both are self-contained single `.c` files with no build system required.

## Features

### Common (both binaries)

- Full Stratum V1 protocol (subscribe, authorize, notify, submit, suggest_difficulty)
- BIP310 version rolling (`mining.configure`) with mask `0x1fffe000`
- DigiByte multi-algo awareness (SHA256D version bits preserved at bits 8-11)
- `getblocktemplate` polling with configurable interval (default 500ms)
- Correct BIP34 height encoding in coinbase scriptSig
- BIP141 segwit coinbase serialization (marker/flag/witness commitment)
- Full merkle tree construction from all block transactions
- Block header SHA256d PoW verification before `submitblock`
- Per-client vardiff (1024-16384 range, 30-second adjustment window)
- All DigiByte address types: P2PKH (`D...`), P2SH (`S...`), bech32 P2WPKH/P2WSH (`dgb1q...`), bech32m P2TR (`dgb1p...`)
- Coinbase block signature (`/mined by afflicted.sh/`)
- Duplicate share detection (per-job ring buffer)
- Thread-per-client architecture with socket timeouts (recv + send)
- Configurable via command-line arguments (no config files)

### dgbstratum (private solo)

- Zero external state - no database, no HTTP server
- Single payout address passed on command line
- Shared coinbase for all clients (same output address)
- Console stats printed every 5 minutes (uptime, shares, blocks found/accepted)
- Minimal attack surface - stratum port only
- Clean signal handling with stats dump on SIGINT/SIGTERM

### dgbpool (public pool)

- 99%/1% payout split (finder gets 99%, pool fee 1%)
- Per-miner coinbase outputs (each client gets their own coinbase paying their address)
- Worker authentication via `DGB_ADDRESS.workername` format
- SQLite database for persistent share/block/worker tracking
- HTTP web dashboard with real-time stats (10-second polling)
- JSON API endpoints:
  - `/api/stats` - pool stats (hashrate, miners, blocks, uptime, block height)
  - `/api/blocks` - recent blocks with confirmation status
  - `/api/miners` - active miners with hashrates and best shares
- Block confirmation tracking (polls `getblock` for confirmations)
- Multi-threaded HTTP server (thread-per-request)
- CORS headers for API consumers
- Compatible with [miningpoolstats.stream](https://miningpoolstats.stream) format

## Requirements

- **DigiByte Core** v8.22+ (v8.26.x recommended) running with RPC enabled
- **Linux** (tested on Ubuntu 24.04, should work on any modern Linux)
- **GCC** with C99 support
- A DigiByte wallet address for receiving block rewards

### DigiByte Core Configuration

Your `digibyte.conf` needs RPC enabled:

```
server=1
rpcuser=dgbrpc
rpcpassword=dgbrpcpass
rpcport=14022
rpcallowip=127.0.0.1
```

The node must be fully synced before the stratum server can fetch block templates.

## Dependencies

### dgbstratum

| Library | Package (Debian/Ubuntu) | Purpose |
|---------|------------------------|---------|
| libcurl | `libcurl4-openssl-dev` | RPC communication with DigiByte Core |
| pthreads | `libc6-dev` (included) | Thread-per-client architecture |
| OpenSSL | `libssl-dev` | SHA256, RIPEMD160 for address decoding and block hashing |
| libm | `libc6-dev` (included) | Math functions (pow, difficulty calculations) |

### dgbpool (additional)

| Library | Package (Debian/Ubuntu) | Purpose |
|---------|------------------------|---------|
| SQLite3 | `libsqlite3-dev` | Share, block, and worker tracking |

### Install all dependencies (Debian/Ubuntu)

```bash
sudo apt update
sudo apt install build-essential libcurl4-openssl-dev libssl-dev libsqlite3-dev
```

## Building

```bash
# Private solo stratum server
gcc -O2 -o dgbstratum dgbstratum.c -lcurl -lpthread -lssl -lcrypto -lm

# Public pool with dashboard
gcc -O2 -o dgbpool dgbpool.c -lcurl -lpthread -lssl -lcrypto -lm -lsqlite3
```

## Usage

### dgbstratum

```
./dgbstratum <rpc_host> <rpc_port> <rpc_user> <rpc_pass> <wallet_addr> [stratum_port]
```

```bash
# Basic usage (default stratum port 3333)
./dgbstratum 127.0.0.1 14022 dgbrpc dgbrpcpass DKgKE3VkvzQ9gAFUboanjPMVJinCNgQxgU

# Custom port
./dgbstratum 127.0.0.1 14022 dgbrpc dgbrpcpass DKgKE3VkvzQ9gAFUboanjPMVJinCNgQxgU 4444

# Run in screen for persistence
screen -dmS dgbstratum ./dgbstratum 127.0.0.1 14022 dgbrpc dgbrpcpass DKgKE3VkvzQ9gAFUboanjPMVJinCNgQxgU 3333
```

### dgbpool

```
./dgbpool <rpc_host> <rpc_port> <rpc_user> <rpc_pass> [stratum_port] [http_port] [db_path]
```

```bash
# Basic usage (stratum 3333, HTTP 8080, pool.db)
./dgbpool 127.0.0.1 14022 dgbrpc dgbrpcpass

# Custom ports and database path
./dgbpool 127.0.0.1 14022 dgbrpc dgbrpcpass 4444 8080 /var/lib/dgbpool/pool.db

# Run in screen
screen -dmS dgbpool ./dgbpool 127.0.0.1 14022 dgbrpc dgbrpcpass 4444 8080 pool.db
```

The pool fee address is compiled into the binary (`POOL_FEE_ADDR` constant). Edit the `#define` at the top of `dgbpool.c` before compiling.

## Miner Configuration

Point any SHA256d-capable miner at the stratum server:

```
Pool URL:  stratum+tcp://YOUR_IP:3333
Worker:    YOUR_DGB_ADDRESS.workername
Password:  x
Algorithm: sha256d
```

For dgbstratum (private), the worker name is cosmetic - all rewards go to the address specified on the command line.

For dgbpool (public), the worker name **must** start with a valid DGB address (any format). The part after the dot is an optional worker label.

## Reverse Proxy (optional)

For the dgbpool HTTP dashboard, you can front it with nginx for SSL:

```nginx
server {
    listen 80;
    server_name pool.example.com;
    return 301 https://$host$request_uri;
}

server {
    listen 443 ssl;
    server_name pool.example.com;

    ssl_certificate     /etc/letsencrypt/live/pool.example.com/fullchain.pem;
    ssl_certificate_key /etc/letsencrypt/live/pool.example.com/privkey.pem;
    ssl_protocols       TLSv1.2 TLSv1.3;

    location / {
        proxy_pass http://127.0.0.1:8080;
        proxy_set_header Host $host;
        proxy_set_header X-Real-IP $remote_addr;
        proxy_set_header X-Forwarded-For $proxy_add_x_forwarded_for;
        proxy_set_header X-Forwarded-Proto $scheme;
        proxy_http_version 1.1;
        proxy_set_header Connection "";
    }
}
```

## Firewall

Open the relevant ports:

```bash
sudo ufw allow 3333/tcp   # stratum
sudo ufw allow 4444/tcp   # stratum (alternate)
sudo ufw allow 80/tcp     # HTTP redirect
sudo ufw allow 443/tcp    # HTTPS dashboard
```

## Protocol Notes

- GBT `getblocktemplate` is called with the DGB-specific second parameter `"sha256d"` for algo selection
- Block version from GBT already contains algo bits (`0x200` for SHA256D at bits 8-11) - used as-is
- Version rolling mask `0x1fffe000` protects algo bits `0xF00` and BIP9 top bits `0xE0000000`
- Coinbase scriptSig: BIP34 height + block signature + extranonce1 (4 bytes) + extranonce2 (4 bytes)
- Segwit: witness commitment from GBT added as OP_RETURN output; coinbase witness is 32-byte zero

## License

Do whatever you want with it.
