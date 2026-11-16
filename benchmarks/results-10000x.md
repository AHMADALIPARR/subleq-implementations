# SUBLEQ 10000× example harness

Times below are measured with hyperfine 1.19.0, warmup 3, 10 runs, not
estimated. Each case boots `stage0.dec` / `subleq.dec`, compiles the
example Forth source, then runs a `10000 for … next` loop of the
example kernel (`benchmarks/harness/*_10000.tail.fth`) and `bye`.

Units are seconds (wall-clock). Columns: VM × example, mean ± σ, min, max.

## Host

- OS: Linux (Debian), gcc (Debian 14.2.0-19) 14.2.0
- CPU: 8× Intel Xeon Processor (KVM hypervisor), 1 thread/core
- Full `lscpu`: `benchmarks/lscpu.txt`
- Time zone: America/Los_Angeles (PST)

## Method note

The 10000× harness in `benchmarks/run.sh` covers the six heavy examples
(bitcount, clz, crc, fibonacci, log, sqrt) on three VMs (jserv_opt,
jserv_plain, howerj): 18 cases. loops, scheduler, rainbow, and lshift
are not in that harness. Mandelbrot is omitted (`SKIP_MANDELBROT=1`).

The original `SKIP_MANDELBROT=1 bash benchmarks/run.sh` 10000× hyperfine
completed five cases (jserv_opt/jserv_plain/howerj bitcount, and
jserv_opt/jserv_plain clz) and was killed mid-`howerj_clz_10000` when
the box VM forked/rebooted. Those five rows are kept from
`benchmarks/hyperfine/x10000-partial-5.csv`. The remaining thirteen
cases were rerun with the same hyperfine flags and the same VM command
lines, without repeating the completed rows, finishing
Sun Nov 15 20:47:12 PST 2026, exit 0
(`benchmarks/hyperfine/x10000-rest.csv`). All 18 intended cases
completed; none failed or are missing.

hyperfine reported statistical outliers on `jserv_plain_sqrt_10000`
(range 1014.222 s … 2508.461 s). The measured values are reported as-is.

## Results

| VM × example | mean ± σ (s) | min (s) | max (s) |
|---|---:|---:|---:|
| `jserv_opt_bitcount_10000` | 18.484 ± 0.170 | 18.277 | 18.834 |
| `jserv_plain_bitcount_10000` | 34.918 ± 0.239 | 34.378 | 35.305 |
| `howerj_bitcount_10000` | 19.842 ± 0.041 | 19.782 | 19.910 |
| `jserv_opt_clz_10000` | 0.948 ± 0.039 | 0.930 | 1.059 |
| `jserv_plain_clz_10000` | 1.730 ± 0.009 | 1.708 | 1.738 |
| `howerj_clz_10000` | 1.056 ± 0.025 | 1.024 | 1.092 |
| `jserv_opt_crc_10000` | 1.070 ± 0.010 | 1.059 | 1.092 |
| `jserv_plain_crc_10000` | 2.017 ± 0.018 | 1.995 | 2.049 |
| `howerj_crc_10000` | 1.139 ± 0.008 | 1.127 | 1.153 |
| `jserv_opt_fibonacci_10000` | 0.558 ± 0.006 | 0.547 | 0.568 |
| `jserv_plain_fibonacci_10000` | 1.069 ± 0.015 | 1.050 | 1.097 |
| `howerj_fibonacci_10000` | 0.600 ± 0.004 | 0.595 | 0.606 |
| `jserv_opt_log_10000` | 220.314 ± 11.708 | 205.982 | 241.548 |
| `jserv_plain_log_10000` | 396.096 ± 10.784 | 384.608 | 415.097 |
| `howerj_log_10000` | 217.329 ± 1.388 | 215.584 | 219.565 |
| `jserv_opt_sqrt_10000` | 546.894 ± 11.139 | 533.951 | 564.931 |
| `jserv_plain_sqrt_10000` | 1282.782 ± 468.734 | 1014.222 | 2508.461 |
| `howerj_sqrt_10000` | 599.568 ± 33.378 | 572.701 | 689.335 |

## Source CSVs

- Combined: `benchmarks/results-10000x.csv`
- Original five rows: `benchmarks/hyperfine/x10000-partial-5.csv`
- Rerun of remaining cases: `benchmarks/hyperfine/x10000-rest.csv`
