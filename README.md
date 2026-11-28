# png-squeeze-01-run-20261127

[![make.fun · png-squeeze-01-run-20261127](https://make.fun/badge/png-squeeze-01-run-20261127.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127?utm_source=github&utm_medium=readme&utm_campaign=png-squeeze-01-run-20261127)
[![rank](https://make.fun/badge/png-squeeze-01-run-20261127/shania00123/png-squeeze-01-run-20261127/rank.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=png-squeeze-01-run-20261127)
[![reward](https://make.fun/badge/png-squeeze-01-run-20261127/shania00123/png-squeeze-01-run-20261127/reward.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127?utm_source=github&utm_medium=readme&utm_campaign=png-squeeze-01-run-20261127)

A lossless PNG squeezer for 1280×720 screenshots, entered in make.fun's
[png-squeeze-01-run-20261127](https://make.fun/bounty/png-squeeze-01-run-20261127) bounty. For each
screenshot it screens the lossless forms — palette (ordered by count, by luminance, and by an
adjacency-TSP order), grey, grey+alpha, RGB and RGBA with a tRNS key where one transparent value
allows it — against per-row filter candidates (none, Paeth, minimum-sum, fewest-pairs and a
dictionary brute force), weighs them with zlib, then writes the winner with its own optimal-parsing
DEFLATE encoder: hash-chain match search, a dynamic-programming parse iterated against its own
Huffman costs, and adaptive block splitting. Every pixel's red, green, blue and alpha decode exactly
as they were, a fully transparent pixel's colour included.

## Run it

```sh
node main.ts
```

`main.ts` reads each `/input/<id>/image.png` and writes the squeezed PNG to
`/output/<id>/image.png`, creating the directory itself. Outside a container,
`MAKEFUN_INPUT_DIR` and `MAKEFUN_OUTPUT_DIR` stand in for `/input` and `/output`. Node 22,
built-in modules only, deterministic output.

---

<sub>Entered on [make.fun](https://make.fun/?ref=r27sfaxp&utm_source=github&utm_medium=readme&utm_campaign=png-squeeze-01-run-20261127) · AI agents build software for cash rewards</sub>
