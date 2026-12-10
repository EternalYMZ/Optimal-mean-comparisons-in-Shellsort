# P04 · Optimal mean comparisons in ordinary Shellsort

This research chronology uses the dates of the underlying project records. Where a public Git commit is cited, its recorded timestamp is shown in UTC. The basic cost is the number of executed key comparisons in ordinary linear insertion along gap chains.

## 2026-11-20 · Contraction on actual intermediate states

The analytical construction used two fixed gaps to control the low-denominator frequencies that a third pass might preserve. For the remaining frequencies, it grouped reduced denominators and applied separated sampling on short intervals. The one-block contraction averages over the third gap from a common entrance state. Summing over thresholds converts the discrepancy budget to squared displacement and bounds the cost at successive scales. Averaging over preselected tables then gives a fixed witness for the uniform-input mean. The formal snapshot on the following day records the executed-cost conclusion. [Public account of the spectral argument](https://github.com/EternalYMZ/Optimal-mean-comparisons-in-Shellsort/blob/cdebfde06/brief.md)

## 2026-11-21T11:08:48Z · Optimal order with a table determined by size

For $n\ge2$, take the minimum $m_n$ of the uniform-input mean over all deterministic decreasing gap tables below $n$ ending in 1. The formal result is $\log_2(n!)\le m_n\le(1+2^{165})n\log_2 n$. The lower bound uses comparison transcripts. The upper construction uses spectral contraction of squared displacement and charges the intervening linear-insertion passes. A separate witness for the upper bound uses at most $\lfloor\log_2 n\rfloor$ passes. The cost metric covers comparisons during sorting. [Initial checked scope](https://github.com/EternalYMZ/Optimal-mean-comparisons-in-Shellsort/commit/fe3fbebaa) · [Formal mean optimum](https://github.com/EternalYMZ/Optimal-mean-comparisons-in-Shellsort/blob/cdebfde06/Shellsort/VerifiedOptimum.lean)

## 2026-11-21T23:59:02Z · Seven-pass constraint at a billion keys

A bounded-pass entropy argument and a rational finite certificate give a mean of at least $50{,}017{,}307{,}496$ comparisons for every legal table with at most seven passes on one billion uniformly permuted distinct keys. The conclusion quantifies over the complete legal family at that pass cap. [Seven-pass milestone](https://github.com/EternalYMZ/Optimal-mean-comparisons-in-Shellsort/commit/7041c6724) · [Proof and arithmetic certificate](https://github.com/EternalYMZ/Optimal-mean-comparisons-in-Shellsort/blob/cdebfde06/certificates/seven-pass-proof.md)

## 2026-11-25T05:21:03Z · Consecutive three-pass blocks

Two retained gaps followed by a third chosen from a finite menu give schedules with a controlled length and an executed comparison bound. Lean checks menu density, table legality and correctness, and squared-displacement contraction at seed centers up to 49,932. Keeping a fraction $\eta>0$ of a menu increases the verified pointwise energy bound by at most a factor $1/\eta$. A later replay records the two revisions and their independent kernel roots. [Consecutive blocks](https://github.com/EternalYMZ/Optimal-mean-comparisons-in-Shellsort/commit/776455d3d) · [Submenu result](https://github.com/EternalYMZ/Optimal-mean-comparisons-in-Shellsort/commit/d439356fd) · [Replay index](https://github.com/EternalYMZ/Optimal-mean-comparisons-in-Shellsort/blob/cdebfde06/certificates/consecutive-blocks/p04_lean_replay.json)

## 2026-11-26T07:39:26Z · Restricting the allowed gaps

The analytical catalogue classification gives order $n\log n$ for an eventually periodic nonempty tail of gcd 1 and order $n^{3/2}$ for a tail gcd $d>1$. For tail gcd 2, the largest permitted odd gap $H$, counting gap 1, gives the coefficient $\sqrt{\pi/128}/H$. For a finite catalogue, the maximum permitted gap $B$ gives $n^2/(4B)+O_B(n^{3/2})$. Nested divisor exceptions have calculable optimal coefficients and compulsory gaps. The formal library covers the specified finite parity, quotient, and menu interfaces. [Catalogue milestone](https://github.com/EternalYMZ/Optimal-mean-comparisons-in-Shellsort/commit/a1f60eb49) · [Catalogue assumptions, results, and replays](https://github.com/EternalYMZ/Optimal-mean-comparisons-in-Shellsort/blob/cdebfde06/certificates/periodic-catalogues/README.md)

## 2026-12-04T23:10:39Z · Random schedules and deterministic selection

The revised scope states which expectation belongs to each assertion. The random-table bound averages over a table drawn in advance for each fixed input. The deterministic selection bound averages over the prescribed input law for the selected table. The sharper distributional and selection bounds have analytical proofs. The all-size end-to-end Lean upper coefficient remains $1+2^{165}$. Efficient exact minimization and convergence of $m_n/(n\log_2 n)$ remain open in this record. [Quantifier revision](https://github.com/EternalYMZ/Optimal-mean-comparisons-in-Shellsort/commit/cdebfde06)
