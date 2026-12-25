# The gross code family has distance below the conjectured value

[Yoder et al.](https://arxiv.org/abs/2506.03094) define a family of bivariate bicycle codes that contains the 144-qubit gross code. In Section 5 they conjecture that the distance is 6(2r + b − 1) on a torus of size 6(r + b) × 6r, for b = 0 or 1.

This repository has operators that are lighter than that and still change the stored data.

| Torus | r | b | Physical qubits | Conjectured distance | Weight found |
|---|---|---|---|---|---|
| 768 × 762 | 127 | 1 | 1,170,432 | 1,524 | 1,080 |
| 762 × 756 | 126 | 1 | 1,152,144 | 1,512 | 1,428 |

Both extend to infinite families. The distances of the 144-qubit and 288-qubit gross codes are not affected. We have no counterexample for r below 126.

![The 1,080 qubits of the first operator on the 768 by 762 torus](operator.svg)

The proof is in [paper/gross-code-distance.pdf](paper/gross-code-distance.pdf) (4 pages). The archived version is [doi.org/10.5281/zenodo.25641216](https://doi.org/10.5281/zenodo.25641216).

## Checks

```sh
python3 verify.py
```

This needs only Python 3.9 or later. It builds both operators, evaluates every Z check, and shows by Gaussian elimination that neither operator is a product of X checks. It takes under a second.

```sh
cd lean && lean GrossDistance.lean
```

This needs Lean 4.36.0, without Mathlib. The theorem `conjecture_false` covers b = 1 and r = 127t for every t ≥ 1, and `distance_le` gives the bound 1,080t. The second operator in the table has no Lean proof.

## Files

| File | Contents |
|---|---|
| `steps.json` | The three patterns that make up both operators |
| `verify.py` | The Python check |
| `lean/GrossDistance.lean` | The Lean proof |
| `paper/` | The note and its source. `make_tables.py` writes the appendix and the figure data |

## Use of AI

Astra 6.3, an AI model, found the first counterexample (weight 1,376 on the 768 × 762 torus) and proved that it is not a product of checks. Other AI agents found the lighter patterns and wrote the Lean proof, the programs and the draft of the note.

## Contact

David H. Silver, [david@remiza.ai](mailto:david@remiza.ai). An explanation for non-specialists is at [grosskit.com](https://grosskit.com/results/gross-code-distance/).
