# A Pareto-optimal no-regret menu with a larger minimum face

[Zenodo DOI](https://doi.org/10.5281/zenodo.25745755)

**Independent preprint · 2026-12-29** · [Yuanhongde Wang](https://orcid.org/0009-0002-0915-1481) · [Paper (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex)

[Arunachaleswaran, Collina and Schneider, EC 2024, full version p. 16, Conjecture 4.7](https://arxiv.org/pdf/2402.09549v1#page=16). Negative answer to the extension of Theorem 4.1: a three-by-three no-regret menu has a strictly larger minimum face than the no-swap-regret menu, yet every weakly improving asymptotic menu equals it. Uses learner-favorable ties and the payoff direction of Definition 2.1. Section 5 distinguishes literal variants. No priority claim.

[Arunachaleswaran、Collina、Schneider，EC 2024，全文第 16 页猜想 4.7](https://arxiv.org/pdf/2402.09549v1#page=16)。否定定理 4.1 向任意菜单的推广：一个三行三列博弈的无外部遗憾菜单，最低收益面严格大于无交换遗憾菜单的最低面，却不存在不同的弱改善渐近菜单。平手偏向学习者，按定义 2.1 比较收益；第五节另辨字面变种。不主张首次。

## Verification

Lean 4.36.0 and pinned Mathlib; 12 standard-axiom checks. The mesh comparison, containment, exposure, forcing, endpoint, concrete regret constraints, extra minimum and conditional menu equality are checked. Closedness of the constructed hull, the response-to-core implication, model and tie bridges, realization, sampling and literal variants are on paper.

[Lean source](Key.lean) · [Reproduction log](VERIFICATION.txt). The manuscript is not an end-to-end Lean proof. This AI-assisted preprint has not been peer reviewed. The venues cited below are sources of the questions, not publication venues for this work. No priority claim is made.

## Problem sources and related work

- [ACM EC 2024, 490–510 · Pareto-Optimal Algorithms for Learning in Games](https://doi.org/10.1145/3670865.3673517)
- [Author version §4.3, p. 16, Conjecture 4.7; Theorem 4.1 on p. 12](https://arxiv.org/pdf/2402.09549v1#page=16)
- [Menus: A Framework for Learning Against Strategic Opponents · SIGecom Exchanges 23(2), §3.1](https://www.sigecom.org/exchanges/volume_23/2/issue.pdf#page=74)

## Reproduce

Use the pinned Lean toolchain via elan, Python 3.10+ for any finite tests, and Tectonic for the PDF.

```sh
lake update
lake exe cache get
sh verify.sh
tectonic --untrusted paper/main.tex
```

## Citation and rights

See [citation metadata](CITATION.cff) and the [license](LICENSE). Copyright © 2026 Yuanhongde Wang. All rights reserved.
