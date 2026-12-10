# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Infinite quinary words avoiding Cartesian-tree squares of half-length at least three

## Original statement

    Does there exist a one-sided infinite word over a five-letter ordered alphabet whose adjacent length-$h$ factors have distinct ordered Cartesian-tree shapes at every starting index and for every $h\ge 3$?
    
    $$
    \exists w:\mathbb{N}\to\Sigma_5,\quad
    \forall i,h\in\mathbb{N},\quad h\ge 3\ \Longrightarrow\
    \operatorname{CT}(w[i..i+h))\ne \operatorname{CT}(w[i+h..i+2h)).
    $$

## Source or original work

    Hiroki Shibata, Takuya Mieno, Dominik Köppl, and Shunsuke Inenaga, *Relaxation of Square-Freeness*, arXiv:2607.00674v2 (14 July 2026). Table 1 explicitly marks the Cartesian-tree case at $\sigma=5$, $\ell=3$ as open. The dash at the same position in Table 2 inherits the prediction from the waved infinity at $\sigma=3$, $\ell=3$, which the caption describes as conjectural on the basis of experiments. Section 2 specifies the length cutoff. Table 1 cites Park et al. for Cartesian-tree equivalence. [Table 1, p. 2](https://arxiv.org/pdf/2607.00674v2#page=2) · [Table 2, p. 11](https://arxiv.org/pdf/2607.00674v2#page=11) · [§2, p. 3](https://arxiv.org/pdf/2607.00674v2#page=3) · [Park et al., CPM 2019](https://doi.org/10.4230/LIPIcs.CPM.2019.16)

## Definitions and assumptions

    Take $\mathbb{N}=\{0,1,2,\ldots\}$ and $\Sigma_5=\{0,1,2,3,4\}$ with the usual order. The word $w:\mathbb{N}\to\Sigma_5$ may use any subset of the alphabet. The factor $w[a..b)$ consists of the letters at indices $a,\ldots,b-1$. For each nonempty factor, form its Cartesian tree by taking the leftmost occurrence of a minimum letter as the root and recursively taking the prefix and suffix on either side as the left and right subtrees. The empty factor gives the empty tree. Let $\operatorname{CT}$ retain the rooted ordered tree shape and discard the letters. Two consecutive length-$h$ factors of the same shape form a Cartesian-tree square of total length $2h$.
