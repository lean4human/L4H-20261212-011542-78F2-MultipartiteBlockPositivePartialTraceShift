# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Is the partial trace shift of a multipartite block-positive operator positive semidefinite?

## Original statement

    For every finite tensor product described below, every block-positive operator $W$, and every retained factor $j$, is
    $$
    W+I_1\otimes\cdots\otimes I_{j-1}\otimes \operatorname{Tr}_{\ne j}(W)\otimes I_{j+1}\otimes\cdots\otimes I_r \succeq 0 \, ?
    $$
    Here the second term acts by the retained partial trace on the $j$th factor and by the identity on every other factor.

## Source or original work

    Frederik vom Ende and Simon Cichy, Simple Sufficient Criteria for Optimality of Entanglement Witnesses (2025 preprint). Section Four, page twelve, the third follow-up question and its continuation at the top of the right column.

## Definitions and assumptions

    Let $r\ge 3$, let $\mathcal{H}_i=\mathbb{C}^{d_i}$ with arbitrary positive integers $d_i$, and let $\mathcal{H}=\bigotimes_{i=1}^r \mathcal{H}_i$. For an operator $W$ on $\mathcal{H}$, block positivity means that
    $$
    \left\langle x_1\otimes\cdots\otimes x_r,\; W(x_1\otimes\cdots\otimes x_r)\right\rangle \in [0,\infty)
    \quad\text{for every }x_i\in\mathcal{H}_i.
    $$
    Write $I_i$ for the identity on $\mathcal{H}_i$. For each $j\in\{1,\ldots,r\}$, $\operatorname{Tr}_{\ne j}$ is the unnormalized partial trace over all factors other than $\mathcal{H}_j$.
