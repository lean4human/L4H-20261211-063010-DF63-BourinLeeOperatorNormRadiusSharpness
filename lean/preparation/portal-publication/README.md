# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Is the radius term sharp in the Bourin–Lee operator norm bound?

## Original statement

    For every $r>0$ and $\varepsilon>0$, do there exist a positive integer $n$, a center $c\in\mathbb C$, and matrices $A,B,N\in M_n(\mathbb C)$ such that $N$ is normal, its spectrum is contained in the closed disc $\{z\in\mathbb C: |z-c|\le r\}$, the block matrix
    $$
    M=\begin{bmatrix} A & N \\ N^* & B \end{bmatrix}
    $$
    is positive semidefinite, and
    $$
    \|M\|_\infty \ge \|A+B\|_\infty+r-\varepsilon \, ?
    $$

## Source or original work

    Jean-Christophe Bourin and Eun-Young Lee, Eigenvalue inequalities for positive block matrices with the inradius of the numerical range, first arXiv version, 2021. Section Two, Question Two dot Five, final sentence on printed page five. The paragraph immediately after Corollary Three dot One on printed page six asks the same sharpness question in operator norm.

## Definitions and assumptions

    Here $M_n(\mathbb C)$ denotes the complex square matrices of size $n$, $N^*$ is the conjugate transpose, and normality means $NN^*=N^*N$. The norm $\|\cdot\|_\infty$ is the operator norm induced by the Euclidean norm. The block matrix and its diagonal sum $A+B$ are positive semidefinite, so their operator norms are their largest eigenvalues.
