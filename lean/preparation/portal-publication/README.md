# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Babai’s construction problem for a non-diagonalizable 2-arc-transitive digraph

## Original statement

    Construct a finite 2-arc-transitive digraph whose adjacency matrix is not diagonalizable over $\mathbb{C}$.

## Source or original work

    László Babai, “Arc transitive covering digraphs and their eigenvalues,” Journal of Graph Theory 9(3) (1985), 363–370. Problem 1.4, first construction, quoted in Li, Xia, Zhou and Zhu as Problem 1.1 on p. 181.

## Definitions and assumptions

    A digraph here is a finite vertex set $V$ with an irreflexive arc relation $\to$. A 2-arc is a triple $(x_0,x_1,x_2)$ with $x_0\to x_1$ and $x_1\to x_2$. The set of 2-arcs is nonempty, and 2-arc-transitivity means that for any two such triples a permutation of $V$ preserving arcs in both directions sends the first triple to the second coordinate by coordinate. The complex adjacency matrix has entry $1$ at $(u,v)$ if $u\to v$ and entry $0$ otherwise. It is diagonalizable if $AP=PD$ for an invertible complex matrix $P$ and a complex diagonal matrix $D$.
