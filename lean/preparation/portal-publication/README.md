# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Minimum cycle counts for ornaments with five attachment vertices at lengths 3, 4 and 5

## Original statement

    Fix $s=5$ and let $L\in\{3,4,5\}$. For this $L$, call a count $p$ feasible if some finite difference distance magic oriented base with a specified labeling admits an ornament consisting of $p$ disjoint consistently directed $L$-cycles, with exactly five distinct attachment vertices. Prove that the least feasible $p$ is $7$ at $L=3$, $5$ at $L=4$, and $4$ at $L=5$. For each length, prove attainment and the lower bound for every feasible attachment over all such bases and labelings.

## Source or original work

    Roza Aceska, McKailyn Lort, Allison Ripperger and Zach Wilcher (2026), Questions of minimality for DDMOGs and cycle ornaments, arXiv:2611.10196v1. §1.2, Question 1.9, PDF p. 4, with s = 5 and L ∈ {3, 4, 5}.

## Definitions and assumptions

    The base is an orientation of a finite simple graph with $n$ vertices and a specified DDM labeling $g$ bijective onto $\{1,\ldots,n\}$. Edgeless bases are allowed. A vertex weight is the incoming-neighbor label sum minus the outgoing-neighbor label sum. A DDM labeling has a common vertex weight, which is necessarily zero. The disjoint union of the cycles is disjoint from the base and has a single bijective labeling $h$ onto $\{n+1,\ldots,n+pL\}$. For a cycle vertex $x$, let $w(x)=h(\operatorname{pred}(x))-h(\operatorname{succ}(x))$. In the unshifted weighted sum each nonzero magnitude $a=|w(x)|$ must occur as a base label. If $w(x)=a>0$, add the arc from $x$ to the base vertex labeled $a$. If $w(x)=-a<0$, add the arc from that base vertex to $x$. Retain both internal arc sets and the given labelings. The joined graph must be oriented and the combined labeling must be DDM. Exactly five base vertices must be incident to cross arcs.
