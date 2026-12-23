/-
Skein triples of oriented links of Euclidean 3-space.
-/
import Canon.Diagram.Presents
import Canon.Diagram.Skein

/-!
# Skein triples of oriented links in 3-space

A skein triple `(L₊, L₋, L₀)` consists of three oriented links in `ℝ³` with diagrams that are the
same outside a small disc, where the first shows a positive crossing, the second the negative
crossing and the third the smoothing that respects the directions.  This file says so for
parametrized links of `ℝ³`, through the codes of their diagrams.

## Main definitions

* `Diagram.IsEuclideanLinkSkeinTriple L₊ L₋ L₀`: the oriented links `L₊`, `L₋`, `L₀` of `ℝ³` have
  oriented diagrams that form a skein triple of diagrams.
-/

namespace Diagram

open scoped Manifold

/-- The ordered triple `(L₊, L₋, L₀)` of oriented links of `ℝ³` is a **skein triple**: the three
links have oriented diagrams `D₊`, `D₋`, `D₀` that agree outside one small disc.  In the disc
`D₊` has two directed strands that cross once, at a positive crossing; `D₋` has the same two
strands with the over- and the under-strand exchanged, so that the crossing is negative; and in
`D₀` the crossing is removed by the oriented smoothing, two disjoint arcs that join the incoming
ends to the outgoing ends.

The links `L₊` and `L₋` have the same number `n` of components; `L₀` has `m` components.

See more: murakami-intro-volume-conjecture p.9
See more: murakami-intro-volume-conjecture p.9
Convention: the links are parametrized links of `ℝ³`, directed by their parametrizations, and a diagram of a link is the code of a regular projection of a link isotopic to it, so that each of the three links enters through its isotopy class only. -/
def IsEuclideanLinkSkeinTriple {n m : ℕ}
    (Lp Lm : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (L0 : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m) : Prop :=
  ∃ P M Z : Σ D : PD, D.Orientation,
    PD.IsSkeinTriple P M Z ∧ P.1.IsDiagramOf P.2 Lp ∧ M.1.IsDiagramOf M.2 Lm ∧
      Z.1.IsDiagramOf Z.2 L0

end Diagram
