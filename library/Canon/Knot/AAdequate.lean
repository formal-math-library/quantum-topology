/-
A-adequate links.
-/
import Canon.Diagram.Adequate
import Canon.Diagram.Presents

/-!
# A-adequate links

A link is `A`-adequate when one of its diagrams is, that is, when it has a diagram in which, at
every crossing, the two arcs of the `A`-smoothing lie on distinct circles of the all-`A` state.

## Main definitions

* `Knot.Link.IsAAdequate`: a link in `ℝ³` has an `A`-adequate diagram.
-/

open scoped Manifold

namespace Knot

/-- A link in `ℝ³` is *`A`-adequate* when at least one of the diagrams that represent it is
`A`-adequate: some code `P`, with a direction `o`, is a diagram of the link, and the all-`A` state
graph of `P` has no loop.

See more: armond-head-tail-conjecture p.3
Convention: a link in the 3-sphere is given as a link in ℝ³, up to isotopy, and a diagram of it is a code of the vertical projection of some isotopic link; the direction `o` plays no role in the condition. -/
def Link.IsAAdequate {n : ℕ}
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) : Prop :=
  ∃ (P : Diagram.PD) (o : P.Orientation), P.IsDiagramOf o L ∧ P.IsAAdequate

end Knot
