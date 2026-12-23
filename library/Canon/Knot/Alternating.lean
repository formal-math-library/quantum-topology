/-
Alternating knots and links.
-/
import Canon.Diagram.Alternating
import Canon.Diagram.Presents

/-!
# Alternating knots

A knot is alternating when at least one of its diagrams is alternating.

## Main definitions

* `Knot.Link.IsAlternating`: a link in `ℝ³` has an alternating diagram.
-/

open scoped Manifold

namespace Knot

/-- A knot in `ℝ³` is *alternating* when at least one of the diagrams that represent it is
alternating: some code `P`, with a direction `o`, is a diagram of the knot, in the sense of
`Diagram.PD.IsDiagramOf`, and `P` is alternating, in the sense of `Diagram.PD.IsAlternating`:
travelling along the curve, one passes alternately over and under at the successive crossings.

One alternating diagram is enough: an alternating knot also has diagrams that are not
alternating.  The definition is stated for a link `L` with any number of components.  The
direction `o` of the code is that of the parametrization of `L`; it plays no role in the
condition on `P`, and a link and the link with all components reversed are alternating together.

See more: cdm-vassiliev-book p.22
See more: cdm-vassiliev-book p.22
Convention: stated for links with any number of components, the source's knots being the case of one component; a link stands for its isotopy class, as in the source, and a diagram representing it is a code of the vertical projection of some link isotopic to it. -/
def Link.IsAlternating {n : ℕ}
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) : Prop :=
  ∃ (P : Diagram.PD) (o : P.Orientation), P.IsDiagramOf o L ∧ P.IsAlternating

end Knot
