import Canon.GaussDiagram.StateCurve
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The numbers of a state of a Gauss diagram

A state `s` has two numbers, `|s|` and `p(s)`: the number of components of its curve, and the sum
of its values times the signs of the arrows.

## Main definitions

* `GaussDiagramB.stateNumbers`: the pair `(|s|, p(s))`.
-/

namespace GaussDiagramB

variable {n : ℕ}

/-- The pair `(|s|, p(s))` of a state `s`: the number of connected components of the curve
`GaussDiagramB.curveGraph`, in which every chord is doubled as `s` prescribes on it, and the sum
over the arrows `c` of `s c * sign c`.

See more: cdm-vassiliev-book p.406
See more: cdm-vassiliev-book p.405
See more: cdm-vassiliev-book p.406
Convention: the diagram may lie on any number of circles, a knot having one; a circle without arrow ends is one component. -/
noncomputable def stateNumbers (G : GaussDiagramB n) (s : G.State) : ℕ × ℤ :=
  (Nat.card (G.curveGraph s).ConnectedComponent, G.stateWeight s)

end GaussDiagramB
