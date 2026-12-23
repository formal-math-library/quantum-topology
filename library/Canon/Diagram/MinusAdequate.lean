/-
Minus-adequate link diagrams, by the count of state circles.
-/
import Canon.Diagram.Basic

/-!
# Minus-adequate diagrams

For a set `J` of crossings of a link diagram `D`, let `D(J)` be the state that takes the positive
smoothing, the `A`-smoothing, at the crossings of `J` and the negative smoothing, the
`B`-smoothing, at the others, and let `|D(J)|` be its number of circles.  The diagram is
`−`adequate when `|D({a})| = |D(∅)| − 1` for every crossing `a`: changing one smoothing of the
all-negative state to the positive one loses exactly one circle.

## Main definition

* `Diagram.PD.IsMinusAdequate`: the diagram is `−`adequate.
-/

namespace Diagram

namespace PD

/-- A link diagram `D` is `−`adequate when, for every crossing `a`, the state `D({a})` has exactly
one circle less than the state `D(∅)`.  Here `D(J)` is the state with the positive smoothing, the
`A`-smoothing, at the crossings of `J` and the negative smoothing, the `B`-smoothing, at all
others: `D(∅)` is the all-`B` state and `D({a})` differs from it at the crossing `a` only.

See more: futer-kalfagianni-purcell-slopes p.2
See more: kalfagianni-tran-knot-cabling p.14
Convention: a state is the indicator of the crossings with the `B`-smoothing, as in `Diagram.PD.smooth`, so `D(∅)` is the constant state `true` and `D({a})` is `false` at `a` only; the `A`-smoothing there joins each end of the over strand to the next end clockwise, which merges the two corners that the over strand sweeps when rotated counterclockwise; the equation is written `|D({a})| + 1 = |D(∅)|`. -/
def IsMinusAdequate (D : PD) : Prop :=
  ∀ a : D.Crossing,
    D.numCircles (Function.update (fun _ => true) a false) + 1 = D.numCircles fun _ => true

instance (D : PD) : Decidable D.IsMinusAdequate := by
  unfold IsMinusAdequate
  infer_instance

end PD

end Diagram
