import Canon.Diagram.Basic

/-!
# Adequate diagrams, by counting state circles

For a set `J` of crossings of a diagram `D`, the state diagram `D(J)` is the collection of circles
left when every crossing is resolved in the way that `J` tells. A diagram is `+`adequate when
`D(I \ {a})` has one circle fewer than `D(I)` for every crossing `a`, where `I` is the set of all
crossings; it is `-`adequate when `D({a})` has one circle fewer than `D(∅)` for every `a`; and it
is adequate when it is both. `Diagram.PD.IsAdequate` is the same notion through state graphs.

## Main definitions

* `Diagram.PD.IsPlusMinusAdequate`: the diagram is `+`adequate and `-`adequate.
-/

namespace Diagram

namespace PD

/-- The state attached to a set `J` of crossings: the crossings in `J` are resolved one way, the
`B`-smoothing of `Diagram.PD.smooth`, and the others the other way. -/
def stateOfSet (D : PD) (J : Finset D.Crossing) : D.State := fun c => decide (c ∈ J)

/-- A diagram `D` with set of crossings `I` is adequate when it is `+`adequate and `-`adequate:
for every crossing `a` the state diagram `D(I \ {a})` has exactly one circle fewer than `D(I)`,
and `D({a})` has exactly one circle fewer than `D(∅)`. Here `D(J)` is the collection of circles
got by resolving the crossings as the set `J` tells, and its circles are counted by
`Diagram.PD.numCircles`.
Convention: the crossings in `J` get the `B`-smoothing and the others the `A`-smoothing, and exchanging the two does not change the notion.
See more: futer-kalfagianni-purcell-slopes p.2
See more: kalfagianni-tran-knot-cabling p.14 -/
def IsPlusMinusAdequate (D : PD) : Prop :=
  (∀ a : D.Crossing,
      D.numCircles (D.stateOfSet (Finset.univ.erase a)) + 1 =
        D.numCircles (D.stateOfSet Finset.univ)) ∧
    ∀ a : D.Crossing,
      D.numCircles (D.stateOfSet {a}) + 1 = D.numCircles (D.stateOfSet ∅)

instance (D : PD) : Decidable D.IsPlusMinusAdequate := by
  unfold IsPlusMinusAdequate
  infer_instance

end PD

end Diagram
