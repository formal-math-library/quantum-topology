/-
Adequate link diagrams.
-/
import Canon.Diagram.StateGraph
import Mathlib.Combinatorics.Graph.Simple

/-!
# Adequate diagrams

A link diagram is `A`-adequate when the state graph of its all-`A` state has no loop, that is,
when no crossing joins a circle of the all-`A` state to itself.  It is `B`-adequate when the same
holds for the all-`B` state, and adequate when it is both.

## Main definitions

* `Diagram.PD.IsAAdequate`, `Diagram.PD.IsBAdequate`: the diagram is `A`-adequate, `B`-adequate.
* `Diagram.PD.IsAdequate`: the diagram is adequate.
-/

namespace Diagram

namespace PD

/-- The state graph of a state has no loop exactly when, at every crossing, the two arcs of the
smoothing lie on different circles of the state. -/
theorem stateGraph_loopless_iff (D : PD) (s : D.State) :
    (D.stateGraph s).Loopless ↔
      ∀ c : D.Crossing, D.dartCircle s (c, 0) ≠ D.dartCircle s (c, 2) := by
  constructor
  · intro h c hc
    refine h.not_isLoopAt c (D.dartCircle s (c, 0)) ?_
    show s(D.dartCircle s (c, 0), D.dartCircle s (c, 0)) =
      s(D.dartCircle s (c, 0), D.dartCircle s (c, 2))
    rw [← hc]
  · intro h
    refine ⟨fun c x hx => h c ?_⟩
    have hx' : s(x, x) = s(D.dartCircle s (c, 0), D.dartCircle s (c, 2)) := hx
    rcases Sym2.eq_iff.1 hx' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h1.symm.trans h2
    · exact h2.symm.trans h1

/-- The state graph of a state has no loop exactly when, at every crossing, the darts `0` and `2`
are not related by the relation of lying on one circle of the state.  This form is used to decide
the condition. -/
theorem stateGraph_loopless_iff_circleSetoid (D : PD) (s : D.State) :
    (D.stateGraph s).Loopless ↔ ∀ c : D.Crossing, ¬ (D.circleSetoid s).r (c, 0) (c, 2) := by
  rw [stateGraph_loopless_iff]
  exact forall_congr' fun c => not_congr (D.dartCircle_eq_iff s (c, 0) (c, 2))

/-- A diagram is `A`-adequate when the state graph of its all-`A` state, the state that takes
the `A`-smoothing at every crossing, has no loop: the two arcs that replace a crossing never lie
on one circle of that state.

See more: futer-kalfagianni-purcell-slopes p.2
See more: kalfagianni-tran-knot-cabling p.14
Convention: the all-`A` state is the state with value `false`, the `A`-smoothing of `Diagram.PD.smooth`, at every crossing. -/
def IsAAdequate (D : PD) : Prop :=
  (D.stateGraph fun _ => false).Loopless

instance (D : PD) : Decidable D.IsAAdequate := by
  unfold IsAAdequate
  exact decidable_of_iff _ (D.stateGraph_loopless_iff_circleSetoid _).symm

/-- A diagram is `B`-adequate when the state graph of its all-`B` state, the state that takes
the `B`-smoothing at every crossing, has no loop: the two arcs that replace a crossing never lie
on one circle of that state.

See more: futer-kalfagianni-purcell-slopes p.2
See more: kalfagianni-tran-knot-cabling p.14
Convention: the all-`B` state is the state with value `true`, the `B`-smoothing of `Diagram.PD.smooth`, at every crossing. -/
def IsBAdequate (D : PD) : Prop :=
  (D.stateGraph fun _ => true).Loopless

instance (D : PD) : Decidable D.IsBAdequate := by
  unfold IsBAdequate
  exact decidable_of_iff _ (D.stateGraph_loopless_iff_circleSetoid _).symm

/-- A diagram is adequate when it is both `A`-adequate and `B`-adequate.

See more: futer-kalfagianni-purcell-slopes p.2
See more: kalfagianni-tran-knot-cabling p.14 -/
def IsAdequate (D : PD) : Prop :=
  D.IsAAdequate ∧ D.IsBAdequate

instance (D : PD) : Decidable D.IsAdequate := by
  unfold IsAdequate; infer_instance

end PD

end Diagram
