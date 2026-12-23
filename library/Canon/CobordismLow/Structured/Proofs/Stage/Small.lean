import Canon.CobordismLow.Structured.Proofs.Opens.LocallySmall
import Canon.CobordismLow.Structured.Proofs.Stage.Tower

/-!
# The tower over the locally small bordisms

The locally small bordisms are hereditary in all directions, so they begin a tower of stages, and
the bordisms with one of finitely many properties include locally in every member of it.

## Main results

* `CobordismLow.Stage.isLocal_valueSub_le_stageTower`.
-/

open Canon.Bordism
open CobordismLow.Opens (valueSub locallySmallSub)

namespace CobordismLow.Stage

variable {n N : ℕ} (D : FieldType n) (U : Fin (N + 1) → D.Value → Prop)

/-- A bordism with one of the properties is in every member of the tower. -/
theorem valueSub_le_stageTower (j : ℕ) (hj : j ≤ n) :
    Local.Sub.iUnion (fun i ↦ valueSub D (U i)) ≤ stageTower (locallySmallSub D U) j :=
  fun _ _ _ h ↦ le_stageTower (Opens.isHereditary_locallySmallSub D U 0) j hj _
    (Opens.iUnion_valueSub_le_locallySmallSub D U _ h)

/-- **Excision up to the tower.** The bordisms with one of the properties include locally in
every member of the tower of stages over the locally small bordisms. -/
theorem isLocal_valueSub_le_stageTower (hU : ∀ i L x, U i x → U i (D.map L x)) (j : ℕ)
    (hj : j ≤ n) :
    Local.IsLocal (Local.Sub.homOfLE (valueSub_le_stageTower D U j hj)) := by
  have h := (Opens.isLocal_homOfLE_locallySmallSub D U hU).comp
    (isLocal_le_stageTower (Opens.isHereditary_locallySmallSub D U 0) j hj)
  rw [Local.Sub.homOfLE_comp] at h
  exact h

end CobordismLow.Stage
