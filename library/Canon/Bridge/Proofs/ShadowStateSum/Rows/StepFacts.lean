import Canon.Bridge.Proofs.ShadowStateSum.Rows.Steps
import Mathlib.Data.Fintype.Pi

/-!
# The states along the steps of a germ

The lists of steps depend on three finite parameters, so what the row needs of them is read off
from all cases: the first and the last step are thetas, the bundle at the core lists the legs in
order or turned with every sector passed, the legs at a bundle are three different ones, and each
sector goes in at one step, where its leg is first and has not passed one.

## Main results

* `Canon.ShadowRow.stateFrom_eq_apply`: one step.
* `Canon.ShadowRow.stateFrom_zero`: the bundle at the core.
* `Canon.ShadowRow.existsUnique_midStep`, `Canon.ShadowRow.midStep_spec`: the steps of the sectors.
-/

noncomputable section

namespace Canon.ShadowRow

/-- The bundle at a step from that at the next. -/
theorem stateFrom_eq_apply (L : List GermStep) (π : Fin 3 → Fin 3) (j : Fin L.length) :
    stateFrom L π j = (L.get j).apply (stateFrom L π (j + 1)) := by
  simp only [stateFrom, List.drop_eq_getElem_cons j.2, List.foldr_cons, List.get_eq_getElem]

theorem stateFrom_length (L : List GermStep) (π : Fin 3 → Fin 3) :
    stateFrom L π L.length = ⟨π, fun _ ↦ false⟩ := by
  simp [stateFrom]

variable (turned : Bool) (sectors : Fin 3 → Bool) {π : Fin 3 → Fin 3} (hπ : Function.Bijective π)

include hπ in
/-- The bundle at the core: every sector passed, the legs in order or turned. -/
theorem stateFrom_zero :
    (stateFrom (stepList turned sectors π) π 0).order = cond turned ![1, 2, 0] id ∧
      (stateFrom (stepList turned sectors π) π 0).passed = sectors := by
  revert turned sectors π; decide +kernel

include hπ in
/-- The legs at a bundle are three different ones. -/
theorem bijective_stateFrom_order :
    ∀ j : Fin ((stepList turned sectors π).length + 1),
      Function.Bijective (stateFrom (stepList turned sectors π) π j).order := by
  revert turned sectors π; decide +kernel

include hπ in
/-- A sector goes in strictly inside the list, at a first leg that has one and none yet. -/
theorem midStep_spec :
    ∀ j : Fin (stepList turned sectors π).length, (stepList turned sectors π).get j = .mid →
      0 < (j : ℕ) ∧ (j : ℕ) + 1 < (stepList turned sectors π).length ∧
        sectors ((stateFrom (stepList turned sectors π) π (j + 1)).order 0) = true ∧
        (stateFrom (stepList turned sectors π) π (j + 1)).passed
          ((stateFrom (stepList turned sectors π) π (j + 1)).order 0) = false := by
  revert turned sectors π; decide +kernel

include hπ in
/-- Each sector goes in at one step. -/
theorem existsUnique_midStep :
    ∀ i : Fin 3, sectors i = true →
      ∃! j : Fin (stepList turned sectors π).length, (stepList turned sectors π).get j = .mid ∧
        (stateFrom (stepList turned sectors π) π (j + 1)).order 0 = i := by
  simp only [ExistsUnique]
  revert turned sectors π; decide +kernel

end Canon.ShadowRow
