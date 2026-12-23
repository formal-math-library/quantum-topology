/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.PlanFront
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.PlanRows
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.Plans

/-!
# The untilted plan keeps bands and legs apart

On both sides of `{1, 4}` no face is at the height of its coupon, and a leg that passes the band
of another cell is farther out along its direction than the legs of that cell.

## Main results

* `DefectTQFT.MoveBall.isApart_oneFourPlan`: the two sides.
-/

open Set RibbonGraphB

noncomputable section

namespace DefectTQFT.MoveBall

set_option maxHeartbeats 2000000 in
theorem isApart_oneFourPlan (i : Bool) : oneFourPlan.IsApart {1, 4} i := by
  have h := hasSlots_oneFourPlan
  refine ⟨fun k hk j hj => ?_, fun k hk k' hk' hne j j' h₀ h₁ => ?_⟩
  · rw [PatternPlan.endLevel, if_pos hj, h.faceSlot_eq, faceLevel_eq_table, lt_abs]
    clear h
    cases i <;> fin_cases k <;>
      first
        | exact absurd hk (by decide)
        | (fin_cases j <;>
            first
              | exact absurd hj (by decide)
              | (simp [oneFourPlan, oneFourSlots, shadowLevel, middleLevel]; norm_num))
  · simp only [PatternPlan.endLevel, PatternPlan.slotSign, h.faceSlot_eq, h.faceShift_eq,
      h.faceSpot_eq, faceLevel_eq_table, place_zero_eq] at h₀ h₁ ⊢
    rw [lt_abs, abs_lt, abs_lt]
    clear h
    cases i <;> fin_cases k <;>
      first
        | exact absurd hk (by decide)
        | (fin_cases k' <;>
            first
              | exact absurd hk' (by decide)
              | exact absurd rfl hne
              | (fin_cases j' <;> revert h₀ h₁ <;> fin_cases j <;>
                  simp [oneFourPlan, oneFourSlots, shadowLevel, shadowMiddle, quadMiddle, sideSet,
                    middleLevel, planForm, DualModel.isUpper, outward, Fin.succAbove,
                    Fin.lt_def] <;>
                  norm_num))

end DefectTQFT.MoveBall

end
