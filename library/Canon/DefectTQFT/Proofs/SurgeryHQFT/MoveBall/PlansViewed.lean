/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.PlanFront
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.Plans

/-!
# The framings of the three plans face the viewer

The plane framings of the faces of the three plans, and the sign conditions on them that make the
framing of every leg face the viewer.  Only one segment, of the tilted cell at the place `3` of
`{0, 1}`, needs the second form of its condition.

## Main results

* `DefectTQFT.MoveBall.isViewed_oneFourPlan`, `DefectTQFT.MoveBall.isViewed_zeroOnePlan`,
  `DefectTQFT.MoveBall.isViewed_threeFourPlan`: the conditions.
-/

open Set

noncomputable section

namespace DefectTQFT.MoveBall

open DualModel (bary vertex leg)

/-- The framing of a model face in the vertices. -/
theorem faceFraming_eq_vertices (j : Fin 4) : faceFraming j =
    (![(1, 0, 0), (1 / 2, -1 / 2, 1), (1 / 2, -1 / 2, 1), (0, -1, 0)] : Fin 4 → ℝ × ℝ × ℝ) j := by
  fin_cases j <;> ext <;>
    simp [faceFraming, vertex, DualModel.firstVertex, DualModel.lastVertex] <;> norm_num

namespace PatternPlan

variable {plan : PatternPlan} {S : Fin 5 → Fin 4 → Fin 4}

/-- The height of the framing of a face in the coordinates of its quadrilateral. -/
theorem HasSlots.reslot_faceFraming (h : plan.HasSlots S) (k : Fin 5) (j : Fin 4) :
    (reslot plan.places k (faceFraming j)).2.2 =
      ((vertex (S k (DualModel.firstVertex j))).2.2 -
        (vertex (S k (DualModel.lastVertex j))).2.2) / 2 := by
  rw [faceFraming, sub_eq_add_neg (vertex (DualModel.firstVertex j)), reslot_smul, reslot_add,
    ← neg_one_smul ℝ (vertex (DualModel.lastVertex j)), reslot_smul, reslot_vertex, reslot_vertex,
    h.faceSlot_eq, h.faceSlot_eq]
  simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
  ring

end PatternPlan

/-- The plane framings of the faces of `{1, 4}`. -/
def oneFourSpread : Fin 5 → Fin 4 → ℝ × ℝ :=
  ![![(-2, 7 / 2), (0, 4), (0, 4), (2, 7 / 2)], ![(-2, 7 / 2), (1, 2), (1, 2), (3, 3 / 2)],
    ![(0, 4), (1, 2), (1, 2), (3, 3 / 2)], ![(0, 4), (1, 2), (1, 2), (3, -3 / 2)],
    ![(2, 7 / 2), (3, 3 / 2), (3, 3 / 2), (3, -3 / 2)]]

/-- The plane framings of the faces of `{0, 1}`. -/
def zeroOneSpread : Fin 5 → Fin 4 → ℝ × ℝ :=
  ![![(3, 3 / 2), (2, 7 / 2), (2, 7 / 2), (2, 1 / 2)],
    ![(3, 3 / 2), (2, -1 / 2), (2, -1 / 2), (2, -7 / 2)],
    ![(2, 7 / 2), (2, -1 / 2), (2, -1 / 2), (2, -7 / 2)],
    ![(2, 7 / 2), (2, -1 / 2), (2, -1 / 2), (-1, -2)],
    ![(2, 1 / 2), (2, -7 / 2), (2, -7 / 2), (-1, -2)]]

/-- The plane framings of the faces of `{3, 4}`. -/
def threeFourSpread : Fin 5 → Fin 4 → ℝ × ℝ :=
  ![![(1, -2), (-2, -7 / 2), (-2, -7 / 2), (-2, 1 / 2)],
    ![(1, -2), (-2, -1 / 2), (-2, -1 / 2), (-2, 7 / 2)],
    ![(-2, -7 / 2), (-2, -1 / 2), (-2, -1 / 2), (-2, 7 / 2)],
    ![(-2, -7 / 2), (-2, -1 / 2), (-2, -1 / 2), (-3, 3 / 2)],
    ![(-2, 1 / 2), (-2, 7 / 2), (-2, 7 / 2), (-3, 3 / 2)]]

theorem faceSpread_oneFourPlan (k : Fin 5) (j : Fin 4) :
    oneFourPlan.faceSpread k j = oneFourSpread k j := by
  rw [PatternPlan.faceSpread, PatternPlan.cellSpread_eq, faceFraming_eq_vertices]
  simp only [hasSlots_oneFourPlan.faceShift_eq]
  fin_cases k <;> fin_cases j <;> simp [oneFourPlan, oneFourSlots, oneFourSpread,
    shadowMiddle, quadMiddle] <;> norm_num

theorem faceSpread_zeroOnePlan (k : Fin 5) (j : Fin 4) :
    zeroOnePlan.faceSpread k j = zeroOneSpread k j := by
  rw [PatternPlan.faceSpread, PatternPlan.cellSpread_eq, faceFraming_eq_vertices]
  simp only [hasSlots_zeroOnePlan.faceShift_eq]
  fin_cases k <;> fin_cases j <;> simp [zeroOnePlan, zeroOneSlots, zeroOneSpread,
    shadowMiddle, quadMiddle] <;> norm_num

theorem faceSpread_threeFourPlan (k : Fin 5) (j : Fin 4) :
    threeFourPlan.faceSpread k j = threeFourSpread k j := by
  rw [PatternPlan.faceSpread, PatternPlan.cellSpread_eq, faceFraming_eq_vertices]
  simp only [hasSlots_threeFourPlan.faceShift_eq]
  fin_cases k <;> fin_cases j <;> simp [threeFourPlan, threeFourSlots, threeFourSpread,
    shadowMiddle, quadMiddle] <;> norm_num

theorem isViewed_oneFourPlan : oneFourPlan.IsViewed := by
  refine ⟨fun k => ?_, fun k j => Or.inl ?_, fun k j q => ?_⟩
  · simp only [PatternPlan.cellSpread_eq, hasSlots_oneFourPlan.faceShift_eq]
    fin_cases k <;> simp [oneFourPlan, oneFourSlots, shadowMiddle, quadMiddle, planForm] <;>
      norm_num
  · rw [faceSpread_oneFourPlan, hasSlots_oneFourPlan.faceShift_eq]
    fin_cases k <;> fin_cases j <;> simp [oneFourPlan, oneFourSlots, oneFourSpread, shadowMiddle,
      quadMiddle, planForm] <;> norm_num
  · rw [faceSpread_oneFourPlan]
    fin_cases q <;> fin_cases k <;> fin_cases j <;>
      simp [oneFourPlan, oneFourSpread, planForm, planTurn, bandPos] <;> norm_num

set_option maxHeartbeats 1000000 in
theorem isViewed_zeroOnePlan : zeroOnePlan.IsViewed := by
  refine ⟨fun k => ?_, fun k j => ?_, fun k j q => ?_⟩
  · simp only [PatternPlan.cellSpread_eq, hasSlots_zeroOnePlan.faceShift_eq]
    fin_cases k <;> simp [zeroOnePlan, zeroOneSlots, shadowMiddle, quadMiddle, planForm] <;>
      norm_num
  · simp only [PatternPlan.pushedSide, PatternPlan.slopedSide, faceSpread_zeroOnePlan,
      hasSlots_zeroOnePlan.faceShift_eq, hasSlots_zeroOnePlan.faceSlot_eq,
      hasSlots_zeroOnePlan.reslot_faceFraming]
    fin_cases k <;> fin_cases j <;> simp [zeroOnePlan, zeroOneSlots, zeroOneSpread, shadowMiddle,
      quadMiddle, planForm, rise, baryRate, bary, quadSlope, vertex,
      leg_one_eq, DualModel.firstVertex, DualModel.lastVertex] <;> norm_num
  · rw [faceSpread_zeroOnePlan]
    fin_cases q <;> fin_cases k <;> fin_cases j <;>
      simp [zeroOnePlan, zeroOneSpread, planForm, planTurn, bandPos] <;> norm_num

theorem isViewed_threeFourPlan : threeFourPlan.IsViewed := by
  refine ⟨fun k => ?_, fun k j => Or.inl ?_, fun k j q => ?_⟩
  · simp only [PatternPlan.cellSpread_eq, hasSlots_threeFourPlan.faceShift_eq]
    fin_cases k <;> simp [threeFourPlan, threeFourSlots, shadowMiddle, quadMiddle, planForm] <;>
      norm_num
  · rw [faceSpread_threeFourPlan, hasSlots_threeFourPlan.faceShift_eq]
    fin_cases k <;> fin_cases j <;> simp [threeFourPlan, threeFourSlots, threeFourSpread,
      shadowMiddle, quadMiddle, planForm] <;> norm_num
  · rw [faceSpread_threeFourPlan]
    fin_cases q <;> fin_cases k <;> fin_cases j <;>
      simp [threeFourPlan, threeFourSpread, planForm, planTurn, bandPos] <;> norm_num

end DefectTQFT.MoveBall

end
