/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.LegOrder
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.PlanPlumb

/-!
# The plans of the three patterns of two elements

The places, tilts, rates and directions from left to right with which `{1, 4}`, `{0, 1}` and
`{3, 4}` are drawn, the exact tables of the middles and levels of the faces, and the finite
conditions on the plans.

## Main definitions

* `DefectTQFT.MoveBall.oneFourPlan`, `DefectTQFT.MoveBall.zeroOnePlan`,
  `DefectTQFT.MoveBall.threeFourPlan`.

## Main results

* `DefectTQFT.MoveBall.place_leg_one_eq`, `DefectTQFT.MoveBall.faceLevel_eq_table`: the tables.
* `DefectTQFT.MoveBall.isOrdered_oneFourPlan` and its fellows: the conditions.
-/

open Set RibbonGraphB

noncomputable section

namespace DefectTQFT.MoveBall

open DualModel (bary vertex leg)

/-! ### The tables of the pentagon -/

/-- The middles of the faces in the plane. -/
def shadowMiddle : Fin 5 → Fin 4 → ℝ × ℝ :=
  ![![(-2 / 3, 4 / 3), (-2 / 3, -4 / 3), (2 / 3, -1), (2 / 3, 1)],
    ![(0, 0), (-2 / 3, -4 / 3), (4 / 3, -7 / 3), (4 / 3, -1 / 3)],
    ![(4 / 3, 1 / 3), (2 / 3, -1), (4 / 3, -7 / 3), (8 / 3, 0)],
    ![(2 / 3, 1), (4 / 3, -1 / 3), (8 / 3, 0), (4 / 3, 7 / 3)],
    ![(-2 / 3, 4 / 3), (0, 0), (4 / 3, 1 / 3), (4 / 3, 7 / 3)]]

/-- The levels of the faces at their middles. -/
def shadowLevel : Fin 5 → Fin 4 → ℝ :=
  ![![0, 4, 4 / 5, 16 / 5], ![2, 4, 0, 4], ![0, 4 / 5, 0, 2], ![16 / 5, 4, 2, 4], ![0, 2, 0, 4]]

/-- The middles of the quadrilaterals. -/
def quadMiddle : Fin 5 → ℝ × ℝ :=
  ![(0, 0), (1 / 2, -1), (3 / 2, -3 / 4), (3 / 2, 3 / 4), (1 / 2, 1)]

theorem place_zero_eq (l : Fin 5) : place l 0 = quadMiddle l := by
  fin_cases l <;> simp [place, bary, Fin.sum_univ_four, quad, position, quadMiddle] <;> norm_num

theorem place_leg_one_eq (l : Fin 5) (a : Fin 4) : place l (leg a 1) = shadowMiddle l a := by
  have hb : ∀ i, bary (leg a 1) i = if i = a then 0 else 1 / 3 := fun i => by
    have := bary_smul_leg_one 1 a i
    rw [one_smul] at this
    rw [this]
    split <;> norm_num
  simp only [place, hb, Fin.sum_univ_four]
  fin_cases l <;> fin_cases a <;> simp [quad, position, shadowMiddle] <;> norm_num

/-- **The levels of the faces.** -/
theorem faceLevel_eq_table (l : Fin 5) (a : Fin 4) : faceLevel l a = shadowLevel l a := by
  rw [faceLevel, place_leg_one_eq]
  fin_cases l <;> fin_cases a <;>
    simp only [shadowMiddle, shadowLevel, DualModel.isUpper, upperLevel, lowerLevel, roofLevel,
      massSide, massBelow, mass, share, quadWeight, quadDepth, pentagonDepth, sideForm, edgeForm,
      quad, position, Fin.reduceFinMk, Fin.reduceAdd, Fin.isValue, Matrix.cons_val, cond] <;>
    norm_num

namespace PatternPlan

variable (plan : PatternPlan)

/-- A table of the corners at the places of the cells. -/
def HasSlots (S : Fin 5 → Fin 4 → Fin 4) : Prop :=
  ∀ k j, corner plan.places k (S k j) = j

variable {plan} {S : Fin 5 → Fin 4 → Fin 4}

theorem HasSlots.faceSlot_eq (h : plan.HasSlots S) (k : Fin 5) (j : Fin 4) :
    faceSlot plan.places k j = S k j := by
  conv_lhs => rw [← h k j]
  exact faceSlot_corner _ _ _

theorem HasSlots.faceShift_eq (h : plan.HasSlots S) (k : Fin 5) (j : Fin 4) :
    plan.faceShift k j = shadowMiddle (plan.places.symm k) (S k j) -
      quadMiddle (plan.places.symm k) := by
  rw [← place_leg_one_eq, ← place_zero_eq, ← h.faceSlot_eq, eq_sub_iff_add_eq, add_comm]
  exact plan.add_faceShift k j

/-- The middle of a face of a plan in the tables. -/
theorem HasSlots.faceSpot_eq (h : plan.HasSlots S) (k : Fin 5) (j : Fin 4) :
    plan.faceSpot k j = shadowMiddle (plan.places.symm k) (S k j) := by
  rw [faceSpot, h.faceShift_eq, place_zero_eq, add_sub_cancel]

theorem HasSlots.isTurned_iff (h : plan.HasSlots S) (k : Fin 5) (j : Fin 4) :
    plan.IsTurned k j ↔ plan.couponRate (plan.places.symm k) * outward (DualModel.isUpper j) *
      outward (DualModel.isUpper (S k j)) < 0 := by
  rw [IsTurned, slotSign, h.faceSlot_eq]

/-- The plane part of a vector of the model in the middles of the faces. -/
theorem cellSpread_eq (k : Fin 5) (w : ℝ × ℝ × ℝ) : cellSpread plan.places k w =
    w.1 • ((-3 / 2 : ℝ) • (plan.faceShift k 1 - plan.faceShift k 3)) +
      w.2.1 • ((-3 / 2 : ℝ) • (plan.faceShift k 2 - plan.faceShift k 0)) +
      w.2.2 • ((-3 / 4 : ℝ) •
        (plan.faceShift k 0 + plan.faceShift k 2 - plan.faceShift k 1 - plan.faceShift k 3)) := by
  have hn : ∀ v, -cellSpread plan.places k v = cellSpread plan.places k ((-1 : ℝ) • v) := fun v => by
    rw [cellSpread_smul, neg_one_smul]
  simp only [faceShift, leg_one_eq, sub_eq_add_neg, hn, ← cellSpread_smul, ← cellSpread_add]
  congr 1
  simp [vertex]
  ext <;> simp <;> ring

end PatternPlan

/-! ### The plans -/

/-- **The plan of `{1, 4}`.** -/
def oneFourPlan : PatternPlan where
  places := Equiv.refl _
  tilt := 0
  couponRate := ![-1 / 200, -1 / 200, -1 / 200, 1 / 200, 1 / 200]
  across := ![(-3, -1), (-3, -1), (-1, 1), (-3, 1), (-1, 1)]

/-- **The plan of `{0, 1}`.** -/
def zeroOnePlan : PatternPlan where
  places :=
    { toFun := ![2, 1, 3, 4, 0]
      invFun := ![4, 1, 0, 2, 3]
      left_inv := by decide
      right_inv := by decide }
  tilt := ![0, 0, (-11 / 200, 3 / 100), (1 / 280, -3 / 700), (1 / 150, -1 / 60)]
  couponRate := ![1 / 200, 1 / 200, -3 / 25, 3 / 175, -9 / 200]
  across := ![(3, 4), (3, 4), (-2, 5), (3, 4), (-2, 5)]

/-- **The plan of `{3, 4}`.** -/
def threeFourPlan : PatternPlan where
  places :=
    { toFun := ![2, 4, 0, 1, 3]
      invFun := ![2, 3, 0, 4, 1]
      left_inv := by decide
      right_inv := by decide }
  tilt := ![0, (-1 / 150, -1 / 60), (-1 / 280, -3 / 700), (11 / 200, 3 / 100), 0]
  couponRate := ![1 / 200, -9 / 200, 3 / 175, -3 / 25, 1 / 200]
  across := ![(1, -1), (-1, -3), (1, -1), (0, -1), (1, -1)]

theorem oneFour_places_mem (m : Fin 5) :
    oneFourPlan.places m ∈ ({1, 4} : Finset (Fin 5)) ↔ layerSide m = false := by
  revert m
  decide

theorem zeroOne_places_mem (m : Fin 5) :
    zeroOnePlan.places m ∈ ({0, 1} : Finset (Fin 5)) ↔ layerSide m = false := by
  revert m
  decide

theorem threeFour_places_mem (m : Fin 5) :
    threeFourPlan.places m ∈ ({3, 4} : Finset (Fin 5)) ↔ layerSide m = false := by
  revert m
  decide

/-- The corners at the places of the cells of `{1, 4}`. -/
def oneFourSlots : Fin 5 → Fin 4 → Fin 4 :=
  ![![1, 2, 3, 0], ![1, 2, 3, 0], ![1, 2, 3, 0], ![0, 1, 2, 3], ![0, 1, 2, 3]]

/-- The corners at the places of the cells of `{0, 1}`. -/
def zeroOneSlots : Fin 5 → Fin 4 → Fin 4 :=
  ![![1, 0, 2, 3], ![0, 1, 2, 3], ![0, 1, 2, 3], ![0, 2, 1, 3], ![3, 1, 0, 2]]

/-- The corners at the places of the cells of `{3, 4}`. -/
def threeFourSlots : Fin 5 → Fin 4 → Fin 4 :=
  ![![3, 1, 0, 2], ![2, 0, 3, 1], ![2, 3, 0, 1], ![2, 3, 0, 1], ![2, 3, 1, 0]]

theorem hasSlots_oneFourPlan : oneFourPlan.HasSlots oneFourSlots := by
  unfold PatternPlan.HasSlots
  decide

theorem hasSlots_zeroOnePlan : zeroOnePlan.HasSlots zeroOneSlots := by
  unfold PatternPlan.HasSlots
  decide

theorem hasSlots_threeFourPlan : threeFourPlan.HasSlots threeFourSlots := by
  unfold PatternPlan.HasSlots
  decide

theorem isCoreTilt_oneFourPlan : oneFourPlan.IsCoreTilt := by
  refine PatternPlan.isCoreTilt_of_vertices _ fun k j => ?_
  rw [hasSlots_oneFourPlan.faceSlot_eq]
  fin_cases k <;> fin_cases j <;> simp [oneFourPlan, oneFourSlots, shadowMiddle, quadMiddle, planForm,
      DualModel.isUpper, DualModel.side, vertex, outward, Equiv.coe_fn_symm_mk, placeRate, baryRate, bary, quad, position, Fin.sum_univ_four] <;> norm_num

theorem isCoreTilt_zeroOnePlan : zeroOnePlan.IsCoreTilt := by
  refine PatternPlan.isCoreTilt_of_vertices _ fun k j => ?_
  rw [hasSlots_zeroOnePlan.faceSlot_eq]
  fin_cases k <;> fin_cases j <;> simp [zeroOnePlan, zeroOneSlots, shadowMiddle, quadMiddle, planForm,
      DualModel.isUpper, DualModel.side, vertex, outward, Equiv.coe_fn_symm_mk, placeRate, baryRate, bary, quad, position, Fin.sum_univ_four] <;> norm_num

theorem isCoreTilt_threeFourPlan : threeFourPlan.IsCoreTilt := by
  refine PatternPlan.isCoreTilt_of_vertices _ fun k j => ?_
  rw [hasSlots_threeFourPlan.faceSlot_eq]
  fin_cases k <;> fin_cases j <;> simp [threeFourPlan, threeFourSlots, shadowMiddle, quadMiddle, planForm,
      DualModel.isUpper, DualModel.side, vertex, outward, Equiv.coe_fn_symm_mk, placeRate, baryRate, bary, quad, position, Fin.sum_univ_four] <;> norm_num

theorem isSteep_oneFourPlan : oneFourPlan.IsSteep := by
  refine ⟨fun l => ?_, fun l => ?_, fun k j h => ?_⟩
  · fin_cases l <;> simp [oneFourPlan, oneFourSlots, shadowMiddle, quadMiddle, planForm,
      DualModel.isUpper, DualModel.side, vertex, outward, Equiv.coe_fn_symm_mk, abs_div] <;> norm_num
  · fin_cases l <;> simp [oneFourPlan, oneFourSlots, shadowMiddle, quadMiddle, planForm,
      DualModel.isUpper, DualModel.side, vertex, outward, Equiv.coe_fn_symm_mk, abs_div] <;> norm_num
  · rw [hasSlots_oneFourPlan.isTurned_iff] at h
    fin_cases k <;> fin_cases j <;> revert h <;> simp [oneFourPlan, oneFourSlots, shadowMiddle, quadMiddle, planForm,
      DualModel.isUpper, DualModel.side, vertex, outward, Equiv.coe_fn_symm_mk, abs_div] <;> norm_num

theorem isSteep_zeroOnePlan : zeroOnePlan.IsSteep := by
  refine ⟨fun l => ?_, fun l => ?_, fun k j h => ?_⟩
  · fin_cases l <;> simp [zeroOnePlan, zeroOneSlots, shadowMiddle, quadMiddle, planForm,
      DualModel.isUpper, DualModel.side, vertex, outward, Equiv.coe_fn_symm_mk, abs_div] <;> norm_num
  · fin_cases l <;> simp [zeroOnePlan, zeroOneSlots, shadowMiddle, quadMiddle, planForm,
      DualModel.isUpper, DualModel.side, vertex, outward, Equiv.coe_fn_symm_mk, abs_div] <;> norm_num
  · rw [hasSlots_zeroOnePlan.isTurned_iff] at h
    fin_cases k <;> fin_cases j <;> revert h <;> simp [zeroOnePlan, zeroOneSlots, shadowMiddle, quadMiddle, planForm,
      DualModel.isUpper, DualModel.side, vertex, outward, Equiv.coe_fn_symm_mk, abs_div] <;> norm_num

theorem isSteep_threeFourPlan : threeFourPlan.IsSteep := by
  refine ⟨fun l => ?_, fun l => ?_, fun k j h => ?_⟩
  · fin_cases l <;> simp [threeFourPlan, threeFourSlots, shadowMiddle, quadMiddle, planForm,
      DualModel.isUpper, DualModel.side, vertex, outward, Equiv.coe_fn_symm_mk, abs_div] <;> norm_num
  · fin_cases l <;> simp [threeFourPlan, threeFourSlots, shadowMiddle, quadMiddle, planForm,
      DualModel.isUpper, DualModel.side, vertex, outward, Equiv.coe_fn_symm_mk, abs_div] <;> norm_num
  · rw [hasSlots_threeFourPlan.isTurned_iff] at h
    fin_cases k <;> fin_cases j <;> revert h <;> simp [threeFourPlan, threeFourSlots, shadowMiddle, quadMiddle, planForm,
      DualModel.isUpper, DualModel.side, vertex, outward, Equiv.coe_fn_symm_mk, abs_div] <;> norm_num

theorem straight_oneFourPlan (k : Fin 5) (j : Fin 4) : ¬ oneFourPlan.IsTurned k j := by
  rw [hasSlots_oneFourPlan.isTurned_iff]
  fin_cases k <;> fin_cases j <;> simp [oneFourPlan, oneFourSlots, shadowMiddle, quadMiddle, planForm,
      DualModel.isUpper, DualModel.side, vertex, outward, Equiv.coe_fn_symm_mk, mul_neg] <;> norm_num

theorem isTurning_oneFourPlan : oneFourPlan.IsTurning := by
  refine ⟨fun k t ht e => ?_, fun l => ?_, fun l => ?_⟩
  · have h₁ := congrArg Prod.fst e
    have h₂ := congrArg Prod.snd e
    obtain ⟨a, b⟩ := ht
    fin_cases k <;> revert h₁ h₂ <;> simp [oneFourPlan, oneFourSlots, shadowMiddle, quadMiddle, planForm,
      DualModel.isUpper, DualModel.side, vertex, outward, Equiv.coe_fn_symm_mk, bandPos] <;> norm_num <;> intros <;> linarith
  · rw [PatternPlan.squareSpread, PatternPlan.cellSpread_eq]
    simp only [hasSlots_oneFourPlan.faceShift_eq, Equiv.symm_apply_apply]
    fin_cases l <;> simp [oneFourPlan, oneFourSlots, shadowMiddle, quadMiddle, planForm,
      DualModel.isUpper, DualModel.side, vertex, outward, Equiv.coe_fn_symm_mk, mul_add] <;> norm_num
  · fin_cases l <;> simp [oneFourPlan, oneFourSlots, shadowMiddle, quadMiddle, planForm,
      DualModel.isUpper, DualModel.side, vertex, outward, Equiv.coe_fn_symm_mk, ne_eq] <;> norm_num

theorem isTurning_zeroOnePlan : zeroOnePlan.IsTurning := by
  refine ⟨fun k t ht e => ?_, fun l => ?_, fun l => ?_⟩
  · have h₁ := congrArg Prod.fst e
    have h₂ := congrArg Prod.snd e
    obtain ⟨a, b⟩ := ht
    fin_cases k <;> revert h₁ h₂ <;> simp [zeroOnePlan, zeroOneSlots, shadowMiddle, quadMiddle, planForm,
      DualModel.isUpper, DualModel.side, vertex, outward, Equiv.coe_fn_symm_mk, bandPos] <;> norm_num <;> intros <;> linarith
  · rw [PatternPlan.squareSpread, PatternPlan.cellSpread_eq]
    simp only [hasSlots_zeroOnePlan.faceShift_eq, Equiv.symm_apply_apply]
    fin_cases l <;> simp [zeroOnePlan, zeroOneSlots, shadowMiddle, quadMiddle, planForm,
      DualModel.isUpper, DualModel.side, vertex, outward, Equiv.coe_fn_symm_mk, mul_add] <;> norm_num
  · fin_cases l <;> simp [zeroOnePlan, zeroOneSlots, shadowMiddle, quadMiddle, planForm,
      DualModel.isUpper, DualModel.side, vertex, outward, Equiv.coe_fn_symm_mk, ne_eq] <;> norm_num

theorem isTurning_threeFourPlan : threeFourPlan.IsTurning := by
  refine ⟨fun k t ht e => ?_, fun l => ?_, fun l => ?_⟩
  · have h₁ := congrArg Prod.fst e
    have h₂ := congrArg Prod.snd e
    obtain ⟨a, b⟩ := ht
    fin_cases k <;> revert h₁ h₂ <;> simp [threeFourPlan, threeFourSlots, shadowMiddle, quadMiddle, planForm,
      DualModel.isUpper, DualModel.side, vertex, outward, Equiv.coe_fn_symm_mk, bandPos] <;> norm_num <;> intros <;> linarith
  · rw [PatternPlan.squareSpread, PatternPlan.cellSpread_eq]
    simp only [hasSlots_threeFourPlan.faceShift_eq, Equiv.symm_apply_apply]
    fin_cases l <;> simp [threeFourPlan, threeFourSlots, shadowMiddle, quadMiddle, planForm,
      DualModel.isUpper, DualModel.side, vertex, outward, Equiv.coe_fn_symm_mk, mul_add] <;> norm_num
  · fin_cases l <;> simp [threeFourPlan, threeFourSlots, shadowMiddle, quadMiddle, planForm,
      DualModel.isUpper, DualModel.side, vertex, outward, Equiv.coe_fn_symm_mk, ne_eq] <;> norm_num

theorem isOrdered_oneFourPlan : oneFourPlan.IsOrdered := by
  have h := hasSlots_oneFourPlan
  refine ⟨fun k => ?_, fun k => ?_, fun k j ht => absurd ht (straight_oneFourPlan k j),
    fun k j _ _ => ?_, fun k j ht => absurd ht (straight_oneFourPlan k j),
    fun k j ht => absurd ht (straight_oneFourPlan k j)⟩
  · rw [PatternPlan.modelOffset, PatternPlan.cellSpread_eq]
    simp only [h.faceShift_eq]
    fin_cases k <;> simp [oneFourPlan, oneFourSlots, shadowMiddle, quadMiddle, planForm,
      DualModel.isUpper, DualModel.side, vertex, outward, Equiv.coe_fn_symm_mk, mul_add] <;> norm_num
  · rw [PatternPlan.modelOffset, PatternPlan.cellSpread_eq]
    simp only [h.faceShift_eq]
    fin_cases k <;> simp [oneFourPlan, oneFourSlots, shadowMiddle, quadMiddle, planForm,
      DualModel.isUpper, DualModel.side, vertex, outward, Equiv.coe_fn_symm_mk, mul_add] <;> norm_num
  · rw [PatternPlan.faceOffset, h.faceShift_eq]
    fin_cases k <;> fin_cases j <;> simp [oneFourPlan, oneFourSlots, shadowMiddle, quadMiddle, planForm,
      DualModel.isUpper, DualModel.side, vertex, outward, Equiv.coe_fn_symm_mk, mul_add] <;> norm_num

/-- The reach of the shadows from left to right. -/
theorem abs_zeroOneFaceOffset_le (k : Fin 5) (i : Fin 4) :
    |planForm (zeroOnePlan.across (zeroOnePlan.places.symm k))
      (shadowMiddle (zeroOnePlan.places.symm k) (zeroOneSlots k i) -
        quadMiddle (zeroOnePlan.places.symm k))| ≤ (![5, 8, 8, 8, 6] : Fin 5 → ℝ) k := by
  rw [abs_le]
  fin_cases k <;> fin_cases i <;> simp [zeroOnePlan, zeroOneSlots, shadowMiddle, quadMiddle, planForm,
      DualModel.isUpper, DualModel.side, outward, Equiv.coe_fn_symm_mk] <;> norm_num

theorem isOrdered_zeroOnePlan : zeroOnePlan.IsOrdered := by
  have h := hasSlots_zeroOnePlan
  refine ⟨fun k => ?_, fun k => ?_, fun k j ht => ?_, fun k j ht ht' => ?_, fun k j ht => ?_,
    fun k j ht i => ?_⟩
  · rw [PatternPlan.modelOffset, PatternPlan.cellSpread_eq]
    simp only [h.faceShift_eq]
    fin_cases k <;> simp [zeroOnePlan, zeroOneSlots, shadowMiddle, quadMiddle, planForm,
      DualModel.isUpper, DualModel.side, vertex, outward, Equiv.coe_fn_symm_mk, mul_add] <;> norm_num
  · rw [PatternPlan.modelOffset, PatternPlan.cellSpread_eq]
    simp only [h.faceShift_eq]
    fin_cases k <;> simp [zeroOnePlan, zeroOneSlots, shadowMiddle, quadMiddle, planForm,
      DualModel.isUpper, DualModel.side, vertex, outward, Equiv.coe_fn_symm_mk, mul_add] <;> norm_num
  all_goals simp only [h.isTurned_iff, PatternPlan.faceOffset, h.faceShift_eq] at *
  · fin_cases k <;> fin_cases j <;> revert ht <;> simp [zeroOnePlan, zeroOneSlots, shadowMiddle, quadMiddle, planForm,
      DualModel.isUpper, DualModel.side, vertex, outward, Equiv.coe_fn_symm_mk, mul_add] <;> norm_num
  · fin_cases k <;> fin_cases j <;> revert ht ht' <;> simp [zeroOnePlan, zeroOneSlots, shadowMiddle, quadMiddle, planForm,
      DualModel.isUpper, DualModel.side, vertex, outward, Equiv.coe_fn_symm_mk, mul_add] <;> norm_num
  · fin_cases k <;> fin_cases j <;> revert ht <;> simp [zeroOnePlan, zeroOneSlots, shadowMiddle, quadMiddle, planForm,
      DualModel.isUpper, DualModel.side, vertex, outward, Equiv.coe_fn_symm_mk, mul_add] <;> norm_num
  · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (abs_zeroOneFaceOffset_le k i) (by norm_num)) ?_
    fin_cases k <;> fin_cases j <;> revert ht <;> simp [zeroOnePlan, zeroOneSlots, shadowMiddle, quadMiddle, planForm,
      DualModel.isUpper, DualModel.side, outward, Equiv.coe_fn_symm_mk] <;> norm_num

/-- The reach of the shadows from left to right. -/
theorem abs_threeFourFaceOffset_le (k : Fin 5) (i : Fin 4) :
    |planForm (threeFourPlan.across (threeFourPlan.places.symm k))
      (shadowMiddle (threeFourPlan.places.symm k) (threeFourSlots k i) -
        quadMiddle (threeFourPlan.places.symm k))| ≤ 4 := by
  rw [abs_le]
  fin_cases k <;> fin_cases i <;> simp [threeFourPlan, threeFourSlots, shadowMiddle, quadMiddle, planForm,
      DualModel.isUpper, DualModel.side, outward, Equiv.coe_fn_symm_mk] <;> norm_num

theorem isOrdered_threeFourPlan : threeFourPlan.IsOrdered := by
  have h := hasSlots_threeFourPlan
  refine ⟨fun k => ?_, fun k => ?_, fun k j ht => ?_, fun k j ht ht' => ?_, fun k j ht => ?_,
    fun k j ht i => ?_⟩
  · rw [PatternPlan.modelOffset, PatternPlan.cellSpread_eq]
    simp only [h.faceShift_eq]
    fin_cases k <;> simp [threeFourPlan, threeFourSlots, shadowMiddle, quadMiddle, planForm,
      DualModel.isUpper, DualModel.side, vertex, outward, Equiv.coe_fn_symm_mk, mul_add] <;> norm_num
  · rw [PatternPlan.modelOffset, PatternPlan.cellSpread_eq]
    simp only [h.faceShift_eq]
    fin_cases k <;> simp [threeFourPlan, threeFourSlots, shadowMiddle, quadMiddle, planForm,
      DualModel.isUpper, DualModel.side, vertex, outward, Equiv.coe_fn_symm_mk, mul_add] <;> norm_num
  all_goals simp only [h.isTurned_iff, PatternPlan.faceOffset, h.faceShift_eq] at *
  · fin_cases k <;> fin_cases j <;> revert ht <;> simp [threeFourPlan, threeFourSlots, shadowMiddle, quadMiddle, planForm,
      DualModel.isUpper, DualModel.side, vertex, outward, Equiv.coe_fn_symm_mk, mul_add] <;> norm_num
  · fin_cases k <;> fin_cases j <;> revert ht ht' <;> simp [threeFourPlan, threeFourSlots, shadowMiddle, quadMiddle, planForm,
      DualModel.isUpper, DualModel.side, vertex, outward, Equiv.coe_fn_symm_mk, mul_add] <;> norm_num
  · fin_cases k <;> fin_cases j <;> revert ht <;> simp [threeFourPlan, threeFourSlots, shadowMiddle, quadMiddle, planForm,
      DualModel.isUpper, DualModel.side, vertex, outward, Equiv.coe_fn_symm_mk, mul_add] <;> norm_num
  · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (abs_threeFourFaceOffset_le k i) (by norm_num)) ?_
    fin_cases k <;> fin_cases j <;> revert ht <;> simp [threeFourPlan, threeFourSlots, shadowMiddle, quadMiddle, planForm,
      DualModel.isUpper, DualModel.side, outward, Equiv.coe_fn_symm_mk] <;> norm_num

/-- **The plan of `{1, 4}` fans.** -/
theorem isFanned_oneFourPlan : oneFourPlan.IsFanned := by
  have h := hasSlots_oneFourPlan
  refine ⟨fun l => ?_, fun l => ?_, straight_oneFourPlan, isOrdered_oneFourPlan.east,
    isOrdered_oneFourPlan.north, fun k j => ?_, fun k j => ?_, fun k j => ?_⟩
  · simp [oneFourPlan]
  · fin_cases l <;> simp [oneFourPlan, oneFourSlots, shadowMiddle, quadMiddle, planForm,
      DualModel.isUpper, DualModel.side, outward, Equiv.coe_fn_symm_mk, abs_div] <;> norm_num
  all_goals simp only [PatternPlan.flatShift, PatternPlan.upSpread, PatternPlan.cellSpread_eq,
    leg_one_eq, h.faceShift_eq, Equiv.apply_symm_apply]
  · fin_cases k <;> fin_cases j <;> simp [oneFourPlan, oneFourSlots, shadowMiddle, quadMiddle, planForm,
      DualModel.isUpper, DualModel.side, outward, Equiv.coe_fn_symm_mk, abs_of_pos, abs_of_neg] <;> norm_num
  · fin_cases k <;> fin_cases j <;> simp [oneFourPlan, oneFourSlots, shadowMiddle, quadMiddle, planForm,
      DualModel.isUpper, DualModel.side, outward, Equiv.coe_fn_symm_mk] <;> norm_num
  · fin_cases k <;> fin_cases j <;> simp [oneFourPlan, oneFourSlots, shadowMiddle, quadMiddle, planForm,
      DualModel.isUpper, DualModel.side, outward, Equiv.coe_fn_symm_mk,
      vertex] <;> norm_num

end DefectTQFT.MoveBall

end
