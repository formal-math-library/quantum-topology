/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.PlanDrawing
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.PlansViewed

/-!
# The ends of the columns of the three plans

Which face of each plan is over which free spot, and turns at the ends that bring the framings
of these faces to the viewer.

## Main definitions

* `DefectTQFT.MoveBall.PatternPlan.endTurns`: turns with given ratios and amounts.
* `DefectTQFT.MoveBall.oneFourSpots` and its fellows: the spots of the faces.

## Main results

* `DefectTQFT.MoveBall.isReaching_oneFourPlan`, `DefectTQFT.MoveBall.isEndTurned_oneFourPlan`,
  `DefectTQFT.MoveBall.isModerate_oneFourPlan`, `DefectTQFT.MoveBall.signed_oneFourPlan` and
  their fellows.
* `DefectTQFT.MoveBall.isDrawable_oneFourPlan` and its fellows: the numbers draw the plans.
-/

open Set RibbonGraphB

noncomputable section

namespace DefectTQFT.MoveBall

namespace PatternPlan

variable (plan : PatternPlan)

/-- **Turns with given ratios and amounts**, at the ports of the free spots. -/
def endTurns (ratio : Bool → ℝ) (slope : Bool → Fin 3 → ℝ) : EndTurns where
  ratio := ratio
  root top n :=
    1 / 2 + ratio top * (1 / 2 + planForm (plan.endDir top) (freeSpot top n - (4 / 5, 0)) / 32)
  slope := slope

variable {plan} {S : Fin 5 → Fin 4 → Fin 4} (ht : plan.IsTurning)

/-- The port of a free spot. -/
theorem endPort_eq (top : Bool) (n : Fin 3) : (bands ht).endPort top n =
    1 / 2 + planForm (plan.endDir top) (freeSpot top n - (4 / 5, 0)) / 32 := by
  rw [Bands.endPort, Bands.port, Bands.along, dirAt_end]
  rfl

/-- The ends of a column with such turns fit a plan by its numbers. -/
theorem HasSlots.isEndTurned {P : Finset (Fin 5)} {spotOf : Fin 5 → Fin 5 → Bool × Fin 3}
    {ratio : Bool → ℝ} {slope : Bool → Fin 3 → ℝ} (h : plan.HasSlots S)
    (hinj : ∀ top, Function.Injective
      fun n => planForm (plan.endDir top) (freeSpot top n - (4 / 5, 0)))
    (hmem : ∀ top n,
      planForm (plan.endDir top) (freeSpot top n - (4 / 5, 0)) ∈ Ioo (-16 : ℝ) 16)
    (hratio : ∀ top, ratio top ≠ 0)
    (hforward : ∀ k j top n, shadowMiddle (plan.places.symm k) (S k j) = freeSpot top n →
      0 ≤ planTurn (plan.endDir top) (plan.faceSpread k j) / 256 +
        ratio top * (planForm (plan.endDir top) (plan.faceSpread k j) / 32))
    (hturned : ∀ k j, ¬(k ∈ P ↔ k.succAbove j ∈ P) →
      0 < planTurn (plan.endDir (spotOf k (k.succAbove j)).1) (plan.faceSpread k j) / 256 +
          ratio (spotOf k (k.succAbove j)).1 *
            (planForm (plan.endDir (spotOf k (k.succAbove j)).1) (plan.faceSpread k j) / 32) ∧
        slope (spotOf k (k.succAbove j)).1 (spotOf k (k.succAbove j)).2 *
            (planTurn (plan.endDir (spotOf k (k.succAbove j)).1) (plan.faceSpread k j) / 256 +
              ratio (spotOf k (k.succAbove j)).1 *
                (planForm (plan.endDir (spotOf k (k.succAbove j)).1) (plan.faceSpread k j) / 32)) =
          -(planForm (plan.endDir (spotOf k (k.succAbove j)).1) (plan.faceSpread k j) / 32)) :
    plan.IsEndTurned P spotOf ht (plan.endTurns ratio slope) where
  port_injective top n n' e := by
    rw [endPort_eq, endPort_eq] at e
    exact hinj top (show planForm _ _ = planForm _ _ by linarith)
  port_mem top n := by
    rw [endPort_eq]
    obtain ⟨h₀, h₁⟩ := hmem top n
    constructor <;> linarith
  ratio_ne := hratio
  root_eq top n := by
    rw [endPort_eq]
    rfl
  forward k j top n hs := hforward k j top n ((h.faceSpot_eq k j).symm.trans hs)
  turned := hturned

/-- Moderate numbers, checked at the positions. -/
theorem isModerate_of_positions
    (hdir : ∀ l, (plan.across l).1 ^ 2 + (plan.across l).2 ^ 2 ≤ 29)
    (hlean : ∀ l, |planForm (plan.across l) (plan.upSpread l) / plan.couponRate l| ≤ 500)
    (hslant : ∀ l, |planTurn (plan.across l) (plan.squareSpread l) /
      (8 * planForm (plan.across l) (plan.squareSpread l))| ≤ 3 / 10)
    (hdepth : ∀ l,
      |planTurn (plan.across l) (plan.upSpread l) / (256 * plan.couponRate l)| ≤ 20) :
    plan.IsModerate ht :=
  ⟨fun b => hdir (bandPos b), fun b => hlean (bandPos b), fun b => hslant (bandPos b),
    fun b => hdepth (bandPos b)⟩

end PatternPlan

/-! ### The spots -/

/-- The spots of the faces between the sides of `{1, 4}`. -/
def oneFourSpots : Fin 5 → Fin 5 → Bool × Fin 3 :=
  ![![(false, 0), (true, 2), (false, 0), (false, 0), (false, 2)],
    ![(true, 2), (false, 0), (false, 0), (true, 0), (false, 0)],
    ![(false, 0), (false, 0), (false, 0), (false, 0), (false, 1)],
    ![(false, 0), (true, 0), (false, 0), (false, 0), (true, 1)],
    ![(false, 2), (false, 0), (false, 1), (true, 1), (false, 0)]]

/-- The turns at the ends of the column of `{1, 4}`. -/
def oneFourTurns : EndTurns :=
  oneFourPlan.endTurns (fun _ => -1 / 20) fun top =>
    bif top then ![40 / 37, 280 / 9, -760 / 47] else ![-40 / 13, 40 / 17, -120 / 49]

theorem signed_oneFourPlan (i : Bool) : ∀ k ∈ sideSet {1, 4} i,
    0 < oneFourPlan.couponRate (oneFourPlan.places.symm k) *
      (if cellSign false i k then (1 : ℝ) else -1) := by
  intro k hk
  cases i <;> fin_cases k <;> revert hk <;>
    simp [oneFourPlan, sideSet, cellSign] <;> norm_num

theorem isReaching_oneFourPlan : oneFourPlan.IsReaching {1, 4} oneFourSpots := by
  have h := hasSlots_oneFourPlan
  refine ⟨by decide, by decide, by decide, fun k j ho => ?_, fun k j hi => ?_⟩
  · rw [h.faceSpot_eq, h.faceSlot_eq, faceLevel_eq_table]
    fin_cases k <;> fin_cases j <;> first
      | exact absurd (by decide) ho
      | (simp [oneFourPlan, oneFourSlots, oneFourSpots, shadowMiddle, shadowLevel, freeSpot,
          DualModel.isUpper, Bands.endHeight, Fin.succAbove])
  · rw [h.faceSlot_eq, faceLevel_eq_table]
    fin_cases k <;> fin_cases j <;> first
      | exact absurd hi (by decide)
      | (simp [oneFourPlan, oneFourSlots, shadowLevel]; norm_num)

set_option maxHeartbeats 2000000 in
theorem isEndTurned_oneFourPlan :
    oneFourPlan.IsEndTurned {1, 4} oneFourSpots isTurning_oneFourPlan oneFourTurns := by
  refine hasSlots_oneFourPlan.isEndTurned _ (fun top a b e => ?_) (fun top n => ?_)
    (fun top => by norm_num) (fun k j top n e => ?_) fun k j ho => ?_
  · cases top <;> fin_cases a <;> fin_cases b <;> revert e <;>
      simp [oneFourPlan, PatternPlan.endDir, bandPos, freeSpot, planForm] <;> norm_num
  · cases top <;> fin_cases n <;>
      simp [oneFourPlan, PatternPlan.endDir, bandPos, freeSpot, planForm] <;> norm_num
  · rw [faceSpread_oneFourPlan]
    fin_cases k <;> fin_cases j <;> cases top <;> fin_cases n <;> revert e <;> first
      | (simp [oneFourPlan, oneFourSlots, shadowMiddle, freeSpot]; done)
      | (simp [oneFourPlan, oneFourSlots, oneFourSpread, shadowMiddle, freeSpot,
          PatternPlan.endDir, bandPos, planForm, planTurn]; norm_num)
  · rw [faceSpread_oneFourPlan]
    fin_cases k <;> fin_cases j <;> first
      | exact absurd (by decide) ho
      | (simp [oneFourPlan, oneFourSpread, oneFourSpots, PatternPlan.endDir, bandPos, planForm,
          planTurn, Fin.succAbove]; norm_num)

theorem isModerate_oneFourPlan : oneFourPlan.IsModerate isTurning_oneFourPlan := by
  refine PatternPlan.isModerate_of_positions _
    (fun l => by fin_cases l <;> simp [oneFourPlan] <;> norm_num) (fun l => ?_) (fun l => ?_)
    fun l => ?_
  all_goals
    simp only [PatternPlan.upSpread, PatternPlan.squareSpread, PatternPlan.cellSpread_eq,
      hasSlots_oneFourPlan.faceShift_eq, Equiv.symm_apply_apply]
    fin_cases l <;> simp [oneFourPlan, oneFourSlots, planForm, planTurn, shadowMiddle,
      quadMiddle, abs_le] <;> norm_num

/-- The spots of the faces between the sides of `{0, 1}`. -/
def zeroOneSpots : Fin 5 → Fin 5 → Bool × Fin 3 :=
  ![![(false, 0), (false, 0), (false, 2), (false, 1), (true, 1)],
    ![(false, 0), (false, 0), (true, 2), (false, 0), (true, 0)],
    ![(false, 2), (true, 2), (false, 0), (false, 0), (false, 0)],
    ![(false, 1), (false, 0), (false, 0), (false, 0), (false, 0)],
    ![(true, 1), (true, 0), (false, 0), (false, 0), (false, 0)]]

/-- The turns at the ends of the column of `{0, 1}`. -/
def zeroOneTurns : EndTurns :=
  zeroOnePlan.endTurns (fun _ => -1 / 20) fun top =>
    bif top then ![640 / 217, -640 / 33, -320 / 79] else ![130 / 29, -270 / 29, -270 / 29]

theorem signed_zeroOnePlan (i : Bool) : ∀ k ∈ sideSet {0, 1} i,
    0 < zeroOnePlan.couponRate (zeroOnePlan.places.symm k) *
      (if cellSign true i k then (1 : ℝ) else -1) := by
  intro k hk
  cases i <;> fin_cases k <;> revert hk <;>
    simp [zeroOnePlan, sideSet, cellSign] <;> norm_num

theorem isReaching_zeroOnePlan : zeroOnePlan.IsReaching {0, 1} zeroOneSpots := by
  have h := hasSlots_zeroOnePlan
  refine ⟨by decide, by decide, by decide, fun k j ho => ?_, fun k j hi => ?_⟩
  · rw [h.faceSpot_eq, h.faceSlot_eq, faceLevel_eq_table]
    fin_cases k <;> fin_cases j <;> first
      | exact absurd (by decide) ho
      | (simp [zeroOnePlan, zeroOneSlots, zeroOneSpots, shadowMiddle, shadowLevel, freeSpot,
          DualModel.isUpper, Bands.endHeight, Fin.succAbove])
  · rw [h.faceSlot_eq, faceLevel_eq_table]
    fin_cases k <;> fin_cases j <;> first
      | exact absurd hi (by decide)
      | (simp [zeroOnePlan, zeroOneSlots, shadowLevel]; norm_num)

set_option maxHeartbeats 2000000 in
theorem isEndTurned_zeroOnePlan :
    zeroOnePlan.IsEndTurned {0, 1} zeroOneSpots isTurning_zeroOnePlan zeroOneTurns := by
  refine hasSlots_zeroOnePlan.isEndTurned _ (fun top a b e => ?_) (fun top n => ?_)
    (fun top => by norm_num) (fun k j top n e => ?_) fun k j ho => ?_
  · cases top <;> fin_cases a <;> fin_cases b <;> revert e <;>
      simp [zeroOnePlan, PatternPlan.endDir, bandPos, freeSpot, planForm] <;> norm_num
  · cases top <;> fin_cases n <;>
      simp [zeroOnePlan, PatternPlan.endDir, bandPos, freeSpot, planForm] <;> norm_num
  · rw [faceSpread_zeroOnePlan]
    fin_cases k <;> fin_cases j <;> cases top <;> fin_cases n <;> revert e <;> first
      | (simp [zeroOnePlan, zeroOneSlots, shadowMiddle, freeSpot]; done)
      | (simp [zeroOnePlan, zeroOneSlots, zeroOneSpread, shadowMiddle, freeSpot,
          PatternPlan.endDir, bandPos, planForm, planTurn]; norm_num)
  · rw [faceSpread_zeroOnePlan]
    fin_cases k <;> fin_cases j <;> first
      | exact absurd (by decide) ho
      | (simp [zeroOnePlan, zeroOneSpread, zeroOneSpots, PatternPlan.endDir, bandPos, planForm,
          planTurn, Fin.succAbove]; norm_num)

theorem isModerate_zeroOnePlan : zeroOnePlan.IsModerate isTurning_zeroOnePlan := by
  refine PatternPlan.isModerate_of_positions _
    (fun l => by fin_cases l <;> simp [zeroOnePlan] <;> norm_num) (fun l => ?_) (fun l => ?_)
    fun l => ?_
  all_goals
    simp only [PatternPlan.upSpread, PatternPlan.squareSpread, PatternPlan.cellSpread_eq,
      hasSlots_zeroOnePlan.faceShift_eq, Equiv.symm_apply_apply]
    fin_cases l <;> simp [zeroOnePlan, zeroOneSlots, planForm, planTurn, shadowMiddle,
      quadMiddle, abs_le] <;> norm_num

/-- The spots of the faces between the sides of `{3, 4}`. -/
def threeFourSpots : Fin 5 → Fin 5 → Bool × Fin 3 :=
  ![![(false, 0), (false, 0), (false, 0), (false, 1), (false, 0)],
    ![(false, 0), (false, 0), (false, 0), (true, 1), (true, 0)],
    ![(false, 0), (false, 0), (false, 0), (false, 2), (true, 2)],
    ![(false, 1), (true, 1), (false, 2), (false, 0), (false, 0)],
    ![(false, 0), (true, 0), (true, 2), (false, 0), (false, 0)]]

/-- The turns at the ends of the column of `{3, 4}`. -/
def threeFourTurns : EndTurns :=
  threeFourPlan.endTurns (fun _ => -1 / 20) fun top =>
    bif top then ![140 / 17, -20 / 9, 140 / 17] else ![8, -120 / 49, 120 / 31]

theorem signed_threeFourPlan (i : Bool) : ∀ k ∈ sideSet {3, 4} i,
    0 < threeFourPlan.couponRate (threeFourPlan.places.symm k) *
      (if cellSign true i k then (1 : ℝ) else -1) := by
  intro k hk
  cases i <;> fin_cases k <;> revert hk <;>
    simp [threeFourPlan, sideSet, cellSign] <;> norm_num

theorem isReaching_threeFourPlan : threeFourPlan.IsReaching {3, 4} threeFourSpots := by
  have h := hasSlots_threeFourPlan
  refine ⟨by decide, by decide, by decide, fun k j ho => ?_, fun k j hi => ?_⟩
  · rw [h.faceSpot_eq, h.faceSlot_eq, faceLevel_eq_table]
    fin_cases k <;> fin_cases j <;> first
      | exact absurd (by decide) ho
      | (simp [threeFourPlan, threeFourSlots, threeFourSpots, shadowMiddle, shadowLevel, freeSpot,
          DualModel.isUpper, Bands.endHeight, Fin.succAbove])
  · rw [h.faceSlot_eq, faceLevel_eq_table]
    fin_cases k <;> fin_cases j <;> first
      | exact absurd hi (by decide)
      | (simp [threeFourPlan, threeFourSlots, shadowLevel]; norm_num)

set_option maxHeartbeats 2000000 in
theorem isEndTurned_threeFourPlan :
    threeFourPlan.IsEndTurned {3, 4} threeFourSpots isTurning_threeFourPlan threeFourTurns := by
  refine hasSlots_threeFourPlan.isEndTurned _ (fun top a b e => ?_) (fun top n => ?_)
    (fun top => by norm_num) (fun k j top n e => ?_) fun k j ho => ?_
  · cases top <;> fin_cases a <;> fin_cases b <;> revert e <;>
      simp [threeFourPlan, PatternPlan.endDir, bandPos, freeSpot, planForm] <;> norm_num
  · cases top <;> fin_cases n <;>
      simp [threeFourPlan, PatternPlan.endDir, bandPos, freeSpot, planForm] <;> norm_num
  · rw [faceSpread_threeFourPlan]
    fin_cases k <;> fin_cases j <;> cases top <;> fin_cases n <;> revert e <;> first
      | (simp [threeFourPlan, threeFourSlots, shadowMiddle, freeSpot]; done)
      | (simp [threeFourPlan, threeFourSlots, threeFourSpread, shadowMiddle, freeSpot,
          PatternPlan.endDir, bandPos, planForm, planTurn]; norm_num)
  · rw [faceSpread_threeFourPlan]
    fin_cases k <;> fin_cases j <;> first
      | exact absurd (by decide) ho
      | (simp [threeFourPlan, threeFourSpread, threeFourSpots, PatternPlan.endDir, bandPos,
          planForm, planTurn, Fin.succAbove]; norm_num)

theorem isModerate_threeFourPlan : threeFourPlan.IsModerate isTurning_threeFourPlan := by
  refine PatternPlan.isModerate_of_positions _
    (fun l => by fin_cases l <;> simp [threeFourPlan] <;> norm_num) (fun l => ?_) (fun l => ?_)
    fun l => ?_
  all_goals
    simp only [PatternPlan.upSpread, PatternPlan.squareSpread, PatternPlan.cellSpread_eq,
      hasSlots_threeFourPlan.faceShift_eq, Equiv.symm_apply_apply]
    fin_cases l <;> simp [threeFourPlan, threeFourSlots, planForm, planTurn, shadowMiddle,
      quadMiddle, abs_le] <;> norm_num

/-- **The numbers of `{1, 4}` draw it.** -/
theorem isDrawable_oneFourPlan :
    oneFourPlan.IsDrawable {1, 4} oneFourSpots false isTurning_oneFourPlan oneFourTurns where
  coreTilt := isCoreTilt_oneFourPlan
  steep := isSteep_oneFourPlan
  signed := signed_oneFourPlan
  viewed := isViewed_oneFourPlan
  reaching := isReaching_oneFourPlan
  turned := isEndTurned_oneFourPlan
  moderate := isModerate_oneFourPlan

/-- **The numbers of `{0, 1}` draw it.** -/
theorem isDrawable_zeroOnePlan :
    zeroOnePlan.IsDrawable {0, 1} zeroOneSpots true isTurning_zeroOnePlan zeroOneTurns where
  coreTilt := isCoreTilt_zeroOnePlan
  steep := isSteep_zeroOnePlan
  signed := signed_zeroOnePlan
  viewed := isViewed_zeroOnePlan
  reaching := isReaching_zeroOnePlan
  turned := isEndTurned_zeroOnePlan
  moderate := isModerate_zeroOnePlan

/-- **The numbers of `{3, 4}` draw it.** -/
theorem isDrawable_threeFourPlan :
    threeFourPlan.IsDrawable {3, 4} threeFourSpots true isTurning_threeFourPlan threeFourTurns where
  coreTilt := isCoreTilt_threeFourPlan
  steep := isSteep_threeFourPlan
  signed := signed_threeFourPlan
  viewed := isViewed_threeFourPlan
  reaching := isReaching_threeFourPlan
  turned := isEndTurned_threeFourPlan
  moderate := isModerate_threeFourPlan

end DefectTQFT.MoveBall

end
