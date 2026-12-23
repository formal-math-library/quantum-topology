/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.LegFraming
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.LegHeight
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.PlanShape

/-!
# The framings of a plan, seen in its column

Three families of sign conditions on the numbers of a plan make the framings of all legs of its
cells face the viewer weakly in the column: one at each coupon, one along each segment and one on
each vertical, for the directions of neighbouring bands.  Where the turns at an end act, the
verticals must moreover be framed towards the preserved form of that end.

## Main definitions

* `DefectTQFT.MoveBall.PatternPlan.IsViewed`: the conditions.
* `DefectTQFT.MoveBall.PatternPlan.TurnsForward`: the condition on the turns at the ends.

## Main results

* `DefectTQFT.MoveBall.PatternPlan.facesViewer_leg`: every point of every leg.
* `DefectTQFT.MoveBall.PatternPlan.cellSew_tangents`: a sewn face at its middle.
* `DefectTQFT.MoveBall.PatternPlan.facesViewer_sew`: the middles of the sewn faces.
-/

open Set Filter RibbonGraphB
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.MoveBall

open DualModel (bary leg legFraming)
open TetraSystem (inward)

/-- Adding a multiple of the velocity to a framing does not matter. -/
theorem FacesViewer.add_smul {v n : ℝ × ℝ × ℝ} (h : FacesViewer v n) (e : ℝ) :
    FacesViewer v (n + e • v) := fun him => by
  simp only [FacesViewer, FRS.re_depthCoord, FRS.im_depthCoord, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h him ⊢
  calc (0 : ℝ) < _ := h (by linear_combination him)
    _ = _ := by ring

theorem planForm_div (g : ℝ × ℝ) (c : ℝ) (v : ℝ × ℝ) :
    planForm (g.1 / c, g.2 / c) v = planForm g v / c := by
  simp only [planForm]
  ring

namespace PatternPlan

variable (plan : PatternPlan) (k : Fin 5) (j : Fin 4)

/-- The plane part of the framing of a leg at its face. -/
def faceSpread : ℝ × ℝ :=
  cellSpread plan.places k (faceFraming j)

/-- The part from left to right of velocity and framing, two hundredfold, where the shift towards
the face is complete. -/
def pushedSide : ℝ :=
  -rise (quadSlope (plan.places.symm k)) (faceSlot plan.places k j) *
    planForm (plan.across (plan.places.symm k)) (plan.faceSpread k j)

/-- The same where there is no shift, as the slope `σ` of the saturated tilt varies. -/
def slopedSide (σ : ℝ) : ℝ :=
  (leg (faceSlot plan.places k j) 1).2.2 *
      planForm (plan.across (plan.places.symm k)) (plan.faceSpread k j) -
    (reslot plan.places k (faceFraming j)).2.2 *
      planForm (plan.across (plan.places.symm k)) (plan.faceShift k j) +
  200 * σ *
    (planForm (plan.tilt (plan.places.symm k)) (plan.faceShift k j) *
        planForm (plan.across (plan.places.symm k)) (plan.faceSpread k j) -
      planForm (plan.tilt (plan.places.symm k)) (plan.faceSpread k j) *
        planForm (plan.across (plan.places.symm k)) (plan.faceShift k j))

/-- **The framings of a plan face the viewer**: at each coupon, along each segment, or else never
level with it, and on each vertical for the directions of any two neighbouring bands. -/
structure IsViewed : Prop where
  coupon : ∀ k, 0 < ((cellSpread plan.places k (1, 0, 0)).1 *
        (cellSpread plan.places k (0, 1, 0)).2 -
      (cellSpread plan.places k (1, 0, 0)).2 * (cellSpread plan.places k (0, 1, 0)).1) *
    (planForm (plan.across (plan.places.symm k)) (cellSpread plan.places k (1, 0, 0)) +
      planForm (plan.across (plan.places.symm k)) (cellSpread plan.places k (0, 1, 0)))
  segment : ∀ k j,
    0 < ((plan.faceSpread k j).1 * (plan.faceShift k j).2 -
          (plan.faceSpread k j).2 * (plan.faceShift k j).1) *
        planForm (plan.across (plan.places.symm k)) (plan.faceShift k j) ∨
      (0 < plan.pushedSide k j * (2 * plan.slopedSide k j 0 - plan.pushedSide k j) ∧
        0 < plan.pushedSide k j * (2 * plan.slopedSide k j 1 - plan.pushedSide k j))
  vertical : ∀ k j (q : Fin 4),
    0 < planForm (plan.across (bandPos q.castSucc)) (plan.faceSpread k j) *
        planForm (plan.across (bandPos q.succ)) (plan.faceSpread k j) ∨
      (0 < planTurn (plan.across (bandPos q.castSucc)) (plan.faceSpread k j) ∧
        0 < planTurn (plan.across (bandPos q.succ)) (plan.faceSpread k j))

/-- The middle of the shadow of a face. -/
def faceSpot : ℝ × ℝ :=
  place (plan.places.symm k) 0 + plan.faceShift k j

/-- **The turns at the ends suit the verticals there**: each is framed not behind the form that
the turns of its end preserve. -/
def TurnsForward (E : EndTurns) : Prop :=
  ∀ k j top i, plan.faceSpot k j = freeSpot top i →
    0 ≤ planTurn (plan.across (bandPos (bif top then 4 else 0))) (plan.faceSpread k j) / 256 +
      E.ratio top *
        (planForm (plan.across (bandPos (bif top then 4 else 0))) (plan.faceSpread k j) / 32)

variable {plan} {k} {j} (ht : plan.IsTurning) (E : EndTurns)

theorem dirAt_end (top : Bool) : (bands ht).dirAt (Bands.endHeight top) =
    plan.across (bandPos (bif top then 4 else 0)) := by
  cases top
  · rw [(bands ht).dirAt_of_mem (k := 0) (by simp) fun i _ => by
      fin_cases i <;> norm_num [gapLow, Bands.endHeight]]
    rfl
  · rw [(bands ht).dirAt_of_mem (k := 4) (fun i _ => by
      fin_cases i <;> norm_num [gapHigh, Bands.endHeight]) fun i hi => by
      fin_cases i <;> simp at hi]
    rfl

/-- The plane framing of a face is not zero. -/
theorem faceSpread_ne_zero (hv : plan.IsViewed) (k : Fin 5) (j : Fin 4) :
    plan.faceSpread k j ≠ 0 := fun h => by
  rcases hv.vertical k j 0 with h' | h' <;> simp [h, planForm, planTurn] at h'

/-- A vertical over the middle of a face, framed there as the face. -/
theorem facesViewer_over_face (hv : plan.IsViewed) (hE : plan.TurnsForward E)
    (hr : ∀ top, Function.Injective ((bands ht).endPort top)) {x v n : ℝ × ℝ × ℝ} {b : ℝ}
    (hx : (x.1, x.2.1) = plan.faceSpot k j) (h₁ : v.1 = 0) (h₂ : v.2.1 = 0) (h₃ : v.2.2 ≠ 0)
    (hb : 0 < b) (hn : (n.1, n.2.1) = b • plan.faceSpread k j)
    (hend : x.2.2 ∉ Ioo (43 / 100 : ℝ) (357 / 100) → ∃ top i,
      plan.faceSpot k j = freeSpot top i ∧
        bif top then 357 / 100 ≤ x.2.2 else x.2.2 ≤ 43 / 100) :
    FacesViewer (fderiv ℝ ((bands ht).shape.turnedRead E) x v)
      (fderiv ℝ ((bands ht).shape.turnedRead E) x n) := by
  set ν := plan.faceSpread k j with hν
  have hne : (n.1, n.2.1) ≠ 0 := by
    rw [hn]; exact smul_ne_zero hb.ne' (faceSpread_ne_zero hv k j)
  by_cases hz : x.2.2 ∈ Ioo (43 / 100 : ℝ) (357 / 100)
  · rw [((bands ht).turnedRead_eventuallyEq E (x := x)
      ⟨by linarith [hz.1], by linarith [hz.2]⟩).fderiv_eq]
    refine (bands ht).shape.facesViewer_vertical h₁ h₂ h₃ fun h₀ => ?_
    obtain ⟨q, t, ⟨t₀, t₁⟩, he⟩ := (bands ht).exists_dirAt_eq x.2.2
    set P := plan.across (bandPos q.castSucc)
    set Q := plan.across (bandPos q.succ)
    have he' : (bands ht).dirAt x.2.2 = (1 - t) • P + t • Q := he
    simp only [Bands.shape] at h₀ ⊢
    rw [hn, planForm_div, div_eq_zero_iff, planForm_smul, mul_eq_zero] at h₀
    have hzero : (1 - t) * planForm P ν + t * planForm Q ν = 0 := by
      have := (h₀.resolve_right (by norm_num)).resolve_left hb.ne'
      rw [he'] at this
      simp only [planForm, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] at this ⊢
      linear_combination this
    have hpos : 0 < (1 - t) * planTurn P ν + t * planTurn Q ν := by
      rcases hv.vertical k j q with h | ⟨hP, hQ⟩
      · exfalso
        have h' : 0 < (1 - t) * (planForm P ν * planForm P ν) +
            t * (planForm P ν * planForm Q ν) := by
          rcases t₁.lt_or_eq with ht | rfl
          · exact add_pos_of_pos_of_nonneg
              (mul_pos (by linarith) (mul_self_pos.2 (left_ne_zero_of_mul h.ne')))
              (mul_nonneg t₀ h.le)
          · simpa using h
        have : planForm P ν * ((1 - t) * planForm P ν + t * planForm Q ν) = 0 := by
          rw [hzero, mul_zero]
        linarith
      · rcases t₁.lt_or_eq with ht | rfl
        · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) hP) (mul_nonneg t₀ hQ.le)
        · simpa using hQ
    simp only [Prod.ext_iff] at hn
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hn
    rw [he', hn.1, hn.2]
    calc (0 : ℝ) < b / 32 * ((1 - t) * planTurn P ν + t * planTurn Q ν) :=
          mul_pos (by linarith) hpos
      _ = _ := by
        simp only [planTurn, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
  · obtain ⟨top, i, hB, hside⟩ := hend hz
    refine (bands ht).shape.facesViewer_turnedRead_vertical E h₁ h₂ h₃ hne ?_
    have hxe : x = (((bands ht).spot top i).1, ((bands ht).spot top i).2, x.2.2) := by
      have e : (x.1, x.2.1) = (bands ht).spot top i := hx.trans hB
      rw [← e]
    have hd := (bands ht).shape.fderiv_read_plane (x := x) (n.1, n.2.1)
    have hlevel := congrArg Prod.fst
      ((bands ht).fderiv_read_end (hr top) i hside (n.1, n.2.1))
    rw [← hxe, hd] at hlevel
    dsimp only at hlevel
    have hacross : (bands ht).dirAt x.2.2 = plan.across (bandPos (bif top then 4 else 0)) := by
      rw [((bands ht).end_eq top hside).1, dirAt_end]
    have hratio : E.ratioAt ((bands ht).shape.level x.2.2) = E.ratio top := by
      have hm := (bands ht).shape.strictMono_level.monotone
      cases top
      · have h : columnLevel x.2.2 ≤ 1 / 3 := (hm hside).trans (by
          show columnLevel _ ≤ _
          rw [columnLevel_of_mem ⟨by norm_num, by norm_num⟩]; norm_num)
        simp only [EndTurns.ratioAt]
        rw [Real.smoothTransition.zero_of_nonpos (by
          show 3 * columnLevel x.2.2 - 1 ≤ 0
          linarith)]
        ring
      · have h : 2 / 3 ≤ columnLevel x.2.2 := le_trans (by
          show _ ≤ columnLevel (357 / 100)
          rw [columnLevel_of_mem ⟨by norm_num, by norm_num⟩]; norm_num) (hm hside)
        simp only [EndTurns.ratioAt]
        rw [Real.smoothTransition.one_of_one_le (by
          show 1 ≤ 3 * columnLevel x.2.2 - 1
          linarith)]
        ring
    rw [hratio, mul_add, ← add_assoc, hlevel]
    simp only [Bands.aside, Bands.shape, dirAt_end, hacross, planForm_div]
    rw [hn, planForm_smul]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.ext_iff] at hn
    rw [hn.1, hn.2]
    have := mul_nonneg hb.le (hE k j top i hB)
    rw [← hν] at this
    simp only [planTurn] at this
    linarith

/-- **A coupon and its legs up to their segments.** -/
theorem facesViewer_core_leg (hv : plan.IsViewed) (hc : plan.IsCoreTilt) (hs : plan.IsSlow)
    {u : ℝ} (hu : u ∈ Ico (0 : ℝ) (15 / 17)) :
    FacesViewer (fderiv ℝ ((bands ht).shape.turnedRead E ∘ plan.cellSpace k) (leg j u)
        (deriv (leg j) u))
      (fderiv ℝ ((bands ht).shape.turnedRead E ∘ plan.cellSpace k) (leg j u)
        (legFraming j u)) := by
  have hu₁ : u ∈ Ico (0 : ℝ) 1 := ⟨hu.1, by linarith [hu.2]⟩
  have hz : |(plan.cellSpace k (leg j u)).2.2 - middleLevel (plan.places.symm k)| ≤ 1 / 160 := by
    show |plan.legZ k j u - _| ≤ _
    rw [legZ_core hc hs hu, add_sub_cancel_left, abs_div, abs_mul, DualModel.abs_height hu.1,
      abs_of_pos (by norm_num : (0 : ℝ) < 50), div_le_iff₀ (by norm_num)]
    nlinarith [hs (plan.places.symm k), abs_nonneg (plan.couponRate (plan.places.symm k)), hu.2]
  obtain ⟨z₀, z₁⟩ := abs_le.1 hz
  have hm : 1 / 2 ≤ middleLevel (plan.places.symm k) ∧
      middleLevel (plan.places.symm k) ≤ 7 / 2 := by
    generalize plan.places.symm k = l
    constructor <;> fin_cases l <;> norm_num [middleLevel]
  rw [fderiv_comp _ (((bands ht).shape.isPositiveMap_turnedRead E).contDiffOn.contDiffAt
      univ_mem |>.differentiableAt (by simp))
    (differentiableAt_cellSpace (Or.inr (mem_iUnion.2 ⟨j, u, hu₁, rfl⟩)))]
  simp only [ContinuousLinearMap.comp_apply]
  rw [((bands ht).turnedRead_eventuallyEq E (x := plan.cellSpace k (leg j u))
      ⟨by linarith [hm.1], by linarith [hm.2]⟩).fderiv_eq]
  have hd := fun w => plan.fderiv_cellSpace_core k hc hs
    (DualModel.leg_mem_openTetrahedron j hu₁) (radiusSq_leg_lt hu) w
  refine (bands ht).shape.facesViewer_core plan.places k (c := 1 / 50) (by norm_num)
    (r := plan.couponRate (plan.places.symm k) / 50) (div_ne_zero (ht.rate_ne _) (by norm_num)) j
    (u := u) ⟨hu.1, hu₁.2.le⟩ ⟨?_, ?_⟩ ⟨?_, ?_⟩ (Or.inr ?_)
  rotate_right
  · have hacross : (bands ht).dirAt (plan.cellSpace k (leg j u)).2.2 =
        plan.across (plan.places.symm k) := by
      rw [(bands ht).dirAt_band (k := bandPos.symm (plan.places.symm k))
        (by rw [bandHeight_symm]; linarith)]
      simp [bands]
    simp only [Bands.shape, hacross, planForm_div, ← add_div, ← mul_div_assoc]
    exact div_pos (hv.coupon k) (by norm_num)
  all_goals rw [hd]
  all_goals simp only [Prod.smul_def, smul_eq_mul]
  all_goals first
    | ring1
    | exact Prod.ext (by ring1) (by ring1)

/-- **The segment and the vertical of a leg.** -/
theorem facesViewer_ray_leg (hv : plan.IsViewed) (hE : plan.TurnsForward E)
    (hr : ∀ top, Function.Injective ((bands ht).endPort top)) {u : ℝ}
    (hu : u ∈ Ico (15 / 17 : ℝ) 1)
    (hend : plan.legZ k j u ∉ Ioo (43 / 100 : ℝ) (357 / 100) → ∃ top i,
      plan.faceSpot k j = freeSpot top i ∧
        bif top then 357 / 100 ≤ plan.legZ k j u else plan.legZ k j u ≤ 43 / 100) :
    FacesViewer (fderiv ℝ ((bands ht).shape.turnedRead E ∘ plan.cellSpace k) (leg j u)
        (deriv (leg j) u))
      (fderiv ℝ ((bands ht).shape.turnedRead E ∘ plan.cellSpace k) (leg j u)
        (legFraming j u)) := by
  have hu₁ : u ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hu.1], hu.2⟩
  rw [fderiv_comp _ (((bands ht).shape.isPositiveMap_turnedRead E).contDiffOn.contDiffAt
      univ_mem |>.differentiableAt (by simp))
    (differentiableAt_cellSpace (Or.inr (mem_iUnion.2 ⟨j, u, hu₁, rfl⟩)))]
  simp only [ContinuousLinearMap.comp_apply]
  obtain ⟨a, ha, b, hb, e, hvel, hfr⟩ := plan.exists_leg_tangents k j hu
  rw [hvel, hfr, map_smul, map_add, map_smul, map_smul]
  set x := plan.cellSpace k (leg j u) with hx
  set c := squeezedShare ((3 + 17 * u) / 20) with hcdef
  have hc : c ∈ Ioo (0 : ℝ) 1 := shareAt_mem hu₁
  set V := plan.rayVelocity k j c with hV
  set N := plan.sheetVector k j c (faceFraming j) with hN
  set L := fderiv ℝ ((bands ht).shape.turnedRead E) x
  suffices h : FacesViewer (L V) (L N) by
    have := (h.smul ha.ne' hb).add_smul (e / a)
    rwa [smul_smul, div_mul_cancel₀ e ha.ne'] at this
  have hcell : x = cellMap plan.tiltMap (plan.places.symm k)
      (c • leg (faceSlot plan.places k j) 1) := by
    rw [hx, DualModel.leg_eq_smul (by linarith [hu.1]), cellSpace_ray, hcdef, squeezedShare]
    ring_nf
  have hNp : (N.1, N.2.1) = plan.faceSpread k j :=
    plan.sheetVector_plane k j (Ioo_subset_Ico_self hc) (baryRate_faceFraming j)
  by_cases hband : c < 1 - band
  · set t := 1 - deriv push (1 - c) with ht'
    have hVp : (V.1, V.2.1) = t • plan.faceShift k j := plan.rayVelocity_plane k j hc
    have hVz := plan.rayVelocity_middle k j ⟨hc.1, hband⟩
    rw [← hV, ← ht'] at hVz
    have hz : |x.2.2 - middleLevel (plan.places.symm k)| ≤ 1 / 160 := by
      rw [hcell]
      exact abs_rayHeight_sub_le (Ioo_subset_Icc_self hc) (by linarith)
    obtain ⟨z₀, z₁⟩ := abs_le.1 hz
    have hm : 1 / 2 ≤ middleLevel (plan.places.symm k) ∧
        middleLevel (plan.places.symm k) ≤ 7 / 2 := by
      generalize plan.places.symm k = l
      constructor <;> fin_cases l <;> norm_num [middleLevel]
    have hacross : (bands ht).dirAt x.2.2 = plan.across (plan.places.symm k) := by
      rw [(bands ht).dirAt_band (k := bandPos.symm (plan.places.symm k))
        (by rw [bandHeight_symm]; linarith)]
      simp [bands]
    simp only [L]
    rw [((bands ht).turnedRead_eventuallyEq E (x := x)
      ⟨by linarith [hm.1], by linarith [hm.2]⟩).fderiv_eq]
    rcases hv.segment k j with hseg | ⟨hs₀, hs₁⟩
    · refine (bands ht).shape.facesViewer_segment ?_ hVp ?_
      · intro hV0
        have ht0 : t = 0 := by
          rw [hV0, Prod.fst_zero, Prod.snd_zero, Prod.fst_zero] at hVp
          refine (smul_eq_zero.1 hVp.symm).resolve_right fun hD => ?_
          simp [hD] at hseg
        rw [hV0, show deriv push (1 - c) = 1 by linarith, ht0] at hVz
        simp only [Prod.snd_zero, zero_mul, mul_zero, one_mul, zero_sub, zero_add] at hVz
        have hrise := outward_mul_rise (isSlope_quadSlope (plan.places.symm k))
          (faceSlot plan.places k j)
        rw [show rise (quadSlope (plan.places.symm k)) (faceSlot plan.places k j) = 0 by linarith,
          mul_zero] at hrise
        linarith
      · rw [show N.1 = (plan.faceSpread k j).1 from congrArg Prod.fst hNp,
          show N.2.1 = (plan.faceSpread k j).2 from congrArg Prod.snd hNp]
        simp only [Bands.shape, hacross, planForm_div, ← mul_div_assoc]
        exact div_pos hseg (by norm_num)
    · refine (bands ht).shape.facesViewer_read fun h₀ => ?_
      exfalso
      set σ := Real.saturationSlope tiltRange
        (rayShare c * planForm (plan.tilt (plan.places.symm k)) (plan.faceShift k j))
      obtain ⟨σ₀, σ₁⟩ := Real.smoothSaturation.slope_mem tiltRange
        (rayShare c * planForm (plan.tilt (plan.places.symm k)) (plan.faceShift k j))
      set p := deriv push (1 - c) with hp
      have hp₀ : (-1 : ℝ) ≤ p := le_trans (by norm_num) (deriv_push_ge _)
      have hp₁ : p ≤ 1 := deriv_push_le_one (by linarith [hc.2])
      have hNz := plan.sheetVector_middle k j ⟨hc.1.le, hband⟩ (baryRate_faceFraming j)
      rw [← hN, show Real.saturationSlope tiltRange
        (rayShare c * planForm (plan.tilt (plan.places.symm k)) (plan.faceShift k j)) = σ
          from rfl] at hNz
      simp only [Bands.shape, hacross, planForm_div, planeAcross, hVp, hNp] at h₀
      have hKA : (1 - p) * plan.slopedSide k j σ + p * plan.pushedSide k j = 0 := by
        simp only [planForm, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul, hVz, hNz, ht'] at h₀
        simp only [slopedSide, pushedSide, planForm, faceSpread]
        simp only [faceSpread] at h₀
        linear_combination 6400 * h₀
      have hK : plan.pushedSide k j ≠ 0 := left_ne_zero_of_mul hs₀.ne'
      have hσ : 0 < plan.pushedSide k j *
          (2 * plan.slopedSide k j σ - plan.pushedSide k j) := by
        have e : plan.slopedSide k j σ =
            (1 - σ) * plan.slopedSide k j 0 + σ * plan.slopedSide k j 1 := by
          simp only [slopedSide]
          ring
        rw [e]
        rcases σ₁.lt_or_eq with h | h
        · nlinarith [mul_pos (show (0 : ℝ) < 1 - σ by linarith) hs₀, mul_nonneg σ₀ hs₁.le]
        · change σ = 1 at h
          rw [h]
          linarith
      have := mul_self_pos.2 hK
      have e : (1 - p) / 2 * (plan.pushedSide k j *
            (2 * plan.slopedSide k j σ - plan.pushedSide k j)) +
          (1 + p) / 2 * (plan.pushedSide k j * plan.pushedSide k j) = 0 := by
        linear_combination plan.pushedSide k j * hKA
      rcases hp₁.lt_or_eq with h | h
      · nlinarith [mul_pos (show (0 : ℝ) < (1 - p) / 2 by linarith) hσ]
      · rw [h] at e
        linarith
  · rw [not_lt] at hband
    have hlow : 1 - shiftBound / 2 < c := by
      simp only [shiftBound, band] at hband ⊢
      linarith
    obtain ⟨h₁, h₂, h₃⟩ := plan.rayVelocity_end k j ⟨hlow, hc.2⟩
    refine facesViewer_over_face ht E hv hE hr (b := 1) ?_ h₁ h₂ (fun h => by
        rw [h, mul_zero] at h₃; exact lt_irrefl _ h₃)
      one_pos (by rw [one_smul, hNp]) hend
    rw [hcell, plan.cellMap_ray_end k j hlow.le hc.2.le]
    rfl

/-- **The framing of every leg of a plan faces the viewer in the column**, given that a vertical
leaves the middle heights only over a free spot of the end it is at. -/
theorem facesViewer_leg (hv : plan.IsViewed) (hc : plan.IsCoreTilt) (hs : plan.IsSlow)
    (hE : plan.TurnsForward E) (hr : ∀ top, Function.Injective ((bands ht).endPort top))
    {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1)
    (hend : plan.legZ k j u ∉ Ioo (43 / 100 : ℝ) (357 / 100) → ∃ top i,
      plan.faceSpot k j = freeSpot top i ∧
        bif top then 357 / 100 ≤ plan.legZ k j u else plan.legZ k j u ≤ 43 / 100) :
    FacesViewer (fderiv ℝ ((bands ht).shape.turnedRead E ∘ plan.cellSpace k) (leg j u)
        (deriv (leg j) u))
      (fderiv ℝ ((bands ht).shape.turnedRead E ∘ plan.cellSpace k) (leg j u)
        (legFraming j u)) := by
  rcases lt_or_ge u (15 / 17) with h | h
  exacts [facesViewer_core_leg ht E hv hc hs ⟨hu.1, h⟩,
    facesViewer_ray_leg ht E hv hE hr ⟨h, hu.2⟩ hend]

/-! ### The sewn faces -/

/-- The point of the plane under a point of a face is that of the linear map of the cell. -/
theorem commonPlace_eq_spot (k : Fin 5) (j : Fin 4) (u : ℝ) :
    commonPlace plan.places k j u 0 = plan.faceSpot k j + (2 * u) • plan.faceSpread k j := by
  set w := inward j u 0 0 with hw
  have hb : bary (reslot plan.places k w) (faceSlot plan.places k j) = 0 := by
    rw [bary_reslot, corner_faceSlot, hw, TetraSystem.bary_inward j (u, 0, 0),
      Fin.insertNth_apply_same]
    simp
  have he : w = leg j 1 + (2 * u) • faceFraming j := by
    have h := TetraSystem.inward_add_legFraming j (u := 1) (by norm_num) (2 * u)
    rw [DualModel.legFraming_eq (j := j) (t := 1) (by norm_num)] at h
    rw [hw, faceFraming, h]
    ring_nf
  have hp : facePlace (plan.places.symm k) (faceSlot plan.places k j) (reslot plan.places k w) =
      place (plan.places.symm k) (reslot plan.places k w) := by
    rw [place, Fin.sum_univ_succAbove _ (faceSlot plan.places k j), hb, zero_smul, zero_add,
      facePlace, hb]
    simp
  rw [← facePlace_reslot plan.places k (corner_faceSlot plan.places k j) u 0 0, ← hw, hp,
    place_reslot, he, cellSpread_add, cellSpread_smul, faceSpot, faceShift, faceSpread, add_assoc]

/-- **The middle of a sewn face of the squeezed cells**, with the derivatives across and along
it. -/
theorem cellSew_tangents {P : Finset (Fin 5)}
    (ho : ∀ m, plan.places m ∈ P ↔ layerSide m = false) {i : Bool} {l m : Fin 5}
    (hl : l ∈ sideSet P i) (hm : m ∈ sideSet P i) (h : m ≠ l) :
    let f := cellSew ((squeezedCells plan.isTilt_tiltMap ho).cell l)
      ((squeezedCells plan.isTilt_tiltMap ho).cell m)
      (TetraSystem.place l m) (TetraSystem.place m l)
    f 0 = ((plan.faceSpot l (TetraSystem.place l m)).1, (plan.faceSpot l (TetraSystem.place l m)).2,
        faceLevel (plan.places.symm l) (faceSlot plan.places l (TetraSystem.place l m))) ∧
      fderiv ℝ f 0 (0, 0, 1) =
        (0, 0, -faceRate (faceSlot plan.places l (TetraSystem.place l m))) ∧
      fderiv ℝ f 0 (1, 0, 0) = (2 * (plan.faceSpread l (TetraSystem.place l m)).1,
        2 * (plan.faceSpread l (TetraSystem.place l m)).2, 0) := by
  intro f
  set j := TetraSystem.place l m
  set J := faceSlot plan.places l j
  set L := faceLevel (plan.places.symm l) J
  have hτ := plan.isTilt_tiltMap
  have hev : ∀ᶠ w : ℝ × ℝ × ℝ in 𝓝 0, w.2.2 ≤ 0 → f w =
      ((commonPlace plan.places l j w.1 w.2.1).1, (commonPlace plan.places l j w.1 w.2.1).2,
        L + faceRate J * -w.2.2) := by
    have hneg : Continuous fun w : ℝ × ℝ × ℝ => (w.1, w.2.1, -w.2.2) := by fun_prop
    filter_upwards [(hneg.tendsto' 0 0 (by simp)).eventually
        (eventually_cellChart_face plan.places l
          ((patternCells plan.tiltMap (fun l => (hτ l).1.continuous) plan.places ho).cell l)
          (fun _ hw => cellChart_patternCell plan.tiltMap (fun l => (hτ l).1.continuous) plan.places
            l hw) (corner_faceSlot plan.places l j)),
      (hneg.tendsto' 0 0 (by simp)).eventually
        (eventually_cellChart_squeezedCells hτ ho l j)] with w a b hz
    simp only [f, cellSew, if_pos hz]
    rw [b]
    exact a (by simpa using hz)
  have hd : DifferentiableAt ℝ f 0 :=
    (sew_squeezedCells hτ ho hl hm h).1.self_of_nhds.differentiableAt (by simp)
  have hline : ∀ v : ℝ × ℝ × ℝ, HasDerivAt (fun t : ℝ => f (t • v)) (fderiv ℝ f 0 v) 0 :=
    fun v => hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
      (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const v) (by simp)
  have hto : ∀ v : ℝ × ℝ × ℝ, ∀ᶠ t : ℝ in 𝓝 0, (t • v).2.2 ≤ 0 → f (t • v) =
      ((commonPlace plan.places l j (t • v).1 (t • v).2.1).1,
        (commonPlace plan.places l j (t • v).1 (t • v).2.1).2, L + faceRate J * -(t • v).2.2) :=
    fun v => ((continuous_id.smul continuous_const).tendsto' (0 : ℝ) 0
      (zero_smul ℝ v)).eventually hev
  refine ⟨?_, ?_, ?_⟩
  · rw [hev.self_of_nhds le_rfl]
    simp [commonPlace_eq_spot]
  · refine (uniqueDiffWithinAt_Iic (0 : ℝ)).eq_deriv _ (hline (0, 0, 1)).hasDerivWithinAt ?_
    have hG : HasDerivAt (fun t : ℝ => (((plan.faceSpot l j).1, (plan.faceSpot l j).2,
        L + faceRate J * -t) : ℝ × ℝ × ℝ)) ((0 : ℝ), (0 : ℝ), -faceRate J) 0 :=
      (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk
        (by simpa using ((hasDerivAt_id (0 : ℝ)).neg.const_mul (faceRate J)).const_add L))
    refine hG.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds (hto (0, 0, 1)), self_mem_nhdsWithin] with t a ht
      rw [a (by simpa using ht)]
      simp [commonPlace_eq_spot]
    · rw [(hto (0, 0, 1)).self_of_nhds (by simp)]
      simp [commonPlace_eq_spot]
  · have hG : HasDerivAt (fun t : ℝ => (((plan.faceSpot l j).1 + 2 * t * (plan.faceSpread l j).1,
        (plan.faceSpot l j).2 + 2 * t * (plan.faceSpread l j).2, L) : ℝ × ℝ × ℝ))
        (2 * (plan.faceSpread l j).1, 2 * (plan.faceSpread l j).2, (0 : ℝ)) 0 := by
      have haff : ∀ c d : ℝ, HasDerivAt (fun t : ℝ => c + 2 * t * d) (2 * d) 0 := fun c d => by
        simpa using (((hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)).mul_const d).const_add c
      exact (haff _ _).prodMk ((haff _ _).prodMk (hasDerivAt_const _ _))
    refine (hline (1, 0, 0)).unique (hG.congr_of_eventuallyEq ((hto (1, 0, 0)).mono fun t a => ?_))
    dsimp only
    rw [a (by simp)]
    simp [commonPlace_eq_spot]

/-- **The middle of a sewn face faces the viewer in the column**, given that it leaves the middle
heights only over a free spot of the end it is at. -/
theorem facesViewer_sew (hv : plan.IsViewed) (hE : plan.TurnsForward E)
    (hr : ∀ top, Function.Injective ((bands ht).endPort top)) {P : Finset (Fin 5)}
    (ho : ∀ m, plan.places m ∈ P ↔ layerSide m = false) {i : Bool} {l m : Fin 5}
    (hl : l ∈ sideSet P i) (hm : m ∈ sideSet P i) (h : m ≠ l)
    (hend : faceLevel (plan.places.symm l) (faceSlot plan.places l (TetraSystem.place l m)) ∉
        Ioo (43 / 100 : ℝ) (357 / 100) → ∃ top i,
      plan.faceSpot l (TetraSystem.place l m) = freeSpot top i ∧
        bif top then 357 / 100 ≤
          faceLevel (plan.places.symm l) (faceSlot plan.places l (TetraSystem.place l m))
        else faceLevel (plan.places.symm l) (faceSlot plan.places l (TetraSystem.place l m)) ≤
          43 / 100) :
    let f := cellSew ((squeezedCells plan.isTilt_tiltMap ho).cell l)
      ((squeezedCells plan.isTilt_tiltMap ho).cell m)
      (TetraSystem.place l m) (TetraSystem.place m l)
    FacesViewer (fderiv ℝ ((bands ht).shape.turnedRead E ∘ f) 0 (0, 0, 1))
      (fderiv ℝ ((bands ht).shape.turnedRead E ∘ f) 0 (1, 0, 0)) := by
  intro f
  obtain ⟨h₀, h₁, h₂⟩ := plan.cellSew_tangents ho hl hm h
  rw [fderiv_comp _ (((bands ht).shape.isPositiveMap_turnedRead E).contDiffOn.contDiffAt
      univ_mem |>.differentiableAt (by simp))
    ((sew_squeezedCells plan.isTilt_tiltMap ho hl hm h).1.self_of_nhds.differentiableAt (by simp))]
  simp only [ContinuousLinearMap.comp_apply]
  rw [h₀, h₁, h₂]
  refine facesViewer_over_face ht E (b := 2) hv hE hr (k := l) (j := TetraSystem.place l m)
    rfl rfl rfl ?_ two_pos ?_ hend
  · simp only [faceRate]
    cases DualModel.isUpper (faceSlot plan.places l (TetraSystem.place l m)) <;> simp [rate]
  · simp [Prod.ext_iff]

end PatternPlan

end DefectTQFT.MoveBall

end
