/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.LegOrder
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.PlanFront

/-!
# The shape of a leg that turns

A turning leg makes a loop on the side of the middle level away from its face: its height rises
to one greatest value and then falls.  Short of the last two hundredth of its way the height is
an explicit profile of the share of the way, so comparing two sample values tells on which side
of the turn a share lies.  Once it is back within `1 / 500` of the middle level it stands exactly
over the middle of its face.

## Main definitions

* `DefectTQFT.MoveBall.PatternPlan.turnTime`, `DefectTQFT.MoveBall.PatternPlan.loopHeight`,
  `DefectTQFT.MoveBall.PatternPlan.turnProfile`.

## Main results

* `DefectTQFT.MoveBall.PatternPlan.strictMonoOn_loopHeight`,
  `DefectTQFT.MoveBall.PatternPlan.strictAntiOn_loopHeight`: the two branches.
* `DefectTQFT.MoveBall.PatternPlan.loopHeight_ray`: the profile.
* `DefectTQFT.MoveBall.PatternPlan.over_face_of_loopHeight_le`: the vertical after the turn.
* `DefectTQFT.MoveBall.PatternPlan.legOffset_eq_iff_share`: where an offset is met.
-/

open Set RibbonGraphB

noncomputable section

namespace DefectTQFT.MoveBall

open DualModel (bary vertex leg)

namespace PatternPlan

theorem shareAt_one : shareAt 1 = 1 := by
  rw [shareAt, squeezedShare, squeezeRate, Real.smoothTransition.one_of_one_le
    ((one_le_div (by norm_num [innerRadiusSq, outerRadiusSq])).2
      (by norm_num [innerRadiusSq, outerRadiusSq]))]
  norm_num

theorem strictMono_shareAt : StrictMono shareAt :=
  strictMono_of_deriv_pos deriv_shareAt_pos

/-- Every share past that at the end of the coupon is taken on the ray. -/
theorem exists_shareAt_eq {c : ℝ} (hc : c ∈ Icc (18 / 1000 : ℝ) 1) :
    ∃ u ∈ Icc (15 / 17 : ℝ) 1, shareAt u = c :=
  intermediate_value_Icc (by norm_num) contDiff_shareAt.continuous.continuousOn
    (by rwa [shareAt_low, shareAt_one])

variable (plan : PatternPlan) (k : Fin 5) (j : Fin 4)

/-- **The time of the turn**: the first parameter on the ray where the height stands, or the
end. -/
def turnTime : ℝ :=
  sInf {u ∈ Icc (15 / 17 : ℝ) 1 | u = 1 ∨ deriv (plan.legZ k j) u = 0}

/-- The height above the middle level, away from the face. -/
def loopHeight (u : ℝ) : ℝ :=
  -plan.slotSign k j * (plan.legZ k j u - middleLevel (plan.places.symm k))

/-- The slope of the tilt along the ray, away from the face. -/
def turnSlope : ℝ :=
  |plan.couponRate (plan.places.symm k)| / 3 + 1 / 600

/-- The height of a loop at a share of the way. -/
def turnProfile (c : ℝ) : ℝ :=
  Real.smoothSaturation tiltRange (c * plan.turnSlope k) - c / 600

variable {plan} {k} {j}

theorem turnTime_eq_one (hc : plan.IsCoreTilt) (hs : plan.IsSteep) (hn : ¬ plan.IsTurned k j) :
    plan.turnTime k j = 1 := by
  have e : {u ∈ Icc (15 / 17 : ℝ) 1 | u = 1 ∨ deriv (plan.legZ k j) u = 0} = {1} := by
    refine eq_singleton_iff_unique_mem.2 ⟨⟨⟨by norm_num, le_rfl⟩, Or.inl rfl⟩, fun u hu => ?_⟩
    rcases hu.1.2.eq_or_lt with h | h
    · exact h
    · refine absurd (hu.2.resolve_left h.ne) fun h0 => ?_
      have := legZ_deriv_straight hc hs hn (u := u) ⟨by linarith [hu.1.1], h⟩
      rw [h0, mul_zero] at this
      exact lt_irrefl _ this
  rw [turnTime, e, csInf_singleton]

/-- **The turn**: the height rises away from the face up to it and falls after it. -/
theorem turnTime_spec (hc : plan.IsCoreTilt) (hs : plan.IsSteep) (ht : plan.IsTurned k j) :
    plan.turnTime k j ∈ Ioo (15 / 17 : ℝ) 1 ∧
      (∀ u ∈ Ico (0 : ℝ) (plan.turnTime k j), plan.slotSign k j * deriv (plan.legZ k j) u < 0) ∧
      deriv (plan.legZ k j) (plan.turnTime k j) = 0 ∧
      (∀ u ∈ Ioo (plan.turnTime k j) (1 : ℝ), 0 < plan.slotSign k j * deriv (plan.legZ k j) u) ∧
      iteratedDeriv 2 (plan.legZ k j) (plan.turnTime k j) ≠ 0 := by
  obtain ⟨u₀, hu₀, h₁, h₂, h₃, h₄, -⟩ := exists_turn hc hs ht
  have e : plan.turnTime k j = u₀ := by
    refine le_antisymm (csInf_le ⟨15 / 17, fun u hu => hu.1.1⟩ ⟨⟨hu₀.1.le, hu₀.2.le⟩, Or.inr h₂⟩)
      (le_csInf ⟨1, ⟨by norm_num, le_rfl⟩, Or.inl rfl⟩ fun u hu => ?_)
    rcases hu.2 with rfl | h0
    · exact hu₀.2.le
    · by_contra hlt
      have := h₁ u ⟨by linarith [hu.1.1], not_le.1 hlt⟩
      rw [h0, mul_zero] at this
      exact lt_irrefl _ this
  rw [e]
  exact ⟨hu₀, h₁, h₂, h₃, h₄⟩

theorem continuousOn_loopHeight : ContinuousOn (plan.loopHeight k j) (Icc 0 1) :=
  continuousOn_const.mul ((plan.continuousOn_legZ k j).sub continuousOn_const)

theorem deriv_loopHeight (u : ℝ) :
    deriv (plan.loopHeight k j) u = -(plan.slotSign k j * deriv (plan.legZ k j) u) := by
  rw [← neg_mul]
  change deriv (fun x => -plan.slotSign k j *
    (plan.legZ k j x - middleLevel (plan.places.symm k))) u = _
  rw [deriv_const_mul_field, deriv_sub_const]

/-- **Up to the turn the loop rises.** -/
theorem strictMonoOn_loopHeight (hc : plan.IsCoreTilt) (hs : plan.IsSteep)
    (ht : plan.IsTurned k j) :
    StrictMonoOn (plan.loopHeight k j) (Icc 0 (plan.turnTime k j)) := by
  obtain ⟨hu₀, h₁, -⟩ := turnTime_spec hc hs ht
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (continuousOn_loopHeight.mono (Icc_subset_Icc le_rfl hu₀.2.le)) fun u hu => ?_
  rw [interior_Icc] at hu
  rw [deriv_loopHeight]
  linarith [h₁ u (Ioo_subset_Ico_self hu)]

/-- **After the turn the loop falls.** -/
theorem strictAntiOn_loopHeight (hc : plan.IsCoreTilt) (hs : plan.IsSteep)
    (ht : plan.IsTurned k j) :
    StrictAntiOn (plan.loopHeight k j) (Icc (plan.turnTime k j) 1) := by
  obtain ⟨hu₀, -, -, h₃, -⟩ := turnTime_spec hc hs ht
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (continuousOn_loopHeight.mono (Icc_subset_Icc (by linarith [hu₀.1]) le_rfl)) fun u hu => ?_
  rw [interior_Icc] at hu
  rw [deriv_loopHeight]
  linarith [h₃ u hu]

/-- The loop is highest at its turn. -/
theorem loopHeight_le_peak (hc : plan.IsCoreTilt) (hs : plan.IsSteep) (ht : plan.IsTurned k j)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    plan.loopHeight k j u ≤ plan.loopHeight k j (plan.turnTime k j) := by
  obtain ⟨hu₀, -⟩ := turnTime_spec hc hs ht
  rcases le_total u (plan.turnTime k j) with h | h
  · exact (strictMonoOn_loopHeight hc hs ht).monotoneOn ⟨hu.1, h⟩
      (right_mem_Icc.2 (by linarith [hu₀.1])) h
  · exact (strictAntiOn_loopHeight hc hs ht).antitoneOn (left_mem_Icc.2 hu₀.2.le) ⟨h, hu.2⟩ h

/-- An earlier lower value is before the turn. -/
theorem lt_turn_of_loopHeight_lt (hc : plan.IsCoreTilt) (hs : plan.IsSteep)
    (ht : plan.IsTurned k j) {u v : ℝ} (huv : u ≤ v) (hv : v ≤ 1)
    (h : plan.loopHeight k j u < plan.loopHeight k j v) : u < plan.turnTime k j := by
  by_contra hge
  exact h.not_ge ((strictAntiOn_loopHeight hc hs ht).antitoneOn ⟨not_lt.1 hge, huv.trans hv⟩
    ⟨(not_lt.1 hge).trans huv, hv⟩ huv)

/-- A later lower value is after the turn. -/
theorem turn_lt_of_loopHeight_lt (hc : plan.IsCoreTilt) (hs : plan.IsSteep)
    (ht : plan.IsTurned k j) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (h : plan.loopHeight k j v < plan.loopHeight k j u) : plan.turnTime k j < v := by
  by_contra hge
  exact h.not_ge ((strictMonoOn_loopHeight hc hs ht).monotoneOn ⟨hu, huv.trans (not_lt.1 hge)⟩
    ⟨hu.trans huv, not_lt.1 hge⟩ huv)

theorem slotSign_mul_legRise_eq (hc : plan.IsCoreTilt) (ht : plan.IsTurned k j) :
    plan.slotSign k j * plan.legRise k j = -plan.turnSlope k := by
  have hco : plan.couponRate (plan.places.symm k) * outward (DualModel.isUpper j) *
      plan.slotSign k j = -|plan.couponRate (plan.places.symm k)| := by
    rw [← abs_coreSign (j := j), abs_of_neg (show _ < (0 : ℝ) from ht), neg_neg]
  rw [legRise_eq _ _ _ hc, turnSlope]
  linear_combination hco / 3 - plan.slotSign_mul_self k j / 600

theorem slotSign_mul_saturation (hc : plan.IsCoreTilt) (ht : plan.IsTurned k j) (s : ℝ) :
    plan.slotSign k j * Real.smoothSaturation tiltRange (s * plan.legRise k j) =
      -Real.smoothSaturation tiltRange (s * plan.turnSlope k) := by
  have h := slotSign_mul_legRise_eq hc ht
  rcases (abs_eq zero_le_one).1 (plan.abs_slotSign k j) with e | e <;> rw [e] at h ⊢
  · rw [show s * plan.legRise k j = -(s * plan.turnSlope k) by linear_combination s * h,
      Real.smoothSaturation.neg, one_mul]
  · rw [show s * plan.legRise k j = s * plan.turnSlope k by linear_combination -s * h,
      neg_one_mul]

/-- **The profile of a loop.** -/
theorem loopHeight_ray (hc : plan.IsCoreTilt) (ht : plan.IsTurned k j) {u : ℝ}
    (hu : u ∈ Icc (4 / 5 : ℝ) 1) (h : shareAt u ≤ 199 / 200) :
    plan.loopHeight k j u = plan.turnProfile k (shareAt u) := by
  rw [loopHeight, legZ_ray hu h, turnProfile]
  linear_combination -(slotSign_mul_saturation hc ht (shareAt u)) -
    shareAt u / 600 * plan.slotSign_mul_self k j

theorem turnSlope_ge (hs : plan.IsSteep) (ht : plan.IsTurned k j) :
    19 / 3000 ≤ plan.turnSlope k := by
  rw [turnSlope]
  linarith [hs.turned k j ht]

/-- **Back within `1 / 500` of the middle level** a leg that turned stands exactly over the
middle of its face. -/
theorem over_face_of_loopHeight_le (hc : plan.IsCoreTilt) (hs : plan.IsSteep)
    (ht : plan.IsTurned k j) {u : ℝ} (hu : u ∈ Icc (plan.turnTime k j) 1)
    (h : plan.loopHeight k j u ≤ 1 / 500) :
    ((plan.cellSpace k (leg j u)).1, (plan.cellSpace k (leg j u)).2.1) = plan.faceSpot k j := by
  obtain ⟨hu₀, -⟩ := turnTime_spec hc hs ht
  have hu4 : u ∈ Icc (4 / 5 : ℝ) 1 := ⟨by linarith [hu₀.1, hu.1], hu.2⟩
  have hm : shareAt u ∈ Icc (0 : ℝ) 1 :=
    ⟨(shareAt_pos_mem hu4).1.le, (shareAt_pos_mem hu4).2⟩
  have hA := turnSlope_ge hs ht
  have hη : (0 : ℝ) < tiltRange := by norm_num [tiltRange]
  have hfull : ∀ s, 199 / 200 ≤ s →
      Real.smoothSaturation tiltRange (s * plan.turnSlope k) = 2 * tiltRange := fun s h' => by
    refine Real.smoothSaturation.of_ge hη ?_
    simp only [tiltRange]
    nlinarith
  have hlate : 1 - band < shareAt u := by
    by_contra hle
    rcases le_or_gt (shareAt u) (199 / 200) with h' | h'
    · -- later still at the share `199 / 200` the loop is higher
      obtain ⟨v, hv, e⟩ := exists_shareAt_eq (c := 199 / 200) ⟨by norm_num, by norm_num⟩
      have huv : u ≤ v := strictMono_shareAt.le_iff_le.1 (e.symm ▸ h')
      have hge := (strictAntiOn_loopHeight hc hs ht).antitoneOn hu ⟨hu.1.trans huv, hv.2⟩ huv
      rw [loopHeight_ray hc ht ⟨by linarith [hv.1], hv.2⟩ e.le, e, turnProfile, hfull _ le_rfl]
        at hge
      simp only [tiltRange] at hge
      linarith
    · obtain ⟨p₀, -⟩ := push_mem (d := 1 - shareAt u) (by linarith [hm.2])
      obtain ⟨-, s₁⟩ := rayShare_mem hm
      have hr := outward_mul_rise (isSlope_quadSlope (plan.places.symm k))
        (faceSlot plan.places k j)
      have e : plan.loopHeight k j u =
          Real.smoothSaturation tiltRange (rayShare (shareAt u) * plan.turnSlope k) -
            rayShare (shareAt u) / 600 - push (1 - shareAt u) *
              (plan.slotSign k j *
                rise (quadSlope (plan.places.symm k)) (faceSlot plan.places k j)) / 200 := by
        rw [loopHeight, legZ_eq_rayHeight hu4.1,
          plan.cellMap_ray_middle k j hm (by linarith [not_lt.1 hle]), leg_one_height]
        have hsat := slotSign_mul_saturation hc ht (rayShare (shareAt u))
        have h1 := plan.slotSign_mul_self k j
        simp only [slotSign, legRise] at hsat h1 ⊢
        linear_combination -hsat - (rayShare (shareAt u) / 600) * h1
      rw [e, hfull _ (h'.le.trans (shareAt_le_rayShare hm.2))] at h
      simp only [slotSign] at h
      simp only [tiltRange] at h
      nlinarith [mul_le_mul_of_nonneg_left hr p₀]
  have hend : 1 - shiftBound / 2 ≤ shareAt u := by
    simp only [band, shiftBound] at hlate ⊢
    linarith
  have e : plan.cellSpace k (leg j u) = cellMap plan.tiltMap (plan.places.symm k)
      (shareAt u • leg (faceSlot plan.places k j) 1) := by
    rw [DualModel.leg_eq_smul hu4.1, cellSpace_ray, shareAt, squeezedShare]
    ring_nf
  rw [e, plan.cellMap_ray_end k j hend hm.2]
  rfl

/-- **Where an offset beyond the coupon is met**: at one share of the way. -/
theorem legOffset_eq_iff_share (hc : plan.IsCoreTilt) (hs : plan.IsSlow) {M T c : ℝ}
    (hM : ∀ i, |plan.faceOffset k i| ≤ M) (hT : 3 / 50 * M < |T|)
    (hF : T = c * plan.faceOffset k j) (hc₁ : c < 199 / 200) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    plan.legOffset k j u = T ↔ 15 / 17 < u ∧ shareAt u = c := by
  have hcore : ∀ v ∈ Icc (0 : ℝ) (15 / 17), |plan.legOffset k j v| < |T| := fun v hv => by
    rw [legOffset_core hc hs hv, abs_div, abs_of_pos (show (0 : ℝ) < 50 by norm_num)]
    have := abs_modelOffset_le (plan := plan) (k := k)
      (leg_mem_solid j ⟨hv.1, by linarith [hv.2]⟩) hM
    linarith
  have hF0 : plan.faceOffset k j ≠ 0 := fun e => by
    rw [hF, e, mul_zero, abs_zero] at hT
    linarith [(abs_nonneg _).trans (hM j)]
  constructor
  · intro h
    have hlt : 15 / 17 < u := by
      by_contra hle
      have := hcore u ⟨hu.1, not_lt.1 hle⟩
      rw [h] at this
      exact lt_irrefl _ this
    refine ⟨hlt, ?_⟩
    rw [legOffset_ray ⟨by linarith, hu.2⟩, hF] at h
    have hρ := mul_right_cancel₀ hF0 h
    have h₁ := shareAt_le_rayShare (shareAt_pos_mem ⟨by linarith, hu.2⟩).2
    rw [← hρ, rayShare_of_le (by linarith)]
  · rintro ⟨hlt, e⟩
    rw [legOffset_ray ⟨by linarith, hu.2⟩, e, rayShare_of_le hc₁.le, ← hF]

end PatternPlan

end DefectTQFT.MoveBall

end
