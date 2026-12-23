/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.TurnShape
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.Plans

/-!
# Sample heights on the loops of the two tilted plans

The profile of a loop is linear while the tilt is, and falls at the rate `1 / 600` once the tilt is
saturated; in between its saturated part is at least the mean of the two.  So the share at which
the loop of a turning leg meets an offset has an explicit height, one more sample tells whether it
is met before or after the turn, and both separate the levels chosen in the band.

## Main results

* `DefectTQFT.MoveBall.PatternPlan.exists_sample`, `DefectTQFT.MoveBall.PatternPlan.lt_turn_sample`,
  `DefectTQFT.MoveBall.PatternPlan.turn_lt_sample`: samples of a loop.
* `DefectTQFT.MoveBall.profile_zeroOne_three` and its fellows: the samples of the turned cells.
-/

open Set RibbonGraphB

noncomputable section

namespace DefectTQFT.MoveBall

open DualModel (leg)

/-- Up to twice the linear range a saturation keeps at least half its rate. -/
theorem half_add_le_saturation {η x : ℝ} (hη : 0 < η) (hx : η ≤ x) (hx' : x ≤ 2 * η) :
    (η + x) / 2 ≤ Real.smoothSaturation η x := by
  rw [Real.smoothSaturation.eq_add η η x, Real.smoothSaturation.of_abs_le hη (abs_of_pos hη).le]
  have hhalf : Real.smoothTransition (1 / 2) = 1 / 2 := by
    have := Real.smoothTransition.pos_denom (1 / 2)
    norm_num [Real.smoothTransition] at this ⊢
    field_simp
    ring
  have h := intervalIntegral.integral_mono_on (f := fun _ : ℝ => (1 / 2 : ℝ))
    (g := Real.saturationSlope η) (μ := MeasureTheory.volume) hx intervalIntegrable_const
    ((Real.smoothSaturation.contDiff_slope η).continuous.intervalIntegrable _ _) fun u hu => by
      rw [Real.smoothSaturation.slope_eq hη (by linarith [hu.1])]
      have : Real.smoothTransition ((u - η) / (2 * η)) ≤ 1 / 2 := hhalf ▸
        Real.smoothTransition.monotone (by
          rw [div_le_iff₀ (by linarith)]
          linarith [hu.2])
      linarith
  simp only [intervalIntegral.integral_const, smul_eq_mul] at h
  linarith

namespace PatternPlan

variable {plan : PatternPlan} {k : Fin 5} {j : Fin 4}

/-- While the tilt is linear the profile is the rate of the coupon. -/
theorem turnProfile_linear {c : ℝ} (hc : 0 ≤ c) (h : c * plan.turnSlope k ≤ tiltRange) :
    plan.turnProfile k c = c * |plan.couponRate (plan.places.symm k)| / 3 := by
  rw [turnProfile, Real.smoothSaturation.of_abs_le (by norm_num [tiltRange])]
  · rw [turnSlope]; ring
  · rwa [abs_of_nonneg (mul_nonneg hc (by rw [turnSlope]; positivity))]

/-- Once the tilt is saturated the profile falls evenly. -/
theorem turnProfile_saturated {c : ℝ} (h : 3 * tiltRange ≤ c * plan.turnSlope k) :
    plan.turnProfile k c = 1 / 250 - c / 600 := by
  rw [turnProfile, Real.smoothSaturation.of_ge (by norm_num [tiltRange]) h]
  norm_num [tiltRange]

/-- **A sample of a loop.** -/
theorem exists_sample (hc : plan.IsCoreTilt) (ht : plan.IsTurned k j) {c : ℝ}
    (hm : c ∈ Icc (18 / 1000 : ℝ) (199 / 200)) :
    ∃ u ∈ Icc (15 / 17 : ℝ) 1, shareAt u = c ∧
      plan.loopHeight k j u = plan.turnProfile k c := by
  obtain ⟨u, hu, e⟩ := exists_shareAt_eq ⟨hm.1, hm.2.trans (by norm_num)⟩
  exact ⟨u, hu, e, by rw [loopHeight_ray hc ht ⟨by linarith [hu.1], hu.2⟩ (e.trans_le hm.2), e]⟩

/-- A share with a higher sample beyond it is passed before the turn. -/
theorem lt_turn_sample (hc : plan.IsCoreTilt) (hs : plan.IsSteep) (ht : plan.IsTurned k j)
    {c c' : ℝ} (hcc : c ≤ c') (hc' : c' ∈ Icc (18 / 1000 : ℝ) (199 / 200))
    (hlt : plan.turnProfile k c < plan.turnProfile k c') {u : ℝ} (hu : u ∈ Icc (4 / 5 : ℝ) 1)
    (he : shareAt u = c) : u < plan.turnTime k j := by
  obtain ⟨v, hv, ev, hh⟩ := exists_sample hc ht hc'
  refine lt_turn_of_loopHeight_lt hc hs ht
    (strictMono_shareAt.le_iff_le.1 (by rwa [he, ev])) hv.2 ?_
  rwa [hh, loopHeight_ray hc ht hu (he.trans_le (hcc.trans hc'.2)), he]

/-- A share with a higher sample short of it is passed after the turn. -/
theorem turn_lt_sample (hc : plan.IsCoreTilt) (hs : plan.IsSteep) (ht : plan.IsTurned k j)
    {c c' : ℝ} (hcc : c' ≤ c) (hc' : 18 / 1000 ≤ c') (hc₁ : c ≤ 199 / 200)
    (hlt : plan.turnProfile k c < plan.turnProfile k c') {u : ℝ} (hu : u ∈ Icc (4 / 5 : ℝ) 1)
    (he : shareAt u = c) : plan.turnTime k j < u := by
  obtain ⟨v, hv, ev, hh⟩ := exists_sample hc ht ⟨hc', hcc.trans hc₁⟩
  refine turn_lt_of_loopHeight_lt hc hs ht (u := v) (by linarith [hv.1])
    (strictMono_shareAt.le_iff_le.1 (by rwa [he, ev])) ?_
  rwa [hh, loopHeight_ray hc ht hu (he.trans_le hc₁), he]

/-- Below a sample, a point short of the turn is short of its share. -/
theorem lt_sample_of_loopHeight_lt (hc : plan.IsCoreTilt) (hs : plan.IsSteep)
    (ht : plan.IsTurned k j) {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) (plan.turnTime k j))
    (h : plan.loopHeight k j u < plan.loopHeight k j v) (hv : 0 ≤ v) : u < v := by
  by_contra hle
  exact h.not_ge ((strictMonoOn_loopHeight hc hs ht).monotoneOn
    ⟨hv, (not_lt.1 hle).trans hu.2⟩ hu (not_lt.1 hle))

/-- **Up to a share** a leg is between its coupon and that share of its face. -/
theorem legOffset_mem_Icc (hc : plan.IsCoreTilt) (hs : plan.IsSlow) {M : ℝ}
    (hM : ∀ i, |plan.faceOffset k i| ≤ M) {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) v)
    (hv : v ∈ Icc (15 / 17 : ℝ) 1) :
    plan.legOffset k j u ∈
      Icc (min (-(3 / 50 * M)) (rayShare (shareAt v) * plan.faceOffset k j))
        (max (3 / 50 * M) (rayShare (shareAt v) * plan.faceOffset k j)) := by
  rcases le_or_gt u (15 / 17) with h | h
  · rw [legOffset_core hc hs ⟨hu.1, h⟩]
    obtain ⟨a₀, a₁⟩ := abs_le.1
      (abs_modelOffset_le (plan := plan) (k := k) (leg_mem_solid j ⟨hu.1, by linarith⟩) hM)
    exact ⟨(min_le_left _ _).trans (by linarith), le_trans (by linarith) (le_max_left _ _)⟩
  · have hu4 : u ∈ Icc (4 / 5 : ℝ) 1 := ⟨by linarith, hu.2.trans hv.2⟩
    obtain ⟨p₀, p₁⟩ := shareAt_pos_mem hu4
    have hmono : rayShare (shareAt u) ≤ rayShare (shareAt v) :=
      monotoneOn_rayShare p₁ (shareAt_pos_mem ⟨by linarith [hv.1], hv.2⟩).2
        (strictMono_shareAt.monotone hu.2)
    have hnn := (rayShare_mem ⟨p₀.le, p₁⟩).1
    have hM0 : 0 ≤ 3 / 50 * M := by linarith [(abs_nonneg _).trans (hM j)]
    rw [legOffset_ray hu4]
    rcases le_total 0 (plan.faceOffset k j) with hF | hF
    · exact ⟨(min_le_left _ _).trans (by nlinarith [mul_nonneg hnn hF]),
        (mul_le_mul_of_nonneg_right hmono hF).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right hmono hF),
        le_trans (by nlinarith [mul_nonpos_of_nonneg_of_nonpos hnn hF]) (le_max_left _ _)⟩

/-- The loop reaches at least as high as any of its samples. -/
theorem turnProfile_le_peak (hc : plan.IsCoreTilt) (hs : plan.IsSteep) (ht : plan.IsTurned k j)
    {c : ℝ} (hm : c ∈ Icc (18 / 1000 : ℝ) (199 / 200)) :
    plan.turnProfile k c ≤ plan.loopHeight k j (plan.turnTime k j) := by
  obtain ⟨u, hu, -, h⟩ := exists_sample hc ht hm
  exact h ▸ loopHeight_le_peak hc hs ht ⟨by linarith [hu.1], hu.2⟩

/-- **Below a sample the rising branch of a loop** is between its coupon and that share of its
face. -/
theorem legOffset_mem_of_loopHeight_lt (hc : plan.IsCoreTilt) (hs : plan.IsSteep)
    (ht : plan.IsTurned k j) {M : ℝ} (hM : ∀ i, |plan.faceOffset k i| ≤ M) {c : ℝ}
    (hm : c ∈ Icc (18 / 1000 : ℝ) (199 / 200)) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) (plan.turnTime k j))
    (h : plan.loopHeight k j u < plan.turnProfile k c) :
    plan.legOffset k j u ∈ Icc (min (-(3 / 50 * M)) (c * plan.faceOffset k j))
      (max (3 / 50 * M) (c * plan.faceOffset k j)) := by
  obtain ⟨v, hv, e, hh⟩ := exists_sample hc ht hm
  have hlt := lt_sample_of_loopHeight_lt hc hs ht hu (hh ▸ h) (by linarith [hv.1])
  have := legOffset_mem_Icc (j := j) hc hs.slow hM ⟨hu.1, hlt.le⟩ hv
  rwa [e, rayShare_of_le hm.2] at this

end PatternPlan

/-- The rates of the cells of the two tilted plans, without their signs. -/
theorem abs_rate_zeroOne (k : Fin 5) :
    |zeroOnePlan.couponRate (zeroOnePlan.places.symm k)| =
      ![9 / 200, 1 / 200, 1 / 200, 3 / 25, 3 / 175] k := by
  fin_cases k <;> simp [zeroOnePlan, Equiv.coe_fn_symm_mk, abs_div]

theorem abs_rate_threeFour (k : Fin 5) :
    |threeFourPlan.couponRate (threeFourPlan.places.symm k)| =
      ![3 / 175, 3 / 25, 1 / 200, 1 / 200, 9 / 200] k := by
  fin_cases k <;> simp [threeFourPlan, Equiv.coe_fn_symm_mk, abs_div]

open PatternPlan in
/-- **The loops of the cell `0` of `{0, 1}`.** -/
theorem profile_zeroOne_zero : zeroOnePlan.turnProfile 0 (9 / 25) = 17 / 5000 := by
  rw [turnProfile_saturated (by
    simp [turnSlope, abs_rate_zeroOne, tiltRange] <;> norm_num)]
  norm_num

open PatternPlan in
/-- **The loops of the cell `3` of `{0, 1}`**: the crossing, and a sample before it above it. -/
theorem profile_zeroOne_three :
    zeroOnePlan.turnProfile 3 (17 / 69) = 1 / 250 - 17 / 41400 ∧
      zeroOnePlan.turnProfile 3 (18 / 125) = 47 / 12500 := by
  constructor <;>
    rw [turnProfile_saturated (by
      simp [turnSlope, abs_rate_zeroOne, tiltRange] <;> norm_num)] <;>
    norm_num

open PatternPlan in
/-- **The loops of the cell `4` of `{0, 1}`**: the crossing, and a sample beyond it above it. -/
theorem profile_zeroOne_four :
    zeroOnePlan.turnProfile 4 (3 / 35) = 3 / 6125 ∧
      zeroOnePlan.turnProfile 4 (27 / 100) = 27 / 17500 := by
  constructor <;>
    rw [turnProfile_linear (by norm_num) (by
      simp [turnSlope, abs_rate_zeroOne, tiltRange] <;> norm_num)] <;>
    simp [abs_rate_zeroOne] <;> norm_num

open PatternPlan in
/-- **The loops of the cell `4` of `{3, 4}`.** -/
theorem profile_threeFour_four : threeFourPlan.turnProfile 4 (9 / 25) = 17 / 5000 := by
  rw [turnProfile_saturated (by
    simp [turnSlope, abs_rate_threeFour, tiltRange] <;> norm_num)]
  norm_num

open PatternPlan in
/-- **The loops of the cell `0` of `{3, 4}`**: the crossing, and a sample beyond it above it. -/
theorem profile_threeFour_zero :
    threeFourPlan.turnProfile 0 (5 / 17) ∈ Icc (3 / 2000 : ℝ) (17 / 10000) ∧
      9 / 5000 ≤ threeFourPlan.turnProfile 0 (2 / 5) := by
  have hA : threeFourPlan.turnSlope 0 = 31 / 4200 := by
    simp [turnSlope, abs_rate_threeFour] <;> norm_num
  simp only [turnProfile, hA, tiltRange]
  have h₁ := Real.smoothSaturation.le_self (1 / 500) (x := 5 / 17 * (31 / 4200)) (by norm_num)
  have h₂ := Real.smoothSaturation.monotone (1 / 500)
    (show (1 / 500 : ℝ) ≤ 5 / 17 * (31 / 4200) by norm_num)
  rw [Real.smoothSaturation.of_abs_le (by norm_num) (show |(1 / 500 : ℝ)| ≤ 1 / 500 by norm_num)]
    at h₂
  have h₃ := half_add_le_saturation (η := 1 / 500) (x := 2 / 5 * (31 / 4200)) (by norm_num)
    (by norm_num) (by norm_num)
  refine ⟨⟨by linarith, by linarith⟩, by linarith⟩

open PatternPlan in
/-- **The loops of the cell `1` of `{3, 4}`**: the crossing, and a sample before it above it. -/
theorem profile_threeFour_one :
    threeFourPlan.turnProfile 1 (9 / 13) = 1 / 250 - 3 / 2600 ∧
      threeFourPlan.turnProfile 1 (18 / 125) = 47 / 12500 := by
  constructor <;>
    rw [turnProfile_saturated (by
      simp [turnSlope, abs_rate_threeFour, tiltRange] <;> norm_num)] <;>
    norm_num

end DefectTQFT.MoveBall

end
