/-
The heights of the legs of the two-point drawing on the disc.
-/
import Canon.Lemmas.DefectTQFT.FRS.TwoPointDisc.Polar

/-!
# The heights of the legs

The height of the upper leg rises with the parameter; that of the lower leg rises to one
nondegenerate maximum and falls afterwards.

## Main results

* `DefectTQFT.TwoPointDisc.deriv_legHeight_north_pos`: the upper leg.
* `DefectTQFT.TwoPointDisc.exists_turn`: the lower leg.
-/

open Set Real Filter
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.TwoPointDisc

/-- The height of the leg of direction `f` at the parameter `δ`. -/
def legHeight (f : ℝ → ℝ) (δ : ℝ) : ℝ := (polarPt δ (f δ)).2

theorem legHeight_eq (f : ℝ → ℝ) (δ : ℝ) :
    legHeight f δ = √(radiusSq δ (sin (f δ) ^ 2)) * sin (f δ) := rfl

theorem sin_sq_mem (t : ℝ) : sin t ^ 2 ∈ Icc (0 : ℝ) 1 := ⟨sq_nonneg _, sin_sq_le_one t⟩

theorem radiusSq_sin_pos {δ : ℝ} (hδ : δ ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    0 < radiusSq δ (sin t ^ 2) := by
  linarith [radiusSq_pos hδ (sin_sq_mem t)]

theorem contDiffAt_legHeight {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {δ : ℝ} (hδ : δ ∈ Icc (0 : ℝ) 1) :
    ContDiffAt ℝ ∞ (legHeight f) δ := by
  have hs : ContDiffAt ℝ ∞ (fun x => sin (f x)) δ := (contDiff_sin.comp hf).contDiffAt
  refine ContDiffAt.mul (ContDiffAt.sqrt ?_ (radiusSq_sin_pos hδ (f δ)).ne') hs
  exact contDiffAt_id.add ((contDiffAt_const.sub contDiffAt_id).mul
    ((contDiff_gauge.contDiffAt.comp δ (hs.pow 2)).inv
      (gauge_pos (sin_sq_mem (f δ)).2).ne'))

/-- The squared height grows with the steepness and the parameter. -/
theorem two_mul_legHeight_mul_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {δ : ℝ}
    (hδ : δ ∈ Icc (0 : ℝ) 1) (hmono : 0 ≤ sin (f δ) * cos (f δ) * deriv f δ)
    (hsin : sin (f δ) ≠ 0) : 0 < 2 * legHeight f δ * deriv (legHeight f) δ := by
  have hfd : HasDerivAt (fun x => sin (f x) ^ 2) (2 * sin (f δ) * (cos (f δ) * deriv f δ)) δ := by
    simpa using ((hf.differentiable (by simp) δ).hasDerivAt.sin).fun_pow 2
  set u := fun x => sin (f x) ^ 2 with hu
  set G := fun w => w * loopSq w with hG
  have hu01 : u δ ∈ Icc (0 : ℝ) 1 := sin_sq_mem _
  have hGd : DifferentiableAt ℝ G (u δ) :=
    differentiableAt_id.mul
      ((contDiff_gauge.differentiable (by simp) (u δ)).inv (gauge_pos hu01.2).ne')
  have hev : (fun x => legHeight f x ^ 2) =ᶠ[𝓝 δ] fun x => u x * x + (1 - x) * G (u x) := by
    have hR : ContinuousAt (fun x => radiusSq x (sin (f x) ^ 2)) δ := by
      refine continuousAt_id.add ((continuousAt_const.sub continuousAt_id).mul ?_)
      exact ((contDiff_gauge.continuous.comp
        ((continuous_sin.comp hf.continuous).pow 2)).continuousAt).inv₀ (gauge_pos hu01.2).ne'
    filter_upwards [hR.eventually (lt_mem_nhds (radiusSq_sin_pos hδ (f δ)))] with x hx
    simp only [legHeight_eq, mul_pow, hu, hG]
    rw [sq_sqrt hx.le, radiusSq]
    ring
  have hd : HasDerivAt (fun x => u x * x + (1 - x) * G (u x))
      ((2 * sin (f δ) * (cos (f δ) * deriv f δ)) * δ + u δ * 1 +
        ((-1) * G (u δ) + (1 - δ) * (deriv G (u δ) *
          (2 * sin (f δ) * (cos (f δ) * deriv f δ))))) δ :=
    (hfd.mul (hasDerivAt_id δ)).add
      (((hasDerivAt_id δ).const_sub 1).mul (hGd.hasDerivAt.comp δ hfd))
  have hleft : HasDerivAt (fun x => legHeight f x ^ 2)
      (2 * legHeight f δ * deriv (legHeight f) δ) δ := by
    simpa using ((contDiffAt_legHeight hf hδ).differentiableAt (by simp)).hasDerivAt.fun_pow 2
  rw [hleft.unique (hd.congr_of_eventuallyEq hev)]
  have hupos : 0 < u δ := by positivity
  have hlt : G (u δ) < u δ := by
    show u δ * loopSq (u δ) < u δ
    nlinarith [loopSq_le hu01.2]
  have hG0 : 0 ≤ deriv G (u δ) := by
    rcases hu01.2.lt_or_eq with h1 | h1
    · have hw := (strictMonoOn_mul_loopSq.monotoneOn.derivWithin_nonneg (x := u δ))
      rwa [derivWithin_of_mem_nhds (Icc_mem_nhds hupos h1)] at hw
    · have hw := (strictMonoOn_mul_loopSq.monotoneOn.derivWithin_nonneg (x := u δ))
      rwa [hGd.derivWithin ((uniqueDiffOn_Icc zero_lt_one) _ hu01)] at hw
  nlinarith [mul_nonneg (sub_nonneg.2 hδ.2) (mul_nonneg hG0 hmono), mul_nonneg hδ.1 hmono]

theorem legHeight_pos {f : ℝ → ℝ} {δ : ℝ} (hδ : δ ∈ Icc (0 : ℝ) 1) (h : 0 < sin (f δ)) :
    0 < legHeight f δ :=
  mul_pos (sqrt_pos.2 (radiusSq_sin_pos hδ _)) h

/-- **The upper leg rises.** -/
theorem deriv_legHeight_north_pos {δ : ℝ} (hδ : δ ∈ Icc (0 : ℝ) 1) :
    0 < deriv (legHeight northAngle) δ := by
  have h := northAngle_mem δ
  have hs : 0 < sin (northAngle δ) :=
    sin_pos_of_pos_of_lt_pi (alpha_pos.trans_le h.1) (by linarith [h.2, pi_pos])
  have hc : 0 ≤ cos (northAngle δ) :=
    cos_nonneg_of_mem_Icc ⟨by linarith [h.1, alpha_pos, pi_pos], h.2⟩
  exact pos_of_mul_pos_right (two_mul_legHeight_mul_deriv contDiff_northAngle hδ
    (mul_nonneg (mul_nonneg hs.le hc) (deriv_northAngle_nonneg δ)) hs.ne')
    (by linarith [legHeight_pos hδ hs])

/-- **The lower leg falls once it points downwards.** -/
theorem deriv_legHeight_south_neg_of_neg {δ : ℝ} (hδ : δ ∈ Icc (0 : ℝ) 1)
    (h0 : southAngle δ < 0) : deriv (legHeight southAngle) δ < 0 := by
  have h := southAngle_mem δ
  have hs : sin (southAngle δ) < 0 :=
    sin_neg_of_neg_of_neg_pi_lt h0 (by linarith [h.1, pi_pos])
  have hc : 0 ≤ cos (southAngle δ) :=
    cos_nonneg_of_mem_Icc ⟨h.1, by linarith [pi_pos]⟩
  have hy : legHeight southAngle δ < 0 :=
    mul_neg_of_pos_of_neg (sqrt_pos.2 (radiusSq_sin_pos hδ _)) hs
  by_contra hc'
  push Not at hc'
  have := two_mul_legHeight_mul_deriv contDiff_southAngle hδ (mul_nonneg_of_nonpos_of_nonpos
    (mul_nonpos_of_nonpos_of_nonneg hs.le hc) (deriv_southAngle_nonpos δ)) hs.ne
  nlinarith

/-- The lower direction without its clamp. -/
def turnAngle (δ : ℝ) : ℝ := beta - 50 * rise (δ - 1 / 500)

/-- The speed of the lower direction without its clamp. -/
def turnSpeed (δ : ℝ) : ℝ := -(50 * riseSlope (δ - 1 / 500))

/-- The squared radius along the lower direction while it is above the horizontal. -/
def turnSq (δ : ℝ) : ℝ := δ + (1 - δ) * (400 * cos (turnAngle δ) ^ 2)⁻¹

/-- Its derivative. -/
def turnSqDeriv (δ : ℝ) : ℝ :=
  1 - (400 * cos (turnAngle δ) ^ 2)⁻¹ +
    (1 - δ) * (2 * sin (turnAngle δ) * turnSpeed δ / (400 * cos (turnAngle δ) ^ 3))

/-- Twice the root of the squared radius times the derivative of the height. -/
def turnAux (δ : ℝ) : ℝ :=
  2 * turnSpeed δ * cos (turnAngle δ) * turnSq δ + sin (turnAngle δ) * turnSqDeriv δ

theorem hasDerivAt_turnAngle (δ : ℝ) : HasDerivAt turnAngle (turnSpeed δ) δ := by
  have h := ((((contDiff_rise.differentiable (by simp)) (δ - 1 / 500)).hasDerivAt.comp δ
    ((hasDerivAt_id δ).sub_const _)).const_mul 50).const_sub beta
  exact h.congr_deriv (by simp [turnSpeed, riseSlope])

theorem turnSpeed_nonpos (δ : ℝ) : turnSpeed δ ≤ 0 := by
  have := riseSlope_nonneg (δ - 1 / 500)
  unfold turnSpeed
  linarith

theorem le_turnSpeed (δ : ℝ) : -50 ≤ turnSpeed δ := by
  have := riseSlope_le_one (δ - 1 / 500)
  unfold turnSpeed
  linarith

theorem hasDerivAt_turnSpeed (δ : ℝ) :
    HasDerivAt turnSpeed (-(50 * deriv riseSlope (δ - 1 / 500))) δ := by
  have h := ((((contDiff_riseSlope.differentiable (by simp)) (δ - 1 / 500)).hasDerivAt.comp δ
    ((hasDerivAt_id δ).sub_const _)).const_mul 50).fun_neg
  exact h.congr_deriv (by simp)

section bounds

variable {δ : ℝ} (hg : turnAngle δ ∈ Icc 0 beta)
include hg

theorem sin_turnAngle_mem : sin (turnAngle δ) ∈ Icc (0 : ℝ) (2 / 21) :=
  ⟨sin_nonneg_of_nonneg_of_le_pi hg.1 (by linarith [hg.2, beta_le, pi_gt_three]),
    (sin_le hg.1).trans (hg.2.trans beta_le)⟩

theorem cos_turnAngle_mem : cos (turnAngle δ) ∈ Icc (99 / 100 : ℝ) 1 := by
  refine ⟨?_, cos_le_one _⟩
  have h := one_sub_sq_div_two_le_cos (x := turnAngle δ)
  nlinarith [hg.1, hg.2, beta_le]

theorem turnSqDeriv_ge (hδ : δ ∈ Icc (0 : ℝ) 1) : 9 / 10 ≤ turnSqDeriv δ := by
  obtain ⟨hs, hs'⟩ := sin_turnAngle_mem hg
  obtain ⟨hc, hc'⟩ := cos_turnAngle_mem hg
  have h1 : (400 * cos (turnAngle δ) ^ 2)⁻¹ ≤ 1 / 300 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    nlinarith
  have h2 : (400 * cos (turnAngle δ) ^ 3)⁻¹ ≤ 1 / 300 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    nlinarith [pow_le_pow_left₀ (by norm_num) hc 3]
  have h3 : -10 ≤ 2 * sin (turnAngle δ) * turnSpeed δ := by
    nlinarith [le_turnSpeed δ, turnSpeed_nonpos δ]
  have h4 : 2 * sin (turnAngle δ) * turnSpeed δ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (turnSpeed_nonpos δ)
  have h5 : 0 ≤ (400 * cos (turnAngle δ) ^ 3)⁻¹ := inv_nonneg.2 (by positivity)
  have h6 : -(1 / 30) ≤ 2 * sin (turnAngle δ) * turnSpeed δ / (400 * cos (turnAngle δ) ^ 3) := by
    rw [div_eq_mul_inv]
    calc -(1 / 30 : ℝ) ≤ -10 * (400 * cos (turnAngle δ) ^ 3)⁻¹ := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 h5
  unfold turnSqDeriv
  nlinarith [hδ.1, hδ.2]

end bounds

/-- The arithmetic of the bound on the derivative of the auxiliary function. -/
theorem turnAux_bound {s c v w Q Q' δ : ℝ} (hs : s ∈ Icc (0 : ℝ) (2 / 21))
    (hc : c ∈ Icc (99 / 100 : ℝ) 1) (hv : 0 < -v) (hv' : -50 ≤ v) (hw : w ≤ 0)
    (hQ' : 9 / 10 ≤ Q') (hδ : δ ∈ Icc (0 : ℝ) 1) (hQ : 0 ≤ Q) :
    2 * w * c * Q + 2 * v * (-s * v) * Q + 2 * v * c * Q' +
      (c * v * Q' + s * (-2 * (2 * s * v / (400 * c ^ 3)) + (1 - δ) *
        ((2 * (c * v) * v + 2 * s * w) / (400 * c ^ 3) +
          6 * s ^ 2 * v ^ 2 / (400 * c ^ 4)))) < 0 := by
  obtain ⟨hs0, hs1⟩ := hs
  obtain ⟨hc0, hc1⟩ := hc
  have hcpos : 0 < c := by linarith
  set A := (400 * c ^ 3)⁻¹ with hA
  set B := (400 * c ^ 4)⁻¹ with hB
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  have hA1 : A ≤ 1 / 300 := by
    rw [hA, inv_le_comm₀ (by positivity) (by norm_num)]
    linarith [pow_le_pow_left₀ (by norm_num) hc0 3]
  have hB1 : B ≤ 1 / 300 := by
    rw [hB, inv_le_comm₀ (by positivity) (by norm_num)]
    linarith [pow_le_pow_left₀ (by norm_num) hc0 4]
  simp only [div_eq_mul_inv, ← hA, ← hB]
  have hsA : s * A ≤ 1 / 3000 :=
    (mul_le_mul hs1 hA1 hA0 (by norm_num)).trans (by norm_num)
  have hsA0 : 0 ≤ s * A := mul_nonneg hs0 hA0
  have hv2 : v ^ 2 ≤ 50 * -v := by nlinarith
  have t1 : w * c * Q ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hw hcpos.le) hQ
  have t2 : 0 ≤ v ^ 2 * s * Q := by positivity
  have t3 : 891 / 1000 * -v ≤ c * Q' * -v :=
    mul_le_mul_of_nonneg_right (by
      linarith [mul_le_mul hc0 hQ' (by norm_num) hcpos.le]) hv.le
  have t4 : s * A * s * -v ≤ 1 / 10000 * -v :=
    mul_le_mul_of_nonneg_right
      ((mul_le_mul hsA hs1 hs0 (by norm_num)).trans (by norm_num)) hv.le
  have t4' : 0 ≤ s * A * s * -v := by positivity
  have a1 : s * A * c * v ^ 2 ≤ 1 / 60 * -v := by
    calc s * A * c * v ^ 2 ≤ 1 / 3000 * (50 * -v) :=
          mul_le_mul ((mul_le_mul hsA hc1 hcpos.le (by norm_num)).trans (by norm_num)) hv2
            (sq_nonneg _) (by norm_num)
      _ = _ := by ring
  have a2 : s * A * s * w ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hsA0 hs0) hw
  have a3 : s ^ 3 * B * v ^ 2 ≤ 1 / 5000 * -v := by
    calc s ^ 3 * B * v ^ 2 ≤ (2 / 21) ^ 3 * (1 / 300) * (50 * -v) :=
          mul_le_mul (mul_le_mul (pow_le_pow_left₀ hs0 hs1 3) hB1 hB0 (by norm_num)) hv2
            (sq_nonneg _) (by norm_num)
      _ ≤ _ := by linarith
  have a0 : 0 ≤ s * A * c * v ^ 2 := by positivity
  have a0' : 0 ≤ s ^ 3 * B * v ^ 2 := by positivity
  have hmul : ∀ x y : ℝ, 0 ≤ x → x ≤ y → (1 - δ) * x ≤ y := fun x y hx hxy =>
    le_trans (by nlinarith [hδ.1]) hxy
  have b1 := hmul _ _ a0 a1
  have b3 := hmul _ _ a0' a3
  have b2 : (1 - δ) * (s * A * s * w) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith [hδ.2]) a2
  linear_combination 2 * t1 + 2 * t2 + 3 * t3 + 4 * t4 + 2 * b1 + 2 * b2 + 6 * b3 +
    (39571 / 15000) * hv

/-- The auxiliary function falls while the direction turns down to the horizontal. -/
theorem deriv_turnAux_neg {δ : ℝ} (hδ : δ ∈ Icc (0 : ℝ) 1) (h500 : 1 / 500 < δ)
    (hg : turnAngle δ ∈ Icc 0 beta) : deriv turnAux δ < 0 := by
  obtain ⟨hs, hs'⟩ := sin_turnAngle_mem hg
  obtain ⟨hc, hc'⟩ := cos_turnAngle_mem hg
  have hQ' := turnSqDeriv_ge hg hδ
  have hα := hasDerivAt_turnAngle δ
  have hv := hasDerivAt_turnSpeed δ
  have hP : 0 < -turnSpeed δ := by
    have := riseSlope_pos (show 0 < δ - 1 / 500 by linarith)
    unfold turnSpeed
    linarith
  have hP' := le_turnSpeed δ
  set s := sin (turnAngle δ) with hsd
  set c := cos (turnAngle δ) with hcd
  set v := turnSpeed δ with hvd
  set w := -(50 * deriv riseSlope (δ - 1 / 500)) with hwd
  have hw : w ≤ 0 := by
    have := deriv_riseSlope_nonneg (δ - 1 / 500)
    linarith
  have hcpos : 0 < c := by linarith
  have hk : HasDerivAt (fun x => (400 * cos (turnAngle x) ^ 2)⁻¹)
      (2 * s * v / (400 * c ^ 3)) δ := by
    have h := ((hα.cos.fun_pow 2).const_mul 400).fun_inv (show 400 * c ^ 2 ≠ 0 by positivity)
    refine h.congr_deriv ?_
    simp only [← hsd, ← hcd]
    field_simp
    ring
  have hk2 : HasDerivAt
      (fun x => 2 * sin (turnAngle x) * turnSpeed x / (400 * cos (turnAngle x) ^ 3))
      ((2 * (c * v) * v + 2 * s * w) / (400 * c ^ 3) + 6 * s ^ 2 * v ^ 2 / (400 * c ^ 4)) δ := by
    have h := ((hα.sin.const_mul 2).fun_mul hv).fun_div ((hα.cos.fun_pow 3).const_mul 400)
      (show 400 * c ^ 3 ≠ 0 by positivity)
    refine h.congr_deriv ?_
    simp only [← hsd, ← hcd, ← hvd]
    field_simp
    ring
  have hQ : HasDerivAt turnSq (turnSqDeriv δ) δ := by
    refine ((hasDerivAt_id δ).add (((hasDerivAt_id δ).const_sub 1).mul hk)).congr_deriv ?_
    simp only [turnSqDeriv, ← hsd, ← hcd, ← hvd, id]
    ring
  have hQd : HasDerivAt turnSqDeriv
      (-2 * (2 * s * v / (400 * c ^ 3)) + (1 - δ) *
        ((2 * (c * v) * v + 2 * s * w) / (400 * c ^ 3) + 6 * s ^ 2 * v ^ 2 / (400 * c ^ 4))) δ := by
    refine ((hk.const_sub 1).add (((hasDerivAt_id δ).const_sub 1).mul hk2)).congr_deriv ?_
    simp only [← hsd, ← hcd, ← hvd, id]
    ring
  have hΦ : HasDerivAt turnAux
      (2 * w * c * turnSq δ + 2 * v * (-s * v) * turnSq δ + 2 * v * c * turnSqDeriv δ +
        (c * v * turnSqDeriv δ + s * (-2 * (2 * s * v / (400 * c ^ 3)) + (1 - δ) *
          ((2 * (c * v) * v + 2 * s * w) / (400 * c ^ 3) +
            6 * s ^ 2 * v ^ 2 / (400 * c ^ 4))))) δ := by
    refine ((((hv.const_mul 2).fun_mul hα.cos).fun_mul hQ).fun_add
        (hα.sin.fun_mul hQd)).congr_deriv ?_
    simp only [← hsd, ← hcd, ← hvd]
    ring
  rw [hΦ.deriv]
  refine turnAux_bound ⟨hs, hs'⟩ ⟨hc, hc'⟩ hP hP' hw hQ' hδ ?_
  unfold turnSq
  have : 0 ≤ (400 * cos (turnAngle δ) ^ 2)⁻¹ := by positivity
  exact add_nonneg hδ.1 (mul_nonneg (by linarith [hδ.2]) this)

theorem southAngle_eq_turnAngle {δ : ℝ} (h : 0 < southAngle δ) :
    southAngle =ᶠ[𝓝 δ] turnAngle := by
  filter_upwards [contDiff_southAngle.continuous.continuousAt.eventually (lt_mem_nhds h)]
    with x hx
  rw [southAngle, clamp_of_le (rise_le_of_southAngle hx.le), turnAngle]

/-- The height where the lower direction is above the horizontal. -/
theorem legHeight_south_eq {δ : ℝ} (h : 0 < southAngle δ) :
    legHeight southAngle =ᶠ[𝓝 δ] fun x => √(turnSq x) * sin (turnAngle x) := by
  filter_upwards [southAngle_eq_turnAngle h,
    contDiff_southAngle.continuous.continuousAt.eventually (lt_mem_nhds h)] with x hx hpos
  rw [legHeight_eq, ← hx, radiusSq, loopSq_of_le, turnSq, ← hx]
  · have hb := (southAngle_mem x).2
    have hc : cos (southAngle x) ^ 2 = 1 - sin (southAngle x) ^ 2 := cos_sq' _
    congr 3
    rw [← hc, mul_inv, inv_eq_one_div (400 : ℝ)]
    ring
  · have hb := ((southAngle_mem x).2).trans beta_le
    have : sin (southAngle x) ≤ 2 / 21 := (sin_le hpos.le).trans hb
    nlinarith [sin_nonneg_of_nonneg_of_le_pi hpos.le (by linarith [pi_gt_three])]

theorem turnSq_pos {δ : ℝ} (hδ : δ ∈ Icc (0 : ℝ) 1) (hg : turnAngle δ ∈ Icc 0 beta) :
    0 < turnSq δ := by
  have hc := cos_turnAngle_mem hg
  have : 0 < (400 * cos (turnAngle δ) ^ 2)⁻¹ := by
    have : 0 < cos (turnAngle δ) := by linarith [hc.1]
    positivity
  unfold turnSq
  rcases hδ.1.lt_or_eq with h | h
  · nlinarith [hδ.2]
  · subst h
    linarith

theorem hasDerivAt_legHeight_south {δ : ℝ} (hδ : δ ∈ Icc (0 : ℝ) 1) (h : 0 < southAngle δ) :
    HasDerivAt (legHeight southAngle) (turnAux δ / (2 * √(turnSq δ))) δ := by
  have he : southAngle δ = turnAngle δ := (southAngle_eq_turnAngle h).self_of_nhds
  have hg : turnAngle δ ∈ Icc 0 beta := he ▸ ⟨h.le, (southAngle_mem δ).2⟩
  have hQ0 := turnSq_pos hδ hg
  have hα := hasDerivAt_turnAngle δ
  have hcp : 0 < cos (turnAngle δ) := by linarith [(cos_turnAngle_mem hg).1]
  have hk : HasDerivAt (fun x => (400 * cos (turnAngle x) ^ 2)⁻¹)
      (2 * sin (turnAngle δ) * turnSpeed δ / (400 * cos (turnAngle δ) ^ 3)) δ := by
    refine (((hα.cos.fun_pow 2).const_mul 400).fun_inv (by positivity)).congr_deriv ?_
    field_simp
    ring
  have hQ : HasDerivAt turnSq (turnSqDeriv δ) δ := by
    refine ((hasDerivAt_id δ).add (((hasDerivAt_id δ).const_sub 1).mul hk)).congr_deriv ?_
    simp only [turnSqDeriv, id]
    ring
  refine (((hQ.sqrt hQ0.ne').mul hα.sin).congr_of_eventuallyEq
      (legHeight_south_eq h)).congr_deriv ?_
  rw [turnAux]
  have hs := sqrt_pos.2 hQ0
  field_simp
  rw [sq_sqrt hQ0.le]
  ring

theorem deriv_legHeight_south_neg_of_eq {δ : ℝ} (hδ : δ ∈ Icc (0 : ℝ) 1)
    (h : southAngle δ = 0) : deriv (legHeight southAngle) δ < 0 := by
  have h500 : 1 / 500 < δ := by
    by_contra hc
    push Not at hc
    rw [southAngle_of_le hc] at h
    linarith [beta_pos]
  have hd : DifferentiableAt ℝ (fun x => √(radiusSq x (sin (southAngle x) ^ 2))) δ := by
    refine DifferentiableAt.sqrt ?_ (radiusSq_sin_pos hδ _).ne'
    exact differentiableAt_id.add (((differentiableAt_const _).sub differentiableAt_id).mul
      (((contDiff_gauge.differentiable (by simp) _).comp δ
        (((contDiff_sin.comp contDiff_southAngle).differentiable (by simp) δ).pow 2)).inv
        (gauge_pos (sin_sq_mem (southAngle δ)).2).ne'))
  have hy : HasDerivAt (legHeight southAngle)
      (√(radiusSq δ (sin (southAngle δ) ^ 2)) * -(50 * riseSlope (δ - 1 / 500))) δ := by
    refine ((hd.hasDerivAt.mul (hasDerivAt_southAngle_of_nonneg h.ge).sin)).congr_deriv ?_
    simp [h]
  rw [hy.deriv]
  exact mul_neg_of_pos_of_neg (sqrt_pos.2 (radiusSq_sin_pos hδ _))
    (by linarith [riseSlope_pos (show 0 < δ - 1 / 500 by linarith)])

theorem southAngle_neg_of_ge {δ : ℝ} (h : 1 / 200 ≤ δ) : southAngle δ < 0 := by
  by_contra hc
  push Not at hc
  have h1 := rise_le_of_southAngle hc
  have h2 := sub_le_rise (δ - 1 / 500)
  linarith [beta_le]

/-- **The turn of the lower leg.** -/
theorem exists_turn : ∃ δt ∈ Ioo (1 / 500 : ℝ) (1 / 200),
    deriv (legHeight southAngle) δt = 0 ∧
    deriv (deriv (legHeight southAngle)) δt < 0 ∧
    (∀ δ ∈ Ico 0 δt, 0 < deriv (legHeight southAngle) δ) ∧
    (∀ δ ∈ Ioc δt 1, deriv (legHeight southAngle) δ < 0) ∧
    0 < southAngle δt ∧ legHeight southAngle δt < 1 / 50 := by
  set y := legHeight southAngle
  have hpos : ∀ δ ∈ Icc (0 : ℝ) (1 / 500), 0 < deriv y δ := fun δ hδ => by
    have hδ' : δ ∈ Icc (0 : ℝ) 1 := ⟨hδ.1, by linarith [hδ.2]⟩
    have hs : southAngle δ = beta := southAngle_of_le hδ.2
    have he := (southAngle_eq_turnAngle (δ := δ) (hs ▸ beta_pos)).self_of_nhds
    have hv : turnSpeed δ = 0 := by
      rw [turnSpeed, riseSlope_of_nonpos (by linarith [hδ.2]), mul_zero, neg_zero]
    have hQ := turnSqDeriv_ge (δ := δ) ((by rw [← he, hs]; exact ⟨beta_pos.le, le_rfl⟩)) hδ'
    have hsb : 0 < sin beta := sin_pos_of_pos_of_lt_pi beta_pos
      (by linarith [beta_le, pi_gt_three])
    rw [(hasDerivAt_legHeight_south hδ' (hs ▸ beta_pos)).deriv]
    refine div_pos ?_ (mul_pos two_pos (sqrt_pos.2
      (turnSq_pos hδ' ((by rw [← he, hs]; exact ⟨beta_pos.le, le_rfl⟩)))))
    rw [turnAux, hv, ← he, hs]
    nlinarith
  have hc : ContinuousOn (deriv y) (Icc (1 / 500) (1 / 200)) := fun δ hδ =>
    ((contDiffAt_legHeight contDiff_southAngle
      ⟨by linarith [hδ.1], by linarith [hδ.2]⟩).derivWithin (m := 0)
        (by simp) |>.continuousAt).continuousWithinAt
  obtain ⟨δt, hδt, hzero⟩ := intermediate_value_Icc' (by norm_num) hc
    (show (0 : ℝ) ∈ Icc (deriv y (1 / 200)) (deriv y (1 / 500)) from
      ⟨(deriv_legHeight_south_neg_of_neg ⟨by norm_num, by norm_num⟩
        (southAngle_neg_of_ge le_rfl)).le, (hpos _ ⟨by norm_num, le_rfl⟩).le⟩)
  have ht1 : δt ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hδt.1], by linarith [hδt.2]⟩
  have hlow : 1 / 500 < δt := hδt.1.lt_of_ne fun h => by
    subst h
    linarith [hpos _ ⟨by norm_num, le_rfl⟩]
  have hθ : 0 < southAngle δt := by
    rcases lt_trichotomy (southAngle δt) 0 with h | h | h
    · linarith [deriv_legHeight_south_neg_of_neg ht1 h]
    · linarith [deriv_legHeight_south_neg_of_eq ht1 h]
    · exact h
  have hhigh : δt < 1 / 200 := hδt.2.lt_of_ne fun h => by
    subst h
    linarith [southAngle_neg_of_ge (le_refl (1 / 200 : ℝ))]
  have hmem : ∀ δ, 1 / 500 < δ → 0 < southAngle δ →
      δ ∈ Icc (0 : ℝ) 1 ∧ turnAngle δ ∈ Icc 0 beta := fun δ h1 h2 => by
    refine ⟨⟨by linarith, ?_⟩, ?_⟩
    · by_contra hc
      linarith [southAngle_neg_of_ge (show 1 / 200 ≤ δ by linarith)]
    · rw [← (southAngle_eq_turnAngle h2).self_of_nhds]
      exact ⟨h2.le, (southAngle_mem δ).2⟩
  have hauxd : Differentiable ℝ turnSpeed := fun x => (hasDerivAt_turnSpeed x).differentiableAt
  have hauxa : Differentiable ℝ turnAngle := fun x => (hasDerivAt_turnAngle x).differentiableAt
  have haux : ∀ δ, turnAngle δ ∈ Icc 0 beta → DifferentiableAt ℝ turnAux δ := fun δ h => by
    have hcp : cos (turnAngle δ) ≠ 0 := by linarith [(cos_turnAngle_mem h).1]
    unfold turnAux turnSq turnSqDeriv
    fun_prop (disch := simp [hcp])
  have hanti : ∀ a b, 1 / 500 < a → a < b → 0 < southAngle b → turnAux b < turnAux a := by
    intro a b ha hab hb
    have hm : ∀ x ∈ Icc a b, x ∈ Icc (0 : ℝ) 1 ∧ turnAngle x ∈ Icc 0 beta := fun x hx =>
      hmem x (ha.trans_le hx.1) (hb.trans_le (antitone_southAngle hx.2))
    exact strictAntiOn_of_deriv_neg (convex_Icc a b)
      (fun x hx => (haux x (hm x hx).2).continuousAt.continuousWithinAt)
      (fun x hx => deriv_turnAux_neg (hm x (interior_subset hx)).1
        (ha.trans_le (interior_subset hx).1) (hm x (interior_subset hx)).2)
      (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab
  have hsign : ∀ δ, 1 / 500 < δ → 0 < southAngle δ →
      (0 < deriv y δ ↔ 0 < turnAux δ) ∧ (deriv y δ < 0 ↔ turnAux δ < 0) ∧
        (deriv y δ = 0 ↔ turnAux δ = 0) := by
    intro δ h1 h2
    obtain ⟨hδ, hg⟩ := hmem δ h1 h2
    have hp : 0 < 2 * √(turnSq δ) := mul_pos two_pos (sqrt_pos.2 (turnSq_pos hδ hg))
    rw [(hasDerivAt_legHeight_south hδ h2).deriv]
    exact ⟨div_pos_iff_of_pos_right hp, by simp [div_neg_iff, hp, hp.not_gt],
      div_eq_zero_iff.trans (or_iff_left hp.ne')⟩
  have haux0 : turnAux δt = 0 := (hsign δt hlow hθ).2.2.1 hzero
  refine ⟨δt, ⟨hlow, hhigh⟩, hzero, ?_, fun δ hδ => ?_, fun δ hδ => ?_, hθ, ?_⟩
  · obtain ⟨-, hg⟩ := hmem δt hlow hθ
    have hev : deriv y =ᶠ[𝓝 δt] fun x => turnAux x / (2 * √(turnSq x)) := by
      filter_upwards [contDiff_southAngle.continuous.continuousAt.eventually (lt_mem_nhds hθ),
        eventually_gt_nhds hlow] with x hx hx'
      exact (hasDerivAt_legHeight_south (hmem x hx' hx).1 hx).deriv
    have hQ := turnSq_pos ht1 hg
    have hsq : DifferentiableAt ℝ (fun x => 2 * √(turnSq x)) δt := by
      have hcp : cos (turnAngle δt) ≠ 0 := by linarith [(cos_turnAngle_mem hg).1]
      refine (DifferentiableAt.sqrt ?_ hQ.ne').const_mul 2
      unfold turnSq
      fun_prop (disch := simp [hcp])
    have hd := (haux δt hg).hasDerivAt.fun_div hsq.hasDerivAt
      (mul_pos two_pos (sqrt_pos.2 hQ)).ne'
    rw [hev.deriv_eq, hd.deriv, haux0, zero_mul, sub_zero]
    refine div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (deriv_turnAux_neg ht1 hlow hg) ?_) ?_
    · exact mul_pos two_pos (sqrt_pos.2 hQ)
    · positivity
  · rcases le_or_gt δ (1 / 500) with h | h
    · exact hpos δ ⟨hδ.1, h⟩
    · exact (hsign δ h (hθ.trans_le (antitone_southAngle hδ.2.le))).1.2
        (haux0 ▸ hanti δ δt h hδ.2 hθ)
  · have h1 : δ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hδ.1], hδ.2⟩
    rcases lt_trichotomy (southAngle δ) 0 with h | h | h
    · exact deriv_legHeight_south_neg_of_neg h1 h
    · exact deriv_legHeight_south_neg_of_eq h1 h
    · exact (hsign δ (hlow.trans hδ.1) h).2.1.2 (haux0 ▸ hanti δt δ hlow hδ.1 h)
  · have hu := sin_sq_mem (southAngle δt)
    have hR : radiusSq δt (sin (southAngle δt) ^ 2) ≤ (1 / 5) ^ 2 := by
      have hb := ((southAngle_mem δt).2).trans beta_le
      have hs := (sin_le hθ.le).trans hb
      have hs0 := sin_nonneg_of_nonneg_of_le_pi hθ.le (by linarith [pi_gt_three])
      have h34 : sin (southAngle δt) ^ 2 ≤ 1 / 2 := by nlinarith
      rw [radiusSq, loopSq_of_le (by linarith)]
      have : (1 / 20 : ℝ) ^ 2 / (1 - sin (southAngle δt) ^ 2) ≤ 1 / 200 := by
        rw [div_le_iff₀ (by linarith)]
        linarith
      nlinarith [ht1.1, ht1.2]
    show √(radiusSq δt (sin (southAngle δt) ^ 2)) * sin (southAngle δt) < 1 / 50
    have h1 : √(radiusSq δt (sin (southAngle δt) ^ 2)) ≤ 1 / 5 := by
      rw [sqrt_le_left (by norm_num)]
      exact hR
    have h2 := (sin_le hθ.le).trans (((southAngle_mem δt).2).trans beta_le)
    have h3 : 0 ≤ √(radiusSq δt (sin (southAngle δt) ^ 2)) := sqrt_nonneg _
    nlinarith

end DefectTQFT.TwoPointDisc

end
