import Canon.Lemmas.AndersenKashaev.SaddleLine
import Canon.Lemmas.StateIntegral.Band
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# The volume limit of the state integral of the figure-eight knot

As `b → 0⁺` the state integral `∫ Φ_b(x) / Φ_b(-x)` of the figure-eight knot is asymptotic to a
positive constant times `exp (-Vol / 2π b ^ 2)`, by the method of steepest descent on the line
through the saddle point.

## Main results

* `AndersenKashaev.tendsto_dilogRatioIntegral`: the asymptotics on the saddle line.
* `AndersenKashaev.tendsto_log_norm_dilogRatioIntegral`: the volume limit.
-/

open MeasureTheory Filter Topology Complex
open scoped Real ComplexConjugate

noncomputable section

namespace AndersenKashaev

/-- Complex conjugation inverts the quantum dilogarithm in its strip. -/
theorem conj_faddeevPhi {b : ℝ} (hb : 0 < b) {z : ℂ} (hz : |z.im| < (b + b⁻¹) / 2) :
    conj (faddeevPhi b z) = (faddeevPhi b (conj z))⁻¹ := by
  set c : ℝ := π * min b b⁻¹ / 2
  have h : conj (∫ t : ℝ, StateIntegral.phiKernel b z (t + c * I)) =
      -∫ t : ℝ, StateIntegral.phiKernel b (conj z) (t + c * I) := by
    rw [← integral_conj]
    have e := StateIntegral.integral_phiKernel_neg_height b c (-conj z)
    rw [neg_neg] at e
    rw [← e]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [StateIntegral.phiKernel, map_div₀, map_mul, ← exp_conj, ← sinh_conj, map_add,
      map_neg, map_ofNat, conj_ofReal, conj_I, ofReal_neg]
    ring_nf
  rw [StateIntegral.faddeevPhi_eq hb hz,
    StateIntegral.faddeevPhi_eq hb (by simpa using hz), ← exp_conj, ← exp_neg, h]

/-- The ratio integrand takes conjugate values at opposite points of a horizontal line. -/
theorem dilogRatioIntegrand_neg {b ε : ℝ} (hb : 0 < b) (hε : |ε| < (b + b⁻¹) / 2) (t : ℝ) :
    StateIntegral.dilogRatioIntegrand b ε (-t) =
      conj (StateIntegral.dilogRatioIntegrand b ε t) := by
  rw [StateIntegral.dilogRatioIntegrand, StateIntegral.dilogRatioIntegrand, map_div₀,
    conj_faddeevPhi hb (by simpa using hε), conj_faddeevPhi hb (by simpa using hε)]
  simp only [map_neg, map_add, map_mul, conj_ofReal, conj_I, mul_neg, ofReal_neg, neg_add_rev,
    neg_neg, div_eq_mul_inv, inv_inv]
  ring_nf

/-- The height `1 / 3b` of the saddle line lies in the strip. -/
theorem saddleHeight_mem {b : ℝ} (hb : 0 < b) :
    0 < 1 / (3 * b) ∧ 1 / (3 * b) < (b + b⁻¹) / 2 := by
  refine ⟨by positivity, ?_⟩
  rw [one_div, mul_inv]
  nlinarith [inv_pos.2 hb]

/-- On the left half of the saddle line the integrand is the exponential of the saddle exponent
over `b ^ 2`, up to `O(b ^ 2)` in the exponent. -/
theorem exists_dilogRatioIntegrand_saddle :
    ∃ C : ℝ, ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ t : ℝ, t ≤ 0 →
      ∃ E : ℂ, ‖E‖ ≤ C * b ^ 2 ∧ StateIntegral.dilogRatioIntegrand b (1 / (3 * b)) t =
        exp (saddleExponent (2 * π * b * t) / b ^ 2 + E) := by
  obtain ⟨C, hC⟩ := exists_faddeevPhi_semiclassical (Y := 2 * π / 3) (by linarith [Real.pi_pos])
  refine ⟨2 * C + π / 12, fun b hb hb1 t ht => ?_⟩
  have hπ := Real.pi_pos
  obtain ⟨R, hR, hΦ⟩ := hC b hb hb1 ((2 * π * b * t : ℝ) + (2 * π / 3 : ℝ) * I)
    (by simpa using mul_nonpos_of_nonneg_of_nonpos (by positivity : (0 : ℝ) ≤ 2 * π * b) ht)
    (by simp [abs_of_pos (by positivity : (0 : ℝ) < 2 * π / 3)])
  have hb' : (b : ℂ) ≠ 0 := ofReal_ne_zero.2 hb.ne'
  have hπ' : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hπ.ne'
  set x : ℂ := (t : ℂ) + (1 / (3 * b) : ℝ) * I with hx
  have ex : (((2 * π * b * t : ℝ) : ℂ) + (2 * π / 3 : ℝ) * I) / (2 * π * b) = x := by
    rw [hx]; push_cast; field_simp
  rw [ex] at hΦ
  refine ⟨2 * R - π * I * b ^ 2 / 12, ?_, ?_⟩
  · refine (norm_sub_le _ _).trans ?_
    simp only [norm_mul, norm_div, RCLike.norm_ofNat, norm_I, norm_pow, norm_real, mul_one,
      Real.norm_of_nonneg hπ.le, Real.norm_of_nonneg hb.le]
    nlinarith [hR]
  · have hzs : |(1 / (3 * b) : ℝ)| < (b + b⁻¹) / 2 := by
      rw [abs_of_pos (saddleHeight_mem hb).1]; exact (saddleHeight_mem hb).2
    rw [StateIntegral.dilogRatioIntegrand_eq hb hzs, StateIntegral.integrand, ← hx, hΦ,
      ← exp_nat_mul, ← exp_add, ← exp_add, saddleExponent]
    congr 1
    rw [hx]
    push_cast
    field_simp
    ring

/-- The integral on the saddle line is asymptotic to a positive constant times
`exp (-Vol / 2π b ^ 2)`. -/
theorem tendsto_dilogRatioIntegral :
    Tendsto (fun b : ℝ => StateIntegral.dilogRatioIntegral b (1 / (3 * b)) /
        (Real.exp (-(Hyperbolic.figureEightVolume 0 / (2 * π)) / b ^ 2) : ℝ))
      (𝓝[>] 0) (𝓝 (√(1 / √3) : ℝ)) := by
  obtain ⟨C, hC⟩ := exists_dilogRatioIntegrand_saddle
  have hπ := Real.pi_pos
  set v : ℝ := -(Hyperbolic.figureEightVolume 0 / (2 * π)) with hv
  set J : ℝ → ℝ → ℂ := fun b t =>
    StateIntegral.dilogRatioIntegrand b (1 / (3 * b)) t / (Real.exp (v / b ^ 2) : ℝ) with hJ
  set G : ℝ → ℂ := fun t => ((Real.exp (-(π * √3) * t ^ 2) : ℝ) : ℂ) with hG
  have hneg : ∀ b : ℝ, 0 < b → ∀ t : ℝ, J b (-t) = conj (J b t) := fun b hb t => by
    have hzs : |(1 / (3 * b) : ℝ)| < (b + b⁻¹) / 2 := by
      rw [abs_of_pos (saddleHeight_mem hb).1]; exact (saddleHeight_mem hb).2
    simp only [hJ, dilogRatioIntegrand_neg hb hzs, map_div₀, conj_ofReal]
  have hleft : ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ t : ℝ, t ≤ 0 →
      ∃ E : ℂ, ‖E‖ ≤ C * b ^ 2 ∧
        J b t = exp ((saddleExponent (2 * π * b * t) - saddleExponent 0) / b ^ 2 + E) :=
    fun b hb hb1 t ht => by
      obtain ⟨E, hE, h⟩ := hC b hb hb1 t ht
      refine ⟨E, hE, ?_⟩
      simp only [hJ, h, saddleExponent_zero, ofReal_exp, ← exp_sub]
      rw [hv]
      congr 1
      push_cast
      ring
  have hint : Integrable fun t : ℝ => Real.exp (|C| + π / 2) * Real.exp (-(1 / 4) * |t|) :=
    (StateIntegral.integrable_exp_neg_mul_abs (by norm_num)).const_mul _
  have hev : ∀ᶠ b : ℝ in 𝓝[>] 0, 0 < b ∧ b ≤ 1 := by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with b hb using ⟨hb.1, hb.2.le⟩
  have hbound : ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ t : ℝ,
      ‖J b t‖ ≤ Real.exp (|C| + π / 2) * Real.exp (-(1 / 4) * |t|) := by
    intro b hb hb1 t
    wlog ht : t ≤ 0 generalizing t
    · have h := this (-t) (by linarith)
      rwa [hneg b hb, RCLike.norm_conj, abs_neg] at h
    obtain ⟨E, hE, h⟩ := hleft b hb hb1 t ht
    rw [h, norm_exp, ← Real.exp_add, Real.exp_le_exp, add_re, ← ofReal_pow, div_ofReal_re,
      sub_re, abs_of_nonpos ht]
    have hE' : E.re ≤ |C| := by
      refine (re_le_norm E).trans (hE.trans ((mul_le_mul_of_nonneg_right (le_abs_self C)
        (sq_nonneg b)).trans (mul_le_of_le_one_right (abs_nonneg C) ?_)))
      exact pow_le_one₀ hb.le hb1
    have hd := re_saddleExponent_le (r := 2 * π * b * t)
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) ht)
    have hmin : 1 / (8 * π) * min ((2 * π * b * t) ^ 2) (-(2 * π * b * t)) / b ^ 2 ≥
        π / 2 * min (t ^ 2) (-t / (2 * π)) := by
      have hm : (2 * π) ^ 2 * b ^ 2 * min (t ^ 2) (-t / (2 * π)) ≤
          min ((2 * π * b * t) ^ 2) (-(2 * π * b * t)) := by
        refine le_min (le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))
          (le_of_eq (by ring))) ?_
        refine le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)) ?_
        rw [show (2 * π) ^ 2 * b ^ 2 * (-t / (2 * π)) = 2 * π * b ^ 2 * (-t) by field_simp,
          show -(2 * π * b * t) = 2 * π * b * (-t) by ring]
        refine mul_le_mul_of_nonneg_right ?_ (by linarith)
        nlinarith [mul_le_mul_of_nonneg_left hb1 (by positivity : (0 : ℝ) ≤ 2 * π * b)]
      rw [ge_iff_le, le_div_iff₀ (by positivity)]
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hm (by positivity))
      field_simp
      ring
    have hmin2 : -t / (2 * π) - 1 ≤ min (t ^ 2) (-t / (2 * π)) := by
      refine le_min ?_ (by linarith)
      have : -t / (2 * π) ≤ -t := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [Real.pi_gt_three]
      nlinarith [sq_nonneg (t + 1 / 2)]
    have h1 : ((saddleExponent (2 * π * b * t)).re - (saddleExponent 0).re) / b ^ 2 ≤
        -(π / 2 * min (t ^ 2) (-t / (2 * π))) := by
      refine (div_le_div_of_nonneg_right hd (by positivity)).trans ?_
      rw [show ∀ m : ℝ, -(1 / (8 * π)) * m / b ^ 2 = -(1 / (8 * π) * m / b ^ 2) from
        fun m => by ring]
      linarith
    have h2 : π / 2 * (-t / (2 * π) - 1) = -t / 4 - π / 2 := by field_simp; ring
    have h3 := mul_le_mul_of_nonneg_left hmin2 (by positivity : (0 : ℝ) ≤ π / 2)
    linarith
  have hpt : ∀ t : ℝ, Tendsto (fun b => J b t) (𝓝[>] 0) (𝓝 (G t)) := by
    intro t
    wlog ht : t ≤ 0 generalizing t
    · have h := ((continuous_conj.tendsto _).comp (this (-t) (by linarith)))
      rw [show conj (G (-t)) = G t by simp only [hG, conj_ofReal, neg_sq]] at h
      refine h.congr' ?_
      filter_upwards [hev] with b hb
      simp [hneg b hb.1]
    have hlim : Tendsto (fun b : ℝ => (saddleExponent (2 * π * b * t) - saddleExponent 0) /
        (b : ℂ) ^ 2) (𝓝[>] 0) (𝓝 ((-(π * √3) * t ^ 2 : ℝ) : ℂ)) := by
      have ho := isLittleO_saddleExponent.comp_tendsto
        (((continuous_const.mul continuous_id).mul continuous_const).tendsto' (0 : ℝ) 0
          (by simp) |>.mono_left nhdsWithin_le_nhds :
          Tendsto (fun b : ℝ => 2 * π * b * t) (𝓝[>] 0) (𝓝 0))
      have ho2 : (fun b : ℝ => saddleExponent (2 * π * b * t) - saddleExponent 0 +
          (√3 / (4 * π) : ℝ) * ((2 * π * b * t : ℝ) : ℂ) ^ 2) =o[𝓝[>] 0]
            fun b : ℝ => ((b ^ 2 : ℝ) : ℂ) := by
        refine ho.trans_isBigO (Asymptotics.IsBigO.of_bound ((2 * π * t) ^ 2)
          (Eventually.of_forall fun b => le_of_eq ?_))
        simp only [Function.comp_apply, Pi.mul_apply, id_eq, Real.norm_eq_abs, norm_real, abs_pow,
          sq_abs]
        ring
      have h0 := (ho2.tendsto_div_nhds_zero).add_const ((-(π * √3) * t ^ 2 : ℝ) : ℂ)
      rw [zero_add] at h0
      refine h0.congr' ?_
      filter_upwards [hev] with b hb
      have hb' : (b : ℂ) ≠ 0 := ofReal_ne_zero.2 hb.1.ne'
      have hπ' : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hπ.ne'
      push_cast
      field_simp
      ring
    choose! E hE hEq using fun b (hb : 0 < b ∧ b ≤ 1) => hleft b hb.1 hb.2 t ht
    have hE0 : Tendsto E (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' (hev.mono hE) ?_
      refine ((continuous_const.mul (continuous_id.pow 2)).tendsto' (0 : ℝ) 0 ?_).mono_left
        nhdsWithin_le_nhds
      simp
    have hfin := (continuous_exp.tendsto _).comp (hlim.add hE0)
    rw [add_zero, ← ofReal_exp] at hfin
    exact hfin.congr' (hev.mono fun b hb => (hEq b hb).symm)
  have hlimI : Tendsto (fun b => ∫ t, J b t) (𝓝[>] 0) (𝓝 (∫ t, G t)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hint
      (Eventually.of_forall hpt)
    · filter_upwards [hev] with b hb
      exact (((StateIntegral.integrable_dilogRatioIntegrand hb.1 (saddleHeight_mem hb.1).1
        (saddleHeight_mem hb.1).2).div_const _).aestronglyMeasurable)
    · filter_upwards [hev] with b hb using Eventually.of_forall (hbound b hb.1 hb.2)
  rw [hG] at hlimI
  beta_reduce at hlimI
  rw [integral_complex_ofReal, integral_gaussian, show π / (π * √3) = 1 / √3 by field_simp] at hlimI
  refine hlimI.congr fun b => ?_
  simp only [hJ, StateIntegral.dilogRatioIntegral, integral_div]

/-- The state integral of the figure-eight knot does not depend on the height of the line. -/
theorem dilogRatioIntegral_eq_saddle {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε)
    (hε' : ε < (b + b⁻¹) / 2) :
    StateIntegral.dilogRatioIntegral b ε = StateIntegral.dilogRatioIntegral b (1 / (3 * b)) := by
  rw [StateIntegral.dilogRatioIntegral_eq hb hε hε',
    StateIntegral.dilogRatioIntegral_eq hb (saddleHeight_mem hb).1 (saddleHeight_mem hb).2,
    StateIntegral.value_eq_value one_pos one_lt_two hb hε hε' (saddleHeight_mem hb).1
      (saddleHeight_mem hb).2]

/-- The volume limit: `2π b ^ 2 log |χ|` tends to minus the volume. -/
theorem tendsto_log_norm_dilogRatioIntegral {ε : ℝ → ℝ}
    (hε : ∀ b : ℝ, 0 < b → 0 < ε b ∧ ε b < (b + b⁻¹) / 2) :
    Tendsto (fun b : ℝ => 2 * π * b ^ 2 * Real.log ‖StateIntegral.dilogRatioIntegral b (ε b)‖)
      (𝓝[>] 0) (𝓝 (-Hyperbolic.figureEightVolume 0)) := by
  have hπ := Real.pi_pos
  set v : ℝ := -(Hyperbolic.figureEightVolume 0 / (2 * π)) with hv
  set c : ℝ := √(1 / √3) with hc
  have hc0 : 0 < c := by positivity
  have h := tendsto_dilogRatioIntegral.norm
  rw [norm_real, Real.norm_of_nonneg hc0.le] at h
  have hl := (Real.continuousAt_log hc0.ne').tendsto.comp h
  have hb2 : Tendsto (fun b : ℝ => 2 * π * b ^ 2) (𝓝[>] 0) (𝓝 0) :=
    ((continuous_const.mul (continuous_id.pow 2)).tendsto' (0 : ℝ) 0 (by simp)).mono_left
      nhdsWithin_le_nhds
  have hsum := (hb2.mul hl).add_const (2 * π * v)
  rw [zero_mul, zero_add, show 2 * π * v = -Hyperbolic.figureEightVolume 0 by
    rw [hv]; field_simp] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin, h.eventually (eventually_gt_nhds hc0)] with b hb hne
  obtain ⟨e1, e2⟩ := hε b hb
  rw [norm_div, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at hne
  have hb' : b ≠ 0 := ne_of_gt hb
  have hn : 0 < ‖StateIntegral.dilogRatioIntegral b (1 / (3 * b))‖ := by
    rcases div_pos_iff.1 hne with h' | h'
    · exact h'.1
    · linarith [norm_nonneg (StateIntegral.dilogRatioIntegral b (1 / (3 * b)))]
  simp only [Function.comp_apply]
  rw [norm_div, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.log_div hn.ne' (Real.exp_pos _).ne', Real.log_exp,
    dilogRatioIntegral_eq_saddle hb e1 e2]
  field_simp
  ring

end AndersenKashaev
