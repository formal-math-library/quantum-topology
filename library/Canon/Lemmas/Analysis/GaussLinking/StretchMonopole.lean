/-
The integral of the monopole potential of a vertical half-line along a curve whose heights are
stretched.
-/
import Canon.Lemmas.Analysis.GaussLinking.Monopole

/-!
# The potential of a vertical half-line for stretched heights

A curve is seen from a point in the direction `r` with the difference of heights `k`, which has one
sign. When all heights are multiplied by `S`, the integral of the monopole potential of a vertical
vector along the curve tends to zero, if the curve moves radially at the height of the point.

## Main results

* `GaussLinking.tendsto_integral_monopole_stretch`: the limit.
-/

open MeasureTheory Set Filter Topology

namespace GaussLinking

variable {δ : ℝ}

theorem monopole_vertical (δ : ℝ) (r η : ℂ) (k q : ℝ) :
    monopole (0, 0, δ) (r.re, r.im, k) (η.re, η.im, q) = δ * ((starRingEnd ℂ) r * η).im /
      (√(Complex.normSq r + k ^ 2) * (√(Complex.normSq r + k ^ 2) + δ * k)) := by
  have h1 : dot3 (r.re, r.im, k) (r.re, r.im, k) = Complex.normSq r + k ^ 2 := by
    simp only [dot3, Complex.normSq_apply]
    ring
  rw [monopole, h1]
  simp only [det3, dot3, Complex.mul_im, Complex.conj_re, Complex.conj_im, zero_mul, zero_add]
  congr 1
  ring

theorem abs_monopole_vertical_le (hδ : |δ| = 1) {r η : ℂ} {k q c : ℝ} (hk : 0 ≤ δ * k) (hc : 0 < c)
    (h : c ^ 2 ≤ Complex.normSq r + k ^ 2) :
    |monopole (0, 0, δ) (r.re, r.im, k) (η.re, η.im, q)| ≤ ‖r‖ * ‖η‖ * (c ^ 2)⁻¹ := by
  have h1 : c ≤ √(Complex.normSq r + k ^ 2) := Real.le_sqrt_of_sq_le h
  rw [monopole_vertical]
  set R := √(Complex.normSq r + k ^ 2)
  have hR : 0 < R := hc.trans_le h1
  have h2 : |((starRingEnd ℂ) r * η).im| ≤ ‖r‖ * ‖η‖ := by
    refine (Complex.abs_im_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj]
  have h3 : c ^ 2 ≤ R * (R + δ * k) := by nlinarith
  rw [abs_div, abs_mul, hδ, one_mul, abs_of_pos ((pow_pos hc 2).trans_le h3), div_eq_mul_inv]
  exact mul_le_mul h2 (inv_anti₀ (pow_pos hc 2) h3) (by positivity) (by positivity)

/-- **The potential of a vertical half-line for stretched heights.** -/
theorem tendsto_integral_monopole_stretch (hδ : |δ| = 1) {r η : ℝ → ℂ} {k : ℝ → ℝ} {q : ℝ → ℝ → ℝ}
    (hr : Continuous r) (hη : Continuous η) (hk : Continuous k) (hside : ∀ u, 0 ≤ δ * k u)
    (hne : ∀ u, k u = 0 → r u ≠ 0)
    (h0 : ∀ u, k u = 0 → ((starRingEnd ℂ) (r u) * η u).im = 0) :
    Tendsto (fun S : ℝ => ∫ u in (0 : ℝ)..1, monopole (0, 0, δ) ((r u).re, (r u).im, S * k u)
      ((η u).re, (η u).im, q S u)) atTop (𝓝 0) := by
  -- the curve keeps a distance from the point
  obtain ⟨c, hc, hsep⟩ : ∃ c > 0, ∀ u ∈ Icc (0 : ℝ) 1, c ^ 2 ≤ Complex.normSq (r u) + k u ^ 2 := by
    have h1 : Continuous fun u => Complex.normSq (r u) + k u ^ 2 :=
      (Complex.continuous_normSq.comp hr).add (hk.pow 2)
    obtain ⟨b, hb, h⟩ := isCompact_Icc.exists_forall_le' h1.continuousOn (a := 0)
      (s := Icc (0 : ℝ) 1) fun u _ => by
        rcases eq_or_ne (k u) 0 with h | h
        · have := Complex.normSq_pos.2 (hne u h)
          positivity
        · have h2 := Complex.normSq_nonneg (r u)
          positivity
    exact ⟨√b, Real.sqrt_pos.2 hb, fun u hu => by rw [Real.sq_sqrt hb.le]; exact h u hu⟩
  have h0' : 𝓝 (0 : ℝ) = 𝓝 (∫ u in (0 : ℝ)..1, (0 : ℝ)) := by simp
  rw [h0']
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume)
    (fun u => ‖r u‖ * ‖η u‖ * (c ^ 2)⁻¹) (Eventually.of_forall fun S => ?_) ?_
    (Continuous.intervalIntegrable (by fun_prop) _ _) (ae_of_all _ fun u _ => ?_)
  · simp only [monopole_vertical]
    have h1 : Continuous fun u => √(Complex.normSq (r u) + (S * k u) ^ 2) :=
      ((Complex.continuous_normSq.comp hr).add ((continuous_const.mul hk).pow 2)).sqrt
    exact ((continuous_const.mul (Complex.continuous_im.comp
      ((Complex.continuous_conj.comp hr).mul hη))).measurable.div
      (h1.mul (h1.add (continuous_const.mul (continuous_const.mul hk)))).measurable)
      |>.aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop 1] with S hS
    refine ae_of_all _ fun u hu => ?_
    rw [uIoc_of_le zero_le_one] at hu
    refine abs_monopole_vertical_le hδ ?_ hc ((hsep u (Ioc_subset_Icc_self hu)).trans ?_)
    · rw [mul_left_comm]
      exact mul_nonneg (zero_le_one.trans hS) (hside u)
    · have h1 : 1 ≤ S ^ 2 := one_le_pow₀ hS
      rw [mul_pow]
      exact add_le_add_right (le_mul_of_one_le_left (sq_nonneg _) h1) _
  · rcases eq_or_ne (k u) 0 with h | h
    · simp only [monopole_vertical, h0 u h, mul_zero, zero_div]
      exact tendsto_const_nhds
    · have h1 : Tendsto (fun S : ℝ => ‖r u‖ * ‖η u‖ * ((S * |k u|) ^ 2)⁻¹) atTop (𝓝 0) := by
        rw [← mul_zero (‖r u‖ * ‖η u‖)]
        exact (tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop two_ne_zero).comp
          (tendsto_id.atTop_mul_const (abs_pos.2 h)))).const_mul _
      refine squeeze_zero_norm' ?_ h1
      filter_upwards [eventually_ge_atTop 1] with S hS
      have hS0 := one_pos.trans_le hS
      refine abs_monopole_vertical_le hδ ?_ (mul_pos hS0 (abs_pos.2 h)) ?_
      · rw [mul_left_comm]
        exact mul_nonneg hS0.le (hside u)
      · rw [mul_pow, sq_abs, ← mul_pow]
        exact le_add_of_nonneg_left (Complex.normSq_nonneg _)

end GaussLinking
