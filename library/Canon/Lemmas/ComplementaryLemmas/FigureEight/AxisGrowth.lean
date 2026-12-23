import Canon.Lemmas.ComplementaryLemmas.FigureEight.Saddle
import Mathlib.NumberTheory.ZetaValues

/-!
# The rate of the terms of Habiro's sum on the imaginary axis

The rate of the terms of Habiro's sum for the figure-eight knot at the saddle, times `u + 2πi`, is a
holomorphic function of `u` for small `u` with `Re u > 0`.  Its extension to a neighbourhood of the
origin is computed here on the imaginary axis: at `u = iv` its real part is `-πv`, and its imaginary
part is the value of the volume function of the knot, a sum of two values of the Lobachevsky
function.

## Main results

* `ComplementaryLemmas.FigureEight.growth_mul_I`: the value at `iv`.
* `ComplementaryLemmas.FigureEight.exists_potential_mul_I`: the extension has this value.
-/

open Complex Filter Topology
open scoped Real

namespace ComplementaryLemmas.FigureEight

/-- The second Bernoulli polynomial. -/
theorem eval_bernoulli_two (x : ℝ) :
    (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli 2)).eval x = x ^ 2 - x + 1 / 6 := by
  simp [Polynomial.bernoulli, Finset.sum_range_succ]
  ring

/-- The dilogarithm on the unit circle. -/
theorem expDilog_mul_I {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 2 * π) :
    expDilog (x * I) = ((π ^ 2 / 6 - π * x / 2 + x ^ 2 / 4 : ℝ) : ℂ) -
      ((2 * Hyperbolic.lobachevsky (x / 2) : ℝ) : ℂ) * I := by
  have hπ := Real.pi_pos
  have h2 := hasSum_one_div_nat_pow_mul_cos one_ne_zero (x := x / (2 * π))
    ⟨by positivity, (div_le_one (by positivity)).2 h1⟩
  simp only [mul_one, eval_bernoulli_two] at h2
  have h3 := (Hyperbolic.hasSum_lobachevsky (x / 2)).mul_left 2
  have h4 := (hasSum_nat_add_iff' 1).2
    ((hasSum_ofReal.2 h2).sub ((hasSum_ofReal.2 h3).mul_right I))
  have hs : Summable fun m : ℕ => 1 / ((m : ℝ) + 1) ^ 2 := by
    simpa using (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
  have h5 : HasSum (fun m : ℕ => exp (-(((m : ℂ) + 1) * (x * I))) / ((m : ℂ) + 1) ^ 2)
      (expDilog (x * I)) :=
    (Summable.of_norm_bounded hs fun m => by
      rw [norm_div, norm_pow, norm_natCast_add_one, norm_exp_neg_mul]
      simp).hasSum
  have h6 : ∀ m : ℕ, exp (-(((m : ℂ) + 1) * (x * I))) / ((m : ℂ) + 1) ^ 2 =
      ((1 / ((m + 1 : ℕ) : ℝ) ^ 2 * Real.cos (2 * π * (m + 1 : ℕ) * (x / (2 * π))) : ℝ) : ℂ) -
        ((2 * (Real.sin (2 * (m + 1 : ℕ) * (x / 2)) / (2 * ((m + 1 : ℕ) : ℝ) ^ 2)) : ℝ) : ℂ) *
          I := by
    intro m
    have e1 : 2 * π * (m + 1 : ℕ) * (x / (2 * π)) = (m + 1) * x := by
      push_cast
      field_simp
    have e2 : 2 * (m + 1 : ℕ) * (x / 2) = (m + 1) * x := by
      push_cast
      ring
    have h7 := natCast_add_one_ne_zero m
    rw [e1, e2, show -(((m : ℂ) + 1) * (x * I)) = -((m + 1) * x) * I by ring, exp_mul_I, cos_neg,
      sin_neg]
    push_cast
    field_simp
    ring
  rw [h5.unique ((funext h6) ▸ h4)]
  simp
  field_simp
  ring

/-- The saddle on the imaginary axis. -/
theorem saddleAngle_mul_I {v : ℝ} (hv : |v| ≤ 1) :
    saddleAngle (v * I) = ((2 * π - Real.arccos (Real.cos v - 1 / 2) : ℝ) : ℂ) * I := by
  have h1 := Real.one_sub_sq_div_two_le_cos (x := v)
  have h2 := Real.cos_le_one v
  have h3 : v ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg v) hv
  have hc : 0 < 1 - (Real.cos v - 1 / 2) ^ 2 := by nlinarith
  have h4 := saddleExp_eq_of_real hc (u := v * I) (by rw [cosh_mul_I]; push_cast; ring)
  have h5 : saddleExp (v * I) = exp (-(Real.arccos (Real.cos v - 1 / 2)) * I) := by
    rw [h4, ← ofReal_neg, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg,
      Real.cos_arccos (by linarith) (by linarith), Real.sin_arccos]
    push_cast
    ring
  have h6 := Real.arccos_nonneg (Real.cos v - 1 / 2)
  have h7 : Real.arccos (Real.cos v - 1 / 2) < π :=
    (Real.arccos_le_pi _).lt_of_ne fun h => by
      have h8 := Real.cos_arccos (x := Real.cos v - 1 / 2) (by linarith) (by linarith)
      rw [h, Real.cos_pi] at h8
      linarith
  rw [saddleAngle, h5, log_exp]
  · push_cast
    ring
  · simpa using h7
  · simp
    linarith [Real.pi_pos]

/-- The rate at the saddle on the imaginary axis. -/
theorem growth_mul_I {v : ℝ} (hv : |v| ≤ 1) :
    growth (v * I) = -((π * v : ℝ) : ℂ) +
      ((2 * (Hyperbolic.lobachevsky (Real.arccos (Real.cos v - 1 / 2) / 2 + v / 2) +
        Hyperbolic.lobachevsky (Real.arccos (Real.cos v - 1 / 2) / 2 - v / 2)) : ℝ) : ℂ) * I := by
  have hπ := Real.pi_gt_three
  have hα : |v| ≤ Real.arccos (Real.cos v - 1 / 2) := by
    have h := Real.arccos_le_arccos (show Real.cos v - 1 / 2 ≤ Real.cos |v| by
      rw [Real.cos_abs]; linarith)
    rwa [Real.arccos_cos (abs_nonneg v) (by linarith)] at h
  have hα' := Real.arccos_le_pi (Real.cos v - 1 / 2)
  obtain ⟨hv1, hv2⟩ := abs_le.1 hv
  obtain ⟨hv3, hv4⟩ := abs_le.1 hα
  rw [growth, saddleAngle_mul_I hv]
  set α := Real.arccos (Real.cos v - 1 / 2)
  have h1 := expDilog_mul_I (x := 2 * π - α + v) (by linarith) (by linarith)
  have h2 := expDilog_mul_I (x := 2 * π - α - v) (by linarith) (by linarith)
  have h3 := expDilog_sub (2 * π - α - v)
  rw [show (2 * π - α + v) / 2 = π - (α / 2 - v / 2) by ring, Hyperbolic.lobachevsky_pi_sub] at h1
  rw [show (2 * π - α - v) / 2 = π - (α / 2 + v / 2) by ring, Hyperbolic.lobachevsky_pi_sub]
    at h2 h3
  rw [show (v * I + ((2 * π - α : ℝ) : ℂ) * I) = ((2 * π - α + v : ℝ) : ℂ) * I by push_cast; ring,
    show (v * I - ((2 * π - α : ℝ) : ℂ) * I) = -(((2 * π - α - v : ℝ) : ℂ) * I) by push_cast; ring,
    h1, ← sub_sub_cancel (expDilog (((2 * π - α - v : ℝ) : ℂ) * I))
      (expDilog (-(((2 * π - α - v : ℝ) : ℂ) * I))), h3, h2]
  push_cast
  linear_combination (v * (2 * π - α) : ℂ) * I_sq

/-- The extension of the rate to a neighbourhood of the origin, with its values on the imaginary
axis. -/
theorem exists_potential_mul_I : ∃ ε > 0, ∃ G : ℂ → ℂ,
    (∀ u, ‖u‖ < ε → HasDerivAt G (growthSlope u) u) ∧
    G 0 = ((6 * Hyperbolic.lobachevsky (π / 3) : ℝ) : ℂ) * I ∧
    (∀ u, ‖u‖ < ε → 0 < u.re → G u = growth u) ∧
      ∀ v : ℝ, |v| < ε → G (v * I) = growth (v * I) := by
  obtain ⟨ε₁, hε₁, G, hG, hG0, hGu⟩ := exists_potential
  obtain ⟨ε₂, hε₂, h2⟩ := exists_abs_re_saddleAngle_le
  obtain ⟨ε₃, hε₃, h3⟩ := Metric.eventually_nhds_iff_ball.1
    analyticAt_saddleAngle.eventually_analyticAt
  refine ⟨min ε₁ (min ε₂ ε₃), by positivity, G, fun u hu => hG u (hu.trans_le (min_le_left _ _)),
    hG0, fun u hu => hGu u (hu.trans_le (min_le_left _ _)), fun v hv => ?_⟩
  have hv' : ‖(v * I : ℂ)‖ < min ε₁ (min ε₂ ε₃) := by simpa using hv
  have ht : Tendsto (fun t : ℝ => (v * I + t : ℂ)) (𝓝[>] 0) (𝓝 (v * I)) := by
    have h : Continuous fun t : ℝ => (v * I + t : ℂ) := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  have hb : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖(v * I + t : ℂ)‖ < min ε₁ (min ε₂ ε₃) ∧
      0 < (v * I + t : ℂ).re := by
    filter_upwards [ht.norm.eventually_lt_const hv', self_mem_nhdsWithin] with t h1 h2
    exact ⟨h1, by simpa using h2⟩
  have hre : ∀ u : ℂ, ‖u‖ < min ε₁ (min ε₂ ε₃) → 0 ≤ u.re →
      0 ≤ (u + saddleAngle u).re ∧ 0 ≤ (u - saddleAngle u).re := fun u hu hu0 => by
    have h := abs_le.1 (h2 u (hu.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
    rw [abs_of_nonneg hu0] at h
    rw [add_re, sub_re]
    constructor <;> linarith
  have hs : Tendsto (fun t : ℝ => saddleAngle (v * I + t)) (𝓝[>] 0) (𝓝 (saddleAngle (v * I))) :=
    (h3 _ (mem_ball_zero_iff.2 (hv'.trans_le
      ((min_le_right _ _).trans (min_le_right _ _))))).continuousAt.tendsto.comp ht
  have h0 := hre (v * I) hv' (by simp)
  have hlim : Tendsto (fun t : ℝ => growth (v * I + t)) (𝓝[>] 0) (𝓝 (growth (v * I))) :=
    (ht.mul hs).add (((continuousOn_expDilog _ h0.1).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨ht.add hs, hb.mono fun t h => (hre _ h.1 h.2.le).1⟩)).sub
        ((continuousOn_expDilog _ h0.2).tendsto.comp (tendsto_nhdsWithin_iff.2
          ⟨ht.sub hs, hb.mono fun t h => (hre _ h.1 h.2.le).2⟩)))
  refine tendsto_nhds_unique
    ((hG _ (hv'.trans_le (min_le_left _ _))).continuousAt.tendsto.comp ht) (hlim.congr' ?_)
  filter_upwards [hb] with t h
  exact (hGu _ (h.1.trans_le (min_le_left _ _)) h.2).symm

end ComplementaryLemmas.FigureEight
