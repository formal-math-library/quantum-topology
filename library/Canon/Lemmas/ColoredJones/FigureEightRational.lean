/-
The coloured Jones polynomials of the figure-eight knot at the parameters `2πi/n`.
-/
import Canon.Lemmas.ColoredJones.FigureEightExplicit
import Canon.Lemmas.Hyperbolic.Lobachevsky

/-!
# The exceptional parameters of the figure-eight knot

The values at `q = exp ((u + 2πi)/N)` of the `N`-th coloured Jones polynomials of the figure-eight
knot grow exponentially for most small `u`, but not for `u = 2πi/n`: for `N = (n + 1) m` the number
`q` is a root of unity of order `n m < N`, and the value is that of the `m`-th polynomial at
`exp (u/m)`, which stays near `1`.  So a limit of `log J_N / N` at `u = 2πi/n` has the real part
`0`, while at `u = 0` it is positive.

## Main results

* `ComplementaryLemmas.ColoredJones.figureEight_sum_prod_eq`: where `q ^ N = q ^ m` and `m ≤ N`, the `N`-th
  and the `m`-th coloured Jones polynomial of the figure-eight knot have the same value.
* `ComplementaryLemmas.ColoredJones.re_eq_zero_of_isLogLimit_two_pi_I_div`,
  `ComplementaryLemmas.ColoredJones.im_eq_zero_of_isDeformedLimit_two_pi_I_div`: for `n ≥ 26` a limit `L` at
  `u = 2πi/n` is purely imaginary, so that `(u + 2πi) L` is real.
* `ComplementaryLemmas.ColoredJones.not_continuousAt_of_isDeformedLimit`: a function with the values
  `(u + 2πi) L(u)` on a neighbourhood of `0` is not continuous at `0`.
-/

open Filter Topology
open scoped Manifold

namespace ComplementaryLemmas.ColoredJones

open _root_.ColoredJones

/-- Where `q ^ N = q ^ m` with `0 < m ≤ N`, the sums of Habiro's formula for `N` and for `m` have
the same value: the terms of the first agree with those of the second up to the `m`-th one, and the
others contain the factor `1 - q ^ (-m + m) = 0`. -/
theorem figureEight_sum_prod_eq {q : ℂ} (hq : q ≠ 0) {m N : ℕ} (hm : 0 < m) (hmN : m ≤ N)
    (h : q ^ N = q ^ m) :
    (∑ j ∈ Finset.range N, q ^ (j * N) *
        ∏ k ∈ Finset.Icc 1 j, (1 - q ^ (-(N : ℤ) - k)) * (1 - q ^ (-(N : ℤ) + k))) =
      ∑ j ∈ Finset.range m, q ^ (j * m) *
        ∏ k ∈ Finset.Icc 1 j, (1 - q ^ (-(m : ℤ) - k)) * (1 - q ^ (-(m : ℤ) + k)) := by
  have hz : q ^ (-(N : ℤ)) = q ^ (-(m : ℤ)) := by
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, h]
  have hterm : ∀ j : ℕ, (q ^ (j * N) *
      ∏ k ∈ Finset.Icc 1 j, (1 - q ^ (-(N : ℤ) - k)) * (1 - q ^ (-(N : ℤ) + k))) =
      q ^ (j * m) *
        ∏ k ∈ Finset.Icc 1 j, (1 - q ^ (-(m : ℤ) - k)) * (1 - q ^ (-(m : ℤ) + k)) := fun j => by
    rw [mul_comm j N, mul_comm j m, pow_mul, pow_mul, h]
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [zpow_sub₀ hq, zpow_add₀ hq, zpow_sub₀ hq, zpow_add₀ hq, hz]
  rw [Finset.sum_congr rfl fun j _ => hterm j]
  refine (Finset.sum_subset (Finset.range_mono hmN) fun j _ hj => ?_).symm
  have hj' : m ≤ j := not_lt.1 fun hlt => hj (Finset.mem_range.2 hlt)
  rw [Finset.prod_eq_zero (Finset.mem_Icc.2 ⟨hm, hj'⟩), mul_zero]
  rw [neg_add_cancel, zpow_zero, sub_self, mul_zero]

/-- For `n ≥ 26` the limit of `log J_N / N` at the parameter `u = 2πi/n`, where it exists, is purely
imaginary: along the multiples `N` of `n + 1` the values `J_N` stay near `1`. -/
theorem re_eq_zero_of_isLogLimit_two_pi_I_div {n : ℕ} (hn : 26 ≤ n) {L : ℂ}
    (hL : IsDeformedLimit.IsLogLimit
      (fun N : ℕ => ∑ j ∈ Finset.range N,
        Complex.exp ((2 * Real.pi * Complex.I / n + 2 * Real.pi * Complex.I) / N) ^ (j * N) *
          ∏ k ∈ Finset.Icc 1 j,
            (1 - Complex.exp ((2 * Real.pi * Complex.I / n + 2 * Real.pi * Complex.I) / N) ^
              (-(N : ℤ) - k)) *
            (1 - Complex.exp ((2 * Real.pi * Complex.I / n + 2 * Real.pi * Complex.I) / N) ^
              (-(N : ℤ) + k))) L) : L.re = 0 := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  set ε : ℂ := 2 * Real.pi * Complex.I / n with hε
  set z : ℕ → ℂ := fun N : ℕ => ∑ j ∈ Finset.range N,
    Complex.exp ((ε + 2 * Real.pi * Complex.I) / N) ^ (j * N) *
      ∏ k ∈ Finset.Icc 1 j,
        (1 - Complex.exp ((ε + 2 * Real.pi * Complex.I) / N) ^ (-(N : ℤ) - k)) *
          (1 - Complex.exp ((ε + 2 * Real.pi * Complex.I) / N) ^ (-(N : ℤ) + k)) with hz
  have hεn : ‖ε‖ ≤ 1 / 4 := by
    have h26 : (26 : ℝ) ≤ n := by exact_mod_cast hn
    rw [hε, norm_div, norm_mul, norm_mul, Complex.norm_I, Complex.norm_natCast, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one, div_le_iff₀ (by linarith)]
    norm_num
    linarith [Real.pi_lt_d2]
  -- the values along the multiples of `n + 1`
  have hnear : ∀ m : ℕ, m ≠ 0 → ‖z ((n + 1) * m) - 1‖ ≤ 1 / 3 := fun m hm => by
    have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm
    have e : (ε + 2 * Real.pi * Complex.I) / (((n + 1) * m : ℕ) : ℂ) = ε / m := by
      rw [hε]
      push_cast
      field_simp
      ring
    have hpow : Complex.exp (ε / m) ^ ((n + 1) * m) = Complex.exp (ε / m) ^ m := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
      have h1 : (((n + 1) * m : ℕ) : ℂ) * (ε / m) = m * (ε / m) + 2 * Real.pi * Complex.I := by
        rw [hε]
        push_cast
        field_simp
        ring
      rw [h1, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have h2 : z ((n + 1) * m) = ∑ j ∈ Finset.range m, Complex.exp (ε / m) ^ (j * m) *
        ∏ k ∈ Finset.Icc 1 j, (1 - Complex.exp (ε / m) ^ (-(m : ℤ) - k)) *
          (1 - Complex.exp (ε / m) ^ (-(m : ℤ) + k)) := by
      simp only [hz, e]
      exact figureEight_sum_prod_eq (Complex.exp_ne_zero _) (Nat.pos_of_ne_zero hm)
        (Nat.le_mul_of_pos_left m (Nat.succ_pos n)) hpow
    rw [h2]
    exact norm_figureEight_sum_prod_sub_one_le hεn hm
  have hlim := Complex.tendsto_log_norm_of_tendsto_sum_log_div hL.1 hL.2
  have hsub : Tendsto (fun m : ℕ => (n + 1) * m) atTop atTop :=
    tendsto_id.const_mul_atTop' (Nat.succ_pos n)
  refine tendsto_nhds_unique (hlim.comp hsub) ?_
  refine squeeze_zero_norm' ?_ ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp hsub)
  filter_upwards [eventually_ne_atTop 0] with m hm
  have h1 := hnear m hm
  have hlo : 2 / 3 ≤ ‖z ((n + 1) * m)‖ := by
    have := norm_sub_norm_le (1 : ℂ) (z ((n + 1) * m))
    rw [norm_one, norm_sub_rev] at this
    linarith
  have hhi : ‖z ((n + 1) * m)‖ ≤ 4 / 3 := by
    have := norm_sub_norm_le (z ((n + 1) * m)) (1 : ℂ)
    rw [norm_one] at this
    linarith
  have hpos : 0 < ‖z ((n + 1) * m)‖ := by linarith
  have hlog1 : Real.log ‖z ((n + 1) * m)‖ ≤ 1 := by
    have := Real.log_le_sub_one_of_pos hpos
    linarith
  have hlog2 : -1 ≤ Real.log ‖z ((n + 1) * m)‖ := by
    have := Real.one_sub_inv_le_log_of_pos hpos
    have h3 : (‖z ((n + 1) * m)‖)⁻¹ ≤ (2 / 3 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hlo
    norm_num at h3
    linarith
  rw [Function.comp_apply, Function.comp_apply, Real.norm_eq_abs, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (abs_le.2 ⟨hlog2, hlog1⟩) (Nat.cast_nonneg _)

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- For a knot `K` of the 3-sphere isotopic to the figure-eight knot, `n ≥ 26` and `u = 2πi/n`, the
number `(u + 2πi) L` is real for a `u`-deformed limit `L` of the coloured Jones polynomials of
`K`. -/
theorem im_eq_zero_of_isDeformedLimit_two_pi_I_div (hK : K.IsotopicB Knot.figureEight.toSphere)
    {n : ℕ} (hn : 26 ≤ n) {L : ℂ} (hL : IsDeformedLimit K (2 * Real.pi * Complex.I / n) L) :
    ((2 * Real.pi * Complex.I / n + 2 * Real.pi * Complex.I) * L).im = 0 := by
  have e : deformedValue K (2 * Real.pi * Complex.I / n) = fun N : ℕ => ∑ j ∈ Finset.range N,
      Complex.exp ((2 * Real.pi * Complex.I / n + 2 * Real.pi * Complex.I) / N) ^ (j * N) *
        ∏ k ∈ Finset.Icc 1 j,
          (1 - Complex.exp ((2 * Real.pi * Complex.I / n + 2 * Real.pi * Complex.I) / N) ^
            (-(N : ℤ) - k)) *
          (1 - Complex.exp ((2 * Real.pi * Complex.I / n + 2 * Real.pi * Complex.I) / N) ^
            (-(N : ℤ) + k)) :=
    funext fun N => eval₂_ofLink_figureEight_eq_sum_prod hK N _
  rw [IsDeformedLimit, e] at hL
  have e2 : (2 * Real.pi * Complex.I / n + 2 * Real.pi * Complex.I : ℂ) =
      ((2 * Real.pi / n + 2 * Real.pi : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [e2, Complex.mul_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_re,
    re_eq_zero_of_isLogLimit_two_pi_I_div hn hL]
  ring

/-- For a knot `K` of the 3-sphere isotopic to the figure-eight knot, a function `H` with the values
`(u + 2πi) L(u)` at all parameters near `0`, where `L(u)` is the `u`-deformed limit, is not
continuous at `0`: it has real values at the parameters `2πi/n`, and the value at `0` is `i` times
the volume of the complement. -/
theorem not_continuousAt_of_isDeformedLimit (hK : K.IsotopicB Knot.figureEight.toSphere)
    {H : ℂ → ℂ} (hH : ∀ᶠ w in 𝓝 0, ∃ L : ℂ, IsDeformedLimit K w L ∧
      H w = (w + 2 * Real.pi * Complex.I) * L) : ¬ ContinuousAt H 0 := by
  intro hc
  have hlim : Tendsto (fun n : ℕ => (2 * Real.pi * Complex.I / n : ℂ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have h1 : Tendsto (fun n : ℕ => (H (2 * Real.pi * Complex.I / n)).im) atTop (𝓝 (H 0).im) :=
    (Complex.continuous_im.tendsto _).comp (hc.tendsto.comp hlim)
  have h2 : Tendsto (fun n : ℕ => (H (2 * Real.pi * Complex.I / n)).im) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hlim.eventually hH, eventually_ge_atTop 26] with n ⟨L, hL, hHL⟩ hn
    rw [hHL, im_eq_zero_of_isDeformedLimit_two_pi_I_div hK hn hL]
  obtain ⟨L, hL, h0⟩ := hH.self_of_nhds
  have hL0 : L = ((6 * Hyperbolic.lobachevsky (Real.pi / 3) / (2 * Real.pi) : ℝ) : ℂ) :=
    tendsto_nhds_unique hL.2 (isDeformedLimit_figureEight_zero hK).2
  have h3 := tendsto_nhds_unique h1 h2
  have e : (0 + 2 * Real.pi * Complex.I : ℂ) = ((2 * Real.pi : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h0, hL0, e, Complex.mul_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, mul_one, mul_div_cancel₀ _ (by positivity)] at h3
  linarith [Hyperbolic.six_mul_lobachevsky_pi_div_three_bounds.1]

end ComplementaryLemmas.ColoredJones
