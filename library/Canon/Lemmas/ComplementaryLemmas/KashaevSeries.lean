import Canon.KnotResurgence.Asymptotics
import Canon.Lemmas.Hyperbolic.Lobachevsky
import Canon.Lemmas.VolumeConjecture.FigureEightExpansion.Expansion
import Canon.Lemmas.VolumeConjecture.FigureEightValue

/-!
# The asymptotic series of the figure-eight knot

The values at `q = exp (2πi/N)` of the coloured Jones polynomials of the figure-eight knot grow like
`N ^ (3/2) exp (N v / 2π)` times a power series in `1/N` that begins with `3 ^ (-1/4)`, where
`v = 6 Λ(π/3)` is the hyperbolic volume of the complement.

## Main results

* `ComplementaryLemmas.KashaevSeries.exists_hasExponentialExpansion_figureEight`: the expansion to all
  orders.
-/

noncomputable section

open Filter Finset LaurentPolynomial

open scoped Manifold Real

namespace ComplementaryLemmas.KashaevSeries

/-- The factor `2 cos 2π - 2 cos (2πi/N)` of Habiro's sum is `|1 - exp (2πi/N) ^ i| ^ 2`. -/
theorem figureEightSum_one (N : ℕ) :
    VolumeConjecture.figureEightSum 1 N = ∑ n ∈ range N, ∏ k ∈ range n,
      ‖1 - Complex.exp (2 * π * Complex.I / N) ^ (k + 1)‖ ^ 2 := by
  refine sum_congr rfl fun n _ => prod_congr rfl fun k _ => ?_
  have e : Complex.exp (2 * π * Complex.I / N) ^ (k + 1) =
      Complex.exp ((2 * π * ((k + 1 : ℕ) : ℝ) / N : ℝ) * Complex.I) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [VolumeConjecture.figureEightFactor, e, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, mul_one, Real.cos_two_pi]
  linear_combination -Real.sin_sq_add_cos_sq (2 * π * ((k + 1 : ℕ) : ℝ) / N)

/-- A sequence that agrees for `N ≥ 1` with the values at `q = exp (2πi/N)` of the coloured Jones
polynomials of the figure-eight knot has an expansion
`N ^ (3/2) exp (N V / 2πi) (3 ^ (-1/4) + f₁ / N + f₂ / N ^ 2 + …)` to all orders, with
`V = i 6 Λ(π/3)`. -/
theorem exists_hasExponentialExpansion_figureEight {a : ℕ → ℂ}
    (ha : ∀ N : ℕ, N ≠ 0 → a N = eval₂ (Int.castRingHom ℂ)
      (Units.mk0 (Complex.exp (2 * π * Complex.I / N / 4)) (Complex.exp_ne_zero _))
      (ColoredJones.ofLink Knot.figureEight.toSphere N)) :
    ∃ f : PowerSeries ℂ, PowerSeries.coeff 0 f = (((3 : ℝ) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) ∧
      Kashaev.HasExponentialExpansion a
        ((6 * Hyperbolic.lobachevsky (π / 3) : ℝ) * Complex.I) f := by
  obtain ⟨κ, hκ0, hκ⟩ := VolumeConjecture.FigureEightExpansion.exists_asymptotic_expansion
  set w : ℝ := (3 : ℝ) ^ (-(1 / 4 : ℝ)) with hw
  have hw0 : 0 < w := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨PowerSeries.mk fun i => w * (κ i * (2 * π * Complex.I) ^ i), by simp [hκ0], ?_,
    fun M => ?_⟩
  · simpa [hκ0] using hw0.ne'
  obtain ⟨C, hC⟩ := hκ M
  refine Asymptotics.IsBigO.of_bound (w * C) ?_
  filter_upwards [hC, eventually_ge_atTop 1] with N hN hN1
  have hN0 : N ≠ 0 := by omega
  have hpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have h1 := VolumeConjecture.eval₂_ofLink_figureEight
    (Knot.Link.IsotopicB.refl Knot.figureEight.toSphere) one_ne_zero hN0
  rw [div_one, Complex.ofReal_natCast] at h1
  have hexp : (N : ℂ) * ((6 * Hyperbolic.lobachevsky (π / 3) : ℝ) * Complex.I) /
      (2 * π * Complex.I) = ((N * (2 * Hyperbolic.lobachevsky (π / 6) / π) : ℝ) : ℂ) := by
    have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    rw [Hyperbolic.lobachevsky_pi_div_six]
    push_cast
    field_simp
    ring
  have hcpow : (N : ℂ) ^ (3 / 2 : ℂ) = (((N : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hpos.le]
    norm_num
  have key : a N / ((N : ℂ) ^ (3 / 2 : ℂ) * Complex.exp (N *
        ((6 * Hyperbolic.lobachevsky (π / 3) : ℝ) * Complex.I) / (2 * π * Complex.I))) -
      ∑ k ∈ range M, PowerSeries.coeff k (PowerSeries.mk fun i =>
        (w : ℂ) * (κ i * (2 * π * Complex.I) ^ i)) * ((N : ℂ)⁻¹) ^ k =
      w * ((∑ n ∈ range N, ((∏ k ∈ range n,
          ‖1 - Complex.exp (2 * π * Complex.I / N) ^ (k + 1)‖ ^ 2 : ℝ) : ℂ)) /
          ((Real.exp (N * (2 * Hyperbolic.lobachevsky (π / 6) / π)) * (N : ℝ) ^ (3 / 2 : ℝ) *
            w : ℝ) : ℂ) - ∑ i ∈ range M, κ i * (2 * π * Complex.I / N) ^ i) := by
    rw [ha N hN0, h1, figureEightSum_one, hexp, hcpow, mul_sub, mul_sum]
    congr 1
    · have : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hw0.ne'
      push_cast
      field_simp
    · refine sum_congr rfl fun i _ => ?_
      rw [PowerSeries.coeff_mk, div_pow, inv_pow]
      ring
  rw [key, norm_mul, Complex.norm_real, Real.norm_of_nonneg hw0.le,
    Real.norm_of_nonneg (by positivity), mul_assoc w C]
  exact mul_le_mul_of_nonneg_left hN hw0.le

end ComplementaryLemmas.KashaevSeries
