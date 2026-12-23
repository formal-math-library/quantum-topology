import Canon.Lemmas.ColoredJones.TorusRootOfUnity
import Canon.Lemmas.GaussSum.TorusBound
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Finset Complex LaurentPolynomial

noncomputable section

/-!
# The coloured Jones polynomials of a torus knot at roots of unity grow subexponentially

A sequence of Laurent polynomials `J N` given by the formula of Rosso–Jones and Morton for the
torus knot `T(p, q)` has values at `exp (2π i / (4 N))` that are nonzero for all large `N` and of
at most polynomial size, so that `log ‖J N‖ / N` tends to zero.

## Main results

* `ColoredJones.eventually_ne_zero_and_tendsto_of_torus_formula`: the two statements, from the
  formula as a hypothesis.
-/

namespace ColoredJones

open Filter

/-- The logarithm of a sequence squeezed between a positive constant and a quadratic polynomial,
divided by the index, tends to zero. -/
theorem tendsto_log_div_of_le_of_le {a : ℕ → ℝ} {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (h1 : ∀ᶠ N : ℕ in atTop, c ≤ a N) (h2 : ∀ᶠ N : ℕ in atTop, a N ≤ C * ((N : ℝ) + 1) ^ 2) :
    Tendsto (fun N : ℕ => Real.log (a N) / N) atTop (nhds 0) := by
  have hN : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlow : Tendsto (fun N : ℕ => Real.log c / N) atTop (nhds 0) :=
    hN.const_div_atTop (Real.log c)
  have hlog : Tendsto (fun N : ℕ => Real.log ((N : ℝ) + 1) / N) atTop (nhds 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
      (tendsto_atTop_add_const_right atTop 1 hN)
    refine h.congr fun N => ?_
    simp
  have hup : Tendsto (fun N : ℕ => Real.log C / N + 2 * (Real.log ((N : ℝ) + 1) / N)) atTop
      (nhds 0) := by
    simpa using (hN.const_div_atTop (Real.log C)).add (hlog.const_mul 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  · filter_upwards [h1, eventually_gt_atTop 0] with N hN1 hN0
    have hN0' : (0 : ℝ) < N := by exact_mod_cast hN0
    exact div_le_div_of_nonneg_right (Real.log_le_log hc hN1) hN0'.le
  · filter_upwards [h1, h2, eventually_gt_atTop 0] with N hN1 hN2 hN0
    have hN0' : (0 : ℝ) < N := by exact_mod_cast hN0
    have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have h3 : Real.log (a N) ≤ Real.log C + 2 * Real.log ((N : ℝ) + 1) := by
      have h4 := Real.log_le_log (lt_of_lt_of_le hc hN1) hN2
      rwa [Real.log_mul hC.ne' (pow_pos hpos 2).ne', Real.log_pow, Nat.cast_ofNat] at h4
    calc Real.log (a N) / N ≤ (Real.log C + 2 * Real.log ((N : ℝ) + 1)) / N :=
          div_le_div_of_nonneg_right h3 hN0'.le
      _ = Real.log C / N + 2 * (Real.log ((N : ℝ) + 1) / N) := by ring

/-- **Subexponential growth for torus knots.**  Let `p, q ≥ 2` be coprime and let `J N` be
Laurent polynomials in `T = q^{1/4}` with `[N] J N` equal to the sum of Rosso–Jones and Morton
for the torus knot `T(p, q)`.  Then the values of `J N` at `T = exp (2π i / (4 N))` are nonzero
for all large `N`, and `log ‖J N‖ / N` tends to zero. -/
theorem eventually_ne_zero_and_tendsto_of_torus_formula (p q : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hpq : Nat.Coprime p q) (J : ℕ → LaurentPolynomial ℤ)
    (hJ : ∀ N : ℕ, 1 ≤ N →
      QuantumGroup.qInt v N * J N = T ((p : ℤ) * q * ((N : ℤ) ^ 2 - 1)) *
        ∑ i ∈ Finset.range N,
          T (-(q * ((p : ℤ) * (2 * (i : ℤ) - ((N : ℤ) - 1)) ^ 2 +
              2 * (2 * (i : ℤ) - ((N : ℤ) - 1))))) *
            QuantumGroup.qInt v ((p : ℤ) * (2 * (i : ℤ) - ((N : ℤ) - 1)) + 1)) :
    (∀ᶠ N : ℕ in Filter.atTop,
        LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
          (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / N / 4)) (Complex.exp_ne_zero _))
          (J N) ≠ 0) ∧
      Filter.Tendsto
        (fun N : ℕ =>
          Real.log ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
            (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / N / 4)) (Complex.exp_ne_zero _))
            (J N)‖ / N)
        Filter.atTop (nhds 0) := by
  have hp1 : 1 ≤ p := by omega
  have hq1 : 1 ≤ q := by omega
  have hpq0 : (0 : ℝ) < (p : ℝ) * q := by positivity
  have hE := fun N (hN : 1 ≤ N) => norm_eval₂_eq_of_torus_formula hp1 hq1 hN (hJ N hN)
  have hlow : ∀ᶠ N : ℕ in atTop, 1 / (4 * (p : ℝ) * q) ≤
      ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
        (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / N / 4)) (Complex.exp_ne_zero _))
        (J N)‖ := by
    filter_upwards [GaussSum.eventually_le_norm_torusSum p q hp hq hpq, eventually_ge_atTop 1]
      with N hN5 hN1
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
    rw [(hE N hN1).2, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hN5 (hE N hN1).1]
  have hup : ∀ᶠ N : ℕ in atTop,
      ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
        (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / N / 4)) (Complex.exp_ne_zero _))
        (J N)‖ ≤ (p : ℝ) * q * ((N : ℝ) + 1) ^ 2 := by
    filter_upwards [eventually_ge_atTop 1] with N hN1
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
    rw [(hE N hN1).2, div_le_iff₀ (by positivity)]
    have h := GaussSum.norm_torusSum_le hp1 hq1 N
    nlinarith [sq_nonneg ((p : ℝ) * q * ((N : ℝ) + 1)), mul_pos hpq0 hN0]
  refine ⟨?_, tendsto_log_div_of_le_of_le (by positivity) hpq0 hlow hup⟩
  filter_upwards [hlow] with N hN h0
  rw [h0, norm_zero] at hN
  exact absurd hN (not_le.2 (by positivity))

end ColoredJones
