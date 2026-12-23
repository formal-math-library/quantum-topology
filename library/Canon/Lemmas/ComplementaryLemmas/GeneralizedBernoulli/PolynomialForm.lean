import Canon.NumberTheory.ModularForms.EisensteinSeries.DirichletCharacter
import Mathlib.NumberTheory.BernoulliPolynomials

/-!
# Generalised Bernoulli numbers as sums of values of Bernoulli polynomials

For a Dirichlet character `χ` modulo `N ≠ 0`, the number `B_{n,χ}` is `N ^ (n - 1)` times the sum of
`χ(a) B_n(a / N)` over `a = 1, …, N`.

## Main results

* `ComplementaryLemmas.GeneralizedBernoulli.bernoulli_eq_sum`: this formula.
-/

open Finset PowerSeries

namespace ComplementaryLemmas.GeneralizedBernoulli

variable {N : ℕ}

/-- The power series `(e^{Nx} - 1) / x`, whose inverse is used in the generating function. -/
noncomputable def expSubOneDivX (N : ℕ) : ℂ⟦X⟧ :=
  mk fun n => (N : ℂ) ^ (n + 1) / (n + 1).factorial

/-- `x` times the power series `(e^{Nx} - 1) / x`. -/
theorem X_mul_expSubOneDivX (N : ℕ) :
    X * expSubOneDivX N = rescale (N : ℂ) (exp ℂ) - 1 := by
  ext n
  cases n with
  | zero =>
    rw [coeff_zero_X_mul, map_sub, coeff_rescale, coeff_exp]
    simp
  | succ n => simp [expSubOneDivX, coeff_succ_X_mul, coeff_one, coeff_exp, div_eq_mul_inv]

/-- The constant term of `(e^{Nx} - 1) / x` is `N`. -/
theorem constantCoeff_expSubOneDivX (N : ℕ) : constantCoeff (expSubOneDivX N) = N := by
  rw [← coeff_zero_eq_constantCoeff_apply, expSubOneDivX, coeff_mk]
  simp

/-- The generating function of the values of the Bernoulli polynomials at `a / N`. -/
theorem rescale_exp_mul_inv (hN : N ≠ 0) (a : ℂ) :
    rescale a (exp ℂ) * (expSubOneDivX N)⁻¹ =
      C (N : ℂ)⁻¹ * rescale (N : ℂ) (mk fun n => Polynomial.aeval (a / N)
        ((1 / n.factorial : ℚ) • Polynomial.bernoulli n)) := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have h0 : constantCoeff (expSubOneDivX N) ≠ 0 := by rwa [constantCoeff_expSubOneDivX]
  have h := congrArg (rescale (N : ℂ)) (Polynomial.bernoulli_generating_function (a / N : ℂ))
  rw [map_mul, map_sub, map_one, map_mul, rescale_X, rescale_rescale, ← X_mul_expSubOneDivX,
    div_mul_cancel₀ _ hN', mul_left_comm, mul_comm (C (N : ℂ)), mul_assoc] at h
  have h' := mul_left_cancel₀ X_ne_zero h
  symm
  rw [PowerSeries.eq_mul_inv_iff_mul_eq h0, mul_assoc, h', ← mul_assoc, ← map_mul,
    inv_mul_cancel₀ hN', map_one, one_mul]

/-- `B_{n,χ}` is `N ^ (n - 1)` times the sum of the `χ(a) B_n(a / N)`. -/
theorem bernoulli_eq_sum_range (hN : N ≠ 0) (χ : DirichletCharacter ℂ N) (n : ℕ) :
    χ.bernoulli n = (N : ℂ)⁻¹ * N ^ n * ∑ a ∈ range N, χ ((a + 1 : ℕ) : ZMod N) *
      Polynomial.aeval (((a + 1 : ℕ) : ℂ) / N) (Polynomial.bernoulli n) := by
  have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  have e : χ.bernoulli n = n.factorial * coeff n ((∑ a ∈ range N, χ ((a + 1 : ℕ) : ZMod N) •
      rescale ((a + 1 : ℕ) : ℂ) (exp ℂ)) * (expSubOneDivX N)⁻¹) := rfl
  rw [e, sum_mul, map_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [smul_mul_assoc, rescale_exp_mul_inv hN, coeff_smul, coeff_C_mul, coeff_rescale, coeff_mk,
    map_smul, smul_eq_mul, Rat.smul_def]
  push_cast
  field_simp

/-- The generalised Bernoulli numbers of all characters modulo `N` are combinations of the values of
the character with the same rational coefficients. -/
theorem exists_bernoulli_eq_sum (hN : N ≠ 0) (n : ℕ) : ∃ q : ℕ → ℚ, ∀ χ : DirichletCharacter ℂ N,
    χ.bernoulli n = ∑ a ∈ range N, χ ((a + 1 : ℕ) : ZMod N) * q a := by
  refine ⟨fun a => (N : ℚ)⁻¹ * N ^ n * Polynomial.aeval (((a + 1 : ℕ) : ℚ) / N)
    (Polynomial.bernoulli n), fun χ => ?_⟩
  rw [bernoulli_eq_sum_range hN, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  have e := Polynomial.aeval_algebraMap_apply ℂ (((a + 1 : ℕ) : ℚ) / N) (Polynomial.bernoulli n)
  rw [eq_ratCast, eq_ratCast, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast] at e
  rw [e]
  push_cast
  ring

/-- A sum over the classes modulo `N` is the sum over the representatives `0, …, N - 1`. -/
theorem sum_zmod_eq_sum_range [NeZero N] {A : Type*} [AddCommMonoid A] (f : ZMod N → ℕ → A) :
    ∑ j : ZMod N, f j j.val = ∑ a ∈ range N, f a a :=
  sum_bij (fun j _ => j.val) (fun j _ => mem_range.2 j.val_lt)
    (fun _ _ _ _ h => ZMod.val_injective N h)
    (fun a ha => ⟨a, mem_univ _, ZMod.val_cast_of_lt (mem_range.1 ha)⟩)
    (fun j _ => by rw [ZMod.natCast_zmod_val])

/-- A sum over the representatives `1, …, N` is the sum over the classes modulo `N`, if the class of
zero does not contribute. -/
theorem sum_range_eq_sum_zmod [NeZero N] {A : Type*} [AddCommMonoid A] (f : ZMod N → ℕ → A)
    (h0 : ∀ a, f 0 a = 0) : ∑ a ∈ range N, f (a + 1 : ℕ) (a + 1) = ∑ j : ZMod N, f j j.val := by
  rw [sum_zmod_eq_sum_range]
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  rw [sum_range_succ, sum_range_succ', ZMod.natCast_self, Nat.cast_zero, h0, h0]

/-- The same with the sum over the classes modulo `N`, for `N` different from one. -/
theorem bernoulli_eq_sum [NeZero N] (hN : N ≠ 1) (χ : DirichletCharacter ℂ N) (n : ℕ) :
    χ.bernoulli n = (N : ℂ)⁻¹ * N ^ n * ∑ j : ZMod N, χ j *
      Polynomial.aeval ((j.val : ℂ) / N) (Polynomial.bernoulli n) := by
  have h0 : χ 0 = 0 := χ.map_zero' hN
  rw [bernoulli_eq_sum_range (NeZero.ne N), ← sum_range_eq_sum_zmod
    (fun j a => χ j * Polynomial.aeval ((a : ℂ) / N) (Polynomial.bernoulli n))
    fun a => by rw [h0, zero_mul]]

end ComplementaryLemmas.GeneralizedBernoulli
