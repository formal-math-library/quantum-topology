import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# Derivations of rings of power series

A derivation of the ring `B⟦X⟧` that vanishes on `B`, with values in a module without elements that are
divisible by all powers of `X`, is a multiple of the derivative. If the positive integers are units of
`B`, the differential equation `u' = g u` has a solution with `u(0) = 1`.
-/

open PowerSeries

namespace ComplementaryLemmas.PeriodRing

variable {B : Type*} [CommRing B]

section Derivation

variable {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N] {e : B⟦X⟧ →+* R}

/-- A derivation of `B⟦X⟧` that vanishes on `B` and at `X` is zero, if no element of the module is
divisible by all powers of `X`. -/
theorem eq_zero_of_leibniz {D : B⟦X⟧ →+ N} (hmul : ∀ f g, D (f * g) = e f • D g + e g • D f)
    (hC : ∀ b, D (C b) = 0) (hX : D X = 0)
    (hN : ∀ m : N, (∀ n : ℕ, ∃ m', m = e X ^ n • m') → m = 0) (f : B⟦X⟧) : D f = 0 := by
  have hpow (n : ℕ) : D (X ^ n) = 0 := by
    induction n with
    | zero => rw [pow_zero, ← map_one C, hC]
    | succ n ih => rw [pow_succ, hmul, hX, ih, smul_zero, smul_zero, add_zero]
  have hpol (P : Polynomial B) : D P = 0 := by
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ => rw [Polynomial.coe_add, map_add, hP, hQ, add_zero]
    | monomial n b =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coe_mul, Polynomial.coe_pow,
        Polynomial.coe_C, Polynomial.coe_X, hmul, hpow, hC, smul_zero, smul_zero, add_zero]
  refine hN _ fun n => ⟨D (.mk fun i => coeff (i + n) f), ?_⟩
  conv_lhs => rw [f.eq_X_pow_mul_shift_add_trunc n]
  rw [map_add, hpol, add_zero, hmul, hpow, smul_zero, add_zero, map_pow]

/-- A derivation of `B⟦X⟧` that vanishes on `B` is the multiple of the derivative by its value at `X`,
if no element of the module is divisible by all powers of `X`. -/
theorem eq_derivative_smul {D : B⟦X⟧ →+ N} (hmul : ∀ f g, D (f * g) = e f • D g + e g • D f)
    (hC : ∀ b, D (C b) = 0)
    (hN : ∀ m : N, (∀ n : ℕ, ∃ m', m = e X ^ n • m') → m = 0) (f : B⟦X⟧) :
    D f = e (derivative B f) • D X := by
  let E : B⟦X⟧ →+ N := AddMonoidHom.mk' (fun f => e (derivative B f) • D X) fun f g => by
    rw [map_add, map_add, add_smul]
  refine sub_eq_zero.mp (eq_zero_of_leibniz (D := D - E) (fun f g => ?_) (fun b => ?_) ?_ hN f)
  · simp only [AddMonoidHom.sub_apply, E, AddMonoidHom.mk'_apply, hmul, Derivation.leibniz,
      smul_eq_mul, map_add, map_mul, add_smul, smul_sub, smul_smul]
    abel
  · simp [E, hC]
  · simp [E]

end Derivation

/-- In the completion of a module for an ideal `I`, no element is divisible by all powers of an
element of `I`. -/
theorem eq_zero_of_forall_eq_pow_smul {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (I : Ideal R) {x : R} (hx : x ∈ I) (m : AdicCompletion I M)
    (h : ∀ n : ℕ, ∃ m', m = AdicCompletion.of I R x ^ n • m') : m = 0 := by
  refine AdicCompletion.ext fun n => ?_
  obtain ⟨m', rfl⟩ := h n
  obtain ⟨c, rfl⟩ := AdicCompletion.mk_surjective _ _ m'
  change Submodule.Quotient.mk (x ^ n • c n) = 0
  rw [Submodule.Quotient.mk_eq_zero]
  exact Submodule.smul_mem_smul (Ideal.pow_mem_pow hx n) trivial

/-- The coefficients of the solution of `u' = g u` with `u(0) = 1`, for inverses `inv n` of the
positive integers. -/
noncomputable def solutionCoeff (inv : ℕ → B) (g : B⟦X⟧) : ℕ → B
  | 0 => 1
  | n + 1 => (∑ i : Fin (n + 1), coeff i g * solutionCoeff inv g (n - i)) * inv n

/-- If the positive integers are units of `B`, the differential equation `u' = g u` has a solution with
`u(0) = 1`. -/
theorem exists_derivative_eq_mul (hB : ∀ n : ℕ, n ≠ 0 → IsUnit (n : B)) (g : B⟦X⟧) :
    ∃ u : B⟦X⟧, constantCoeff u = 1 ∧ derivative B u = g * u := by
  choose inv hinv using fun n : ℕ => (hB (n + 1) n.succ_ne_zero).exists_left_inv
  refine ⟨.mk (solutionCoeff inv g), ?_, PowerSeries.ext fun n => ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk, solutionCoeff]
  · rw [coeff_derivative, coeff_mk, solutionCoeff, mul_assoc, ← Nat.cast_succ, hinv, mul_one,
      coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range]
    simp only [coeff_mk]

end ComplementaryLemmas.PeriodRing
