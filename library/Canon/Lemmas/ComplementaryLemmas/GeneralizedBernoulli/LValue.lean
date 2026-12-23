import Canon.Lemmas.ComplementaryLemmas.GeneralizedBernoulli.ExpZetaOne
import Canon.Lemmas.ComplementaryLemmas.GeneralizedBernoulli.PolynomialForm
import Canon.NumberTheory.LSeries.DirichletValue
import Mathlib.NumberTheory.LSeries.DirichletContinuation

/-!
# Generalised Bernoulli numbers and values of `L`-functions

For a primitive Dirichlet character `χ ≠ 1` and a positive integer `n` with `χ(-1) = (-1) ^ n`, the
generalised Bernoulli number `B_{n,χ}` is the value at `n` of the `L`-function of the inverse
character, times an explicit factor.

See more: Stein, *Modular Forms: A Computational Approach*, formula (5.2.3).

## Main results

* `ComplementaryLemmas.GeneralizedBernoulli.stdGaussSum_mul_inv`: the product of the Gauss sums of a
  primitive character and of its inverse.
* `ComplementaryLemmas.GeneralizedBernoulli.bernoulliLValueFactor_mul_LFunction`: the formula for
  `B_{n,χ}`.
-/

open Complex HurwitzZeta ZMod

open scoped Nat

namespace ComplementaryLemmas.GeneralizedBernoulli

variable {N : ℕ} {χ : DirichletCharacter ℂ N}

/-- The value at `-1` of a character has square one. -/
theorem apply_neg_one_mul_self (χ : DirichletCharacter ℂ N) : χ (-1) * χ (-1) = 1 := by
  rw [← map_mul, neg_one_mul, neg_neg, map_one]

/-- A character and its inverse have the same value at `-1`. -/
theorem inv_apply_neg_one (χ : DirichletCharacter ℂ N) : χ⁻¹ (-1) = χ (-1) := by
  have h : χ⁻¹ (-1) * χ (-1) = 1 := by
    rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply isUnit_one.neg]
  calc χ⁻¹ (-1) = χ⁻¹ (-1) * (χ (-1) * χ (-1)) := by rw [apply_neg_one_mul_self, mul_one]
    _ = χ (-1) := by rw [← mul_assoc, h, one_mul]

/-- The inverse of a primitive character is primitive. -/
theorem isPrimitive_inv (hχ : χ.IsPrimitive) : χ⁻¹.IsPrimitive := by
  rwa [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv,
    ← DirichletCharacter.isPrimitive_def]

variable [NeZero N]

/-- The Fourier transform of a primitive character is a multiple of the inverse character. -/
theorem dft_eq (hχ : χ.IsPrimitive) : 𝓕 (χ : ZMod N → ℂ) =
    fun k => χ (-1) * χ.stdGaussSum * χ⁻¹ k := by
  ext k
  rw [hχ.fourierTransform_eq_inv_mul_gaussSum, ← neg_one_mul, map_mul, inv_apply_neg_one,
    DirichletCharacter.stdGaussSum]
  ring

/-- **The product of the Gauss sums** of a primitive character `χ` modulo `N` and of its inverse is
`χ(-1) N`. -/
theorem stdGaussSum_mul_inv (hχ : χ.IsPrimitive) :
    χ.stdGaussSum * χ⁻¹.stdGaussSum = χ (-1) * N := by
  have h := congrFun (dft_dft (χ : ZMod N → ℂ)) 1
  rw [dft_eq hχ] at h
  have h' : 𝓕 (fun k => χ (-1) * χ.stdGaussSum * χ⁻¹ k) 1 =
      χ (-1) * χ.stdGaussSum * 𝓕 ((χ⁻¹ : DirichletCharacter ℂ N) : ZMod N → ℂ) 1 := by
    rw [dft_apply, dft_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by simp only [smul_eq_mul]; ring
  rw [h', dft_eq (isPrimitive_inv hχ), inv_apply_neg_one, inv_inv, smul_eq_mul] at h
  beta_reduce at h
  rw [map_one, mul_one] at h
  linear_combination h - χ.stdGaussSum * χ⁻¹.stdGaussSum * apply_neg_one_mul_self χ

/-- The value at `n` of the `L`-function of the inverse of a primitive character `χ` with
`χ(-1) = (-1) ^ n`. -/
theorem stdGaussSum_mul_LFunction (hχ : χ.IsPrimitive) (h1 : χ ≠ 1) {n : ℕ} (hn : n ≠ 0)
    (hpar : χ (-1) = (-1) ^ n) :
    2 * χ.stdGaussSum * χ⁻¹.LFunction n =
      -(2 * Real.pi * I) ^ n / n ! * N * ((N : ℂ) ^ n)⁻¹ * χ.bernoulli n := by
  have hN1 : N ≠ 1 := by
    rintro rfl
    exact h1 (DirichletCharacter.level_one χ)
  have h0 : χ 0 = 0 := χ.map_zero' hN1
  have hL : χ (-1) * χ.stdGaussSum * χ⁻¹.LFunction n =
      ∑ j : ZMod N, χ j * expZeta (toAddCircle (-j)) n := by
    rw [← LFunction_dft _ (Or.inl h0), dft_eq hχ, DirichletCharacter.LFunction, ZMod.LFunction,
      ZMod.LFunction, mul_left_comm, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  have hneg : ∑ j : ZMod N, χ j * expZeta (toAddCircle (-j)) n =
      (-1) ^ n * ∑ j : ZMod N, χ j * expZeta (toAddCircle j) n := by
    rw [← Equiv.sum_comp (Equiv.neg (ZMod N)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Equiv.neg_apply, neg_neg, ← neg_one_mul j, map_mul, hpar, mul_assoc]
  have hone : ((-1 : ℂ) ^ n) * (-1) ^ n = 1 := by rw [← hpar, apply_neg_one_mul_self]
  have hterm : ∀ j : ZMod N, χ j * expZeta (toAddCircle j) n +
      (-1) ^ n * (χ j * expZeta (toAddCircle (-j)) n) = -(2 * Real.pi * I) ^ n / n ! *
        (χ j * Polynomial.aeval ((j.val : ℂ) / N) (Polynomial.bernoulli n)) := by
    intro j
    rcases eq_or_ne j 0 with rfl | hj
    · rw [h0]
      ring
    · have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
      have hj0 : 0 < (j.val : ℝ) / N :=
        div_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero ((ZMod.val_ne_zero j).2 hj))) hN
      have hj1 : (j.val : ℝ) / N < 1 := (div_lt_one hN).2 (Nat.cast_lt.2 j.val_lt)
      have := expZeta_add_neg hn hj0 hj1
      rw [map_neg, toAddCircle_apply]
      push_cast at this
      linear_combination χ j * this
  have hsum := Finset.sum_congr (rfl : (Finset.univ : Finset (ZMod N)) = _) fun j _ => hterm j
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hneg] at hsum
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  rw [hneg, hpar, mul_assoc] at hL
  have hL' := mul_left_cancel₀ (pow_ne_zero n (neg_ne_zero.2 one_ne_zero)) hL
  rw [← mul_assoc, hone, one_mul, ← two_mul, ← hL', ← mul_assoc] at hsum
  rw [hsum, bernoulli_eq_sum hN1]
  field_simp

/-- **Generalised Bernoulli numbers as values of `L`-functions**: for a primitive character `χ ≠ 1`
and a positive integer `n` with `χ(-1) = (-1) ^ n`. -/
theorem bernoulliLValueFactor_mul_LFunction (hχ : χ.IsPrimitive) (h1 : χ ≠ 1) {n : ℕ} (hn : 0 < n)
    (hpar : χ (-1) = (-1) ^ n) :
    χ⁻¹.bernoulliLValueFactor n * χ⁻¹.LFunction n / ((Real.pi : ℂ) ^ n * χ⁻¹.stdGaussSum) =
      χ.bernoulli n := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hprod := stdGaussSum_mul_inv hχ
  have hpar0 : χ (-1) ≠ 0 := fun h => by simpa [h] using apply_neg_one_mul_self χ
  have h0 : χ.stdGaussSum * χ⁻¹.stdGaussSum ≠ 0 := by
    rw [hprod]
    exact mul_ne_zero hpar0 hN
  have hL := stdGaussSum_mul_LFunction hχ h1 hn.ne' hpar
  have hf : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  rw [DirichletCharacter.bernoulliLValueFactor, DirichletCharacter.conductor_inv,
    (DirichletCharacter.isPrimitive_def χ).1 hχ, div_eq_iff
      (mul_ne_zero (pow_ne_zero n hpi) (right_ne_zero_of_mul h0))]
  refine mul_left_cancel₀ (left_ne_zero_of_mul h0) ?_
  have h2I : (2 * I) ^ n ≠ 0 := pow_ne_zero n (mul_ne_zero two_ne_zero I_ne_zero)
  have hNn : (N : ℂ) ^ n ≠ 0 := pow_ne_zero n hN
  have hz : (-1 : ℂ) ^ ((n : ℤ) - 1) = -(-1) ^ n := by
    rw [zpow_sub_one₀ (neg_ne_zero.2 one_ne_zero), zpow_natCast, inv_neg, inv_one, mul_neg_one]
  calc χ.stdGaussSum * ((-1) ^ ((n : ℤ) - 1) * (2 * n !) * (N / (2 * I)) ^ n * χ⁻¹.LFunction n)
      = -(-1) ^ n * n ! * (N ^ n / (2 * I) ^ n) * (2 * χ.stdGaussSum * χ⁻¹.LFunction n) := by
        rw [hz, div_pow]
        ring
    _ = (-1) ^ n * N * (χ.bernoulli n * Real.pi ^ n) := by
        rw [hL, show 2 * (Real.pi : ℂ) * I = 2 * I * Real.pi by ring, mul_pow (2 * I)]
        field_simp
    _ = χ.stdGaussSum * (χ.bernoulli n * (Real.pi ^ n * χ⁻¹.stdGaussSum)) := by
        rw [← hpar, ← hprod]
        ring

end ComplementaryLemmas.GeneralizedBernoulli
