import Canon.Lemmas.DerivedGeometry.DeRhamLine.WeylBasis
import Mathlib.Algebra.Polynomial.Derivative

/-!
# The first Weyl algebra has no zero divisors

On the powers of `∂` the leading coefficient of a product is the product of the leading
coefficients, so the Weyl algebra on one index has no zero divisors.

## Main results

* `DerivedGeometry.DeRhamLine.repr_D_mul`: the coefficients of `∂ a`.
* `DerivedGeometry.DeRhamLine.noZeroDivisors_weylAlgebra`.
-/

noncomputable section

open Polynomial

namespace DerivedGeometry.DeRhamLine

universe u v

variable {k : Type u} [Field k] {ι : Type v} [Unique ι]

/-- `∂ q = q ∂ + q'` for a polynomial in the coordinate. -/
theorem D_mul_coordPoly (q : k[X]) :
    WeylAlgebra.D default * coordPoly k ι q =
      coordPoly k ι q * WeylAlgebra.D default + coordPoly k ι (derivative q) := by
  induction q using Polynomial.induction_on with
  | C a =>
    rw [derivative_C, map_zero, add_zero, show coordPoly k ι (C a) = algebraMap k _ a from
      aeval_C _ _]
    exact (Algebra.commutes a _).symm
  | add p q hp hq => simp only [map_add, mul_add, add_mul, hp, hq]; abel
  | monomial n a hn =>
    have hX : coordPoly k ι X = WeylAlgebra.X default := aeval_X _
    have hc : derivative (C a * X ^ (n + 1)) =
        derivative (C a * X ^ n) * X + C a * X ^ n := by
      rw [pow_succ, ← mul_assoc, derivative_mul, derivative_X, mul_one]
    rw [hc, show C a * X ^ (n + 1) = C a * X ^ n * X by rw [pow_succ, mul_assoc]]
    simp only [map_add, map_mul] at hn ⊢
    rw [← mul_assoc, hn, hX, add_mul, mul_assoc _ (WeylAlgebra.D default),
      Monodromic.Weyl.D_X_self, mul_add, mul_one, ← mul_assoc]
    abel

attribute [local instance] leftPolynomialModule

/-- The action of the polynomials is left multiplication. -/
theorem leftPolynomialModule_smul (q : k[X]) (a : WeylAlgebra k ι) :
    q • a = coordPoly k ι q * a :=
  rfl

/-- The coefficients of `∂ a`. -/
theorem repr_D_mul (a : WeylAlgebra k ι) (l : ℕ) :
    dPowBasis.repr (WeylAlgebra.D default * a) (l + 1) =
      dPowBasis.repr a l + derivative (dPowBasis.repr a (l + 1)) := by
  conv_lhs => rw [← (dPowBasis (k := k) (ι := ι)).linearCombination_repr a]
  induction dPowBasis.repr a using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [(Finsupp.linearCombination k[X] _).map_add, mul_add, dPowBasis.repr.map_add]
    simp only [Finsupp.add_apply, map_add, hf, hg]
    abel
  | single j q =>
    have h : WeylAlgebra.D default * (q • dPowBasis j : WeylAlgebra k ι) =
        q • dPowBasis (j + 1) + derivative q • dPowBasis j := by
      rw [leftPolynomialModule_smul, leftPolynomialModule_smul, leftPolynomialModule_smul,
        ← mul_assoc, D_mul_coordPoly, add_mul, mul_assoc, dPowBasis_apply, dPowBasis_apply,
        pow_succ']
    rw [Finsupp.linearCombination_single, h, dPowBasis.repr.map_add, map_smul, map_smul, Module.Basis.repr_self,
      Module.Basis.repr_self, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, mul_one,
      smul_eq_mul, mul_one]
    simp only [Finsupp.add_apply, Finsupp.single_apply, add_left_inj, apply_ite derivative,
      map_zero]

/-- Multiplication by a power of `∂` raises the degree in `∂` by it and keeps the coefficient
there. -/
theorem repr_D_pow_mul {b : WeylAlgebra k ι} {n : ℕ}
    (hb : ∀ l, n < l → dPowBasis.repr b l = 0) (j : ℕ) :
    (∀ l, n + j < l → dPowBasis.repr (WeylAlgebra.D default ^ j * b) l = 0) ∧
      dPowBasis.repr (WeylAlgebra.D default ^ j * b) (n + j) = dPowBasis.repr b n := by
  induction j with
  | zero => simpa using hb
  | succ j ih =>
    refine ⟨fun l hl => ?_, ?_⟩
    · obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show l ≠ 0 by omega)
      rw [pow_succ', mul_assoc, repr_D_mul, ih.1 l (by omega), ih.1 (l + 1) (by omega),
        map_zero, add_zero]
    · rw [pow_succ', mul_assoc, ← add_assoc, repr_D_mul, ih.2, ih.1 _ (by omega), map_zero,
        add_zero]

variable (k ι) in
/-- **The first Weyl algebra has no zero divisors.** -/
theorem noZeroDivisors_weylAlgebra : NoZeroDivisors (WeylAlgebra k ι) := by
  refine ⟨fun {a b} hab => ?_⟩
  by_contra! h
  have hs : ∀ {c : WeylAlgebra k ι}, c ≠ 0 → (dPowBasis.repr c).support.Nonempty := fun hc =>
    Finsupp.support_nonempty_iff.2 ((LinearEquiv.map_ne_zero_iff _).2 hc)
  let m := (dPowBasis.repr a).support.max' (hs h.1)
  let n := (dPowBasis.repr b).support.max' (hs h.2)
  have hb : ∀ l, n < l → dPowBasis.repr b l = 0 := fun l hl => by
    by_contra hl'
    exact (Finset.le_max' _ _ (Finsupp.mem_support_iff.2 hl')).not_gt hl
  have key : dPowBasis.repr (a * b) (n + m) = dPowBasis.repr a m * dPowBasis.repr b n := by
    conv_lhs => rw [← (dPowBasis (k := k) (ι := ι)).linearCombination_repr a,
      Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_mul, map_sum,
      Finsupp.finsetSum_apply]
    have hterm : ∀ i, dPowBasis.repr ((dPowBasis.repr a i • dPowBasis i) * b) (n + m) =
        dPowBasis.repr a i * dPowBasis.repr (WeylAlgebra.D default ^ i * b) (n + m) := fun i => by
      rw [leftPolynomialModule_smul, mul_assoc, ← leftPolynomialModule_smul, map_smul,
        Finsupp.smul_apply, smul_eq_mul, dPowBasis_apply]
    refine (Finset.sum_congr rfl fun i _ => hterm i).trans ?_
    rw [Finset.sum_eq_single m (fun i hi him => ?_)
      (fun hm => absurd (Finset.max'_mem _ _) hm), (repr_D_pow_mul hb m).2]
    have : i ≤ m := Finset.le_max' _ _ hi
    rw [(repr_D_pow_mul hb i).1 _ (by omega), mul_zero]
  rw [hab, map_zero, Finsupp.zero_apply] at key
  rcases mul_eq_zero.1 key.symm with h' | h'
  · exact Finsupp.mem_support_iff.1 (Finset.max'_mem _ (hs h.1)) h'
  · exact Finsupp.mem_support_iff.1 (Finset.max'_mem _ (hs h.2)) h'

end DerivedGeometry.DeRhamLine

end
