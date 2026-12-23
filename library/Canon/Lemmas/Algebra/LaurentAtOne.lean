/-
Free modules over the Laurent polynomials modulo `T - 1`.
-/
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Ring

/-!
# Free modules over `ℤ[T;T⁻¹]` at `T = 1`

An element of `ℤ[T;T⁻¹]` is congruent to its value at `1` modulo `T - 1`. So if `M` is free over
`ℤ[T;T⁻¹]`, then `M / (T - 1) M` has no torsion.

* `LaurentPolynomial.kerAtOne`: the submodule `(T - 1) M`.
* `LaurentPolynomial.T_one_sub_one_dvd_sub_eval`: the congruence.
* `LaurentPolynomial.isAddTorsionFree_quotient`: the quotient has no torsion.
-/

open LaurentPolynomial

namespace LaurentPolynomial

/-- A Laurent polynomial is congruent to its value at `1` modulo `T - 1`. -/
theorem T_one_sub_one_dvd_sub_eval (p : ℤ[T;T⁻¹]) :
    (T 1 - 1) ∣ p - C (eval₂ (RingHom.id ℤ) 1 p) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, add_sub_add_comm]
    exact dvd_add hp hq
  | C_mul_T n a =>
    rw [eval₂_C_mul_T, one_zpow, Units.val_one, mul_one, RingHom.id_apply, ← mul_sub_one]
    refine Dvd.dvd.mul_left ?_ _
    rcases Int.eq_nat_or_neg n with ⟨j, rfl | rfl⟩
    · have := sub_one_dvd_pow_sub_one (T 1 : ℤ[T;T⁻¹]) j
      rwa [T_pow, mul_one] at this
    · have h := sub_one_dvd_pow_sub_one (T 1 : ℤ[T;T⁻¹]) j
      rw [T_pow, mul_one] at h
      rw [show (T (-(j : ℤ)) : ℤ[T;T⁻¹]) - 1 = T (-(j : ℤ)) * -(T (j : ℤ) - 1) by
        rw [neg_sub, mul_sub, mul_one, ← T_add, neg_add_cancel, T_zero]]
      exact (dvd_neg.2 h).mul_left _

variable {M : Type*} [AddCommGroup M] [Module ℤ[T;T⁻¹] M]

variable (M) in
/-- The multiples of `T - 1`. -/
noncomputable abbrev kerAtOne : Submodule ℤ[T;T⁻¹] M :=
  LinearMap.range (LinearMap.lsmul ℤ[T;T⁻¹] M (T 1 - 1))

/-- A Laurent polynomial and its value at `1` act in the same way modulo `T - 1`. -/
theorem mkQ_smul (p : ℤ[T;T⁻¹]) (x : M) :
    (kerAtOne M).mkQ (p • x) =
      eval₂ (RingHom.id ℤ) 1 p •
        (kerAtOne M).mkQ x := by
  rw [← map_zsmul, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  obtain ⟨q, hq⟩ := T_one_sub_one_dvd_sub_eval p
  refine ⟨q • x, ?_⟩
  rw [LinearMap.lsmul_apply, smul_smul, ← hq, sub_smul]
  congr 1
  rw [← Int.cast_smul_eq_zsmul ℤ[T;T⁻¹], ← map_intCast (C : ℤ →+* ℤ[T;T⁻¹]), Int.cast_id]

/-- A free module over the Laurent polynomials has no torsion modulo `T - 1`. -/
theorem isAddTorsionFree_quotient [Module.Free ℤ[T;T⁻¹] M] :
    IsAddTorsionFree (M ⧸ kerAtOne M) := by
  refine ⟨fun N hN0 x y hxy => ?_⟩
  rw [← sub_eq_zero]
  have hN : N • (x - y) = 0 := by rw [smul_sub, sub_eq_zero]; exact hxy
  revert hN
  generalize x - y = w
  induction w using Submodule.Quotient.induction_on with
  | _ x =>
    intro hN
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hN
    obtain ⟨z, hz⟩ := hN
    rw [Submodule.Quotient.mk_eq_zero]
    obtain ⟨ι, b⟩ := Module.Free.exists_basis (R := ℤ[T;T⁻¹]) (M := M)
    rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply]
    refine Submodule.sum_mem _ fun i _ => ?_
    have h1 : (T 1 - 1) * b.repr z i = (N : ℤ[T;T⁻¹]) * b.repr x i := by
      have h := congrArg (fun y => b.repr y i) hz
      rw [LinearMap.lsmul_apply, ← Nat.cast_smul_eq_nsmul ℤ[T;T⁻¹]] at h
      simpa only [map_smul, Finsupp.smul_apply, smul_eq_mul] using h
    have h2 : eval₂ (RingHom.id ℤ) 1 (b.repr x i) = 0 := by
      have h := congrArg (eval₂ (RingHom.id ℤ) 1) h1
      simpa [hN0] using h
    obtain ⟨q, hq⟩ := T_one_sub_one_dvd_sub_eval (b.repr x i)
    rw [h2, map_zero, sub_zero] at hq
    exact ⟨q • b i, by rw [LinearMap.lsmul_apply, smul_smul, ← hq]⟩

end LaurentPolynomial
