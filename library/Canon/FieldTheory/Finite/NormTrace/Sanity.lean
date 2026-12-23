import Canon.FieldTheory.Finite.NormTrace
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly

open Polynomial

namespace Algebra.Sanity

section Charpoly

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]

/-- For `a ∈ F`, the characteristic polynomial of `a` from `E` to `F` is `(X − a)^l`,
with `l = [E : F]`.
Catalogue: nt-def-characteristic-polynomial-finite-field-extension. -/
theorem charpoly_algebraMap (a : F) :
    Algebra.charpoly F (algebraMap F E a) = (X - C a) ^ Module.finrank F E := by
  have h : Algebra.lmul F E (algebraMap F E a) = 0 - (-a) • (1 : Module.End F E) := by
    ext y
    simp [Algebra.smul_def]
  rw [Algebra.charpoly_eq_lmul_charpoly, h, LinearMap.charpoly_sub_smul,
    LinearMap.charpoly_zero, X_pow_comp, map_neg, ← sub_eq_add_neg]

/-- The characteristic polynomial of `α ∈ E` is monic of degree `l = [E : F]`: every conjugate
is counted with multiplicity, whatever the degree of `α`.
Catalogue: nt-def-characteristic-polynomial-finite-field-extension. -/
theorem charpoly_monic_and_natDegree (α : E) :
    (Algebra.charpoly F α).Monic ∧ (Algebra.charpoly F α).natDegree = Module.finrank F E := by
  rw [Algebra.charpoly_eq_lmul_charpoly]
  exact ⟨LinearMap.charpoly_monic _, LinearMap.charpoly_natDegree _⟩

/-- For a generator of `E` over `F` (degree `k = l`), the characteristic polynomial is the
minimal polynomial: the case `k = l` of `χ = φ^{l/k}`.
Catalogue: nt-def-characteristic-polynomial-finite-field-extension. -/
theorem charpoly_gen (pb : PowerBasis F E) : Algebra.charpoly F pb.gen = minpoly F pb.gen := by
  rw [Algebra.charpoly_eq_lmul_charpoly, ← LinearMap.charpoly_toMatrix _ pb.basis,
    ← Algebra.leftMulMatrix_apply, charpoly_leftMulMatrix]

/-- The norm of `α` is the constant term of its characteristic polynomial `χ` over `F`, up to
the sign `(−1)^l` with `l = [E : F]`: `N_{E/F}(α) = (−1)^l χ(0)`.
Catalogue: nt-def-characteristic-polynomial-finite-field-extension. -/
theorem norm_eq_neg_one_pow_mul_coeff_zero (α : E) :
    Algebra.norm F α = (-1) ^ Module.finrank F E * (Algebra.charpoly F α).coeff 0 := by
  rw [Algebra.norm_apply, Algebra.charpoly_eq_lmul_charpoly,
    LinearMap.det_eq_sign_charpoly_coeff]

/-- Degenerate case `S = R` (`l = 1`): the characteristic polynomial of `x ∈ F` over `F` itself
is `X − x`.
Catalogue: nt-def-characteristic-polynomial-finite-field-extension. -/
theorem charpoly_self (x : F) : Algebra.charpoly F x = X - C x := by
  have h : Algebra.lmul F F x = 0 - (-x) • (1 : Module.End F F) := by
    ext
    simp
  rw [Algebra.charpoly_eq_lmul_charpoly, h, LinearMap.charpoly_sub_smul,
    LinearMap.charpoly_zero, Module.finrank_self, pow_one, X_comp, map_neg, ← sub_eq_add_neg]

/-- Degenerate case `l = 0`: over a nontrivial base, the characteristic polynomial of any element
of the zero algebra (for instance `PUnit` over `ℤ`) is `1`.
Catalogue: nt-def-characteristic-polynomial-finite-field-extension. -/
theorem charpoly_of_subsingleton {R S : Type*} [CommRing R] [Nontrivial R] [Ring S]
    [Subsingleton S] [Algebra R S] [Module.Free R S] [Module.Finite R S] (x : S) :
    Algebra.charpoly R x = 1 := by
  apply eq_one_of_monic_natDegree_zero (LinearMap.charpoly_monic _)
  rw [LinearMap.charpoly_natDegree, Module.finrank_zero_of_subsingleton]

end Charpoly

section NormTrace

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]

/-- Degenerate case `E = F` (`l = 1`): the norm of `a ∈ F` over `F` itself is `a`.
Catalogue: nt-def-field-norm-2. -/
theorem norm_self_apply (a : F) : Algebra.norm F a = a := by
  simp

/-- The trace is minus the coefficient of `X^{l−1}` in the characteristic polynomial:
`Tr_{E/F}(α) = −[X^{l−1}] χ(α)`, as Shoup remarks. Over fields `l ≥ 1`, so `l − 1` is exact.
Catalogue: nt-def-field-trace. -/
theorem trace_eq_neg_charpoly_coeff (α : E) :
    Algebra.trace F E α = -(Algebra.charpoly F α).coeff (Module.finrank F E - 1) := by
  have : Nonempty (Module.Free.ChooseBasisIndex F E) :=
    (Module.Free.chooseBasis F E).index_nonempty
  rw [Algebra.trace_eq_matrix_trace (Module.Free.chooseBasis F E),
    Algebra.charpoly_eq_lmul_charpoly,
    ← LinearMap.charpoly_toMatrix _ (Module.Free.chooseBasis F E),
    ← Algebra.leftMulMatrix_apply, Matrix.trace_eq_neg_charpoly_coeff,
    Module.finrank_eq_card_chooseBasisIndex]

/-- Degenerate case `E = F` (`l = 1`): the trace of `a ∈ F` over `F` itself is `a`.
Catalogue: nt-def-field-trace. -/
theorem trace_self_apply (a : F) : Algebra.trace F F a = a :=
  Algebra.trace_self_apply a

end NormTrace

/-- In `F_9 / F_3` the norm of `a ∈ F_3` is `a ^ 2`.
Catalogue: nt-def-field-norm-2. -/
theorem norm_algebraMap_galoisField_three_two (a : ZMod 3) :
    Algebra.norm (ZMod 3) (algebraMap (ZMod 3) (GaloisField 3 2) a) = a ^ 2 := by
  rw [Algebra.norm_algebraMap, GaloisField.finrank 3 (by norm_num : (2 : ℕ) ≠ 0)]

/-- In `F_9 / F_3` the trace of `a ∈ F_3` is `2 a`.
Catalogue: nt-def-field-trace. -/
theorem trace_algebraMap_galoisField_three_two (a : ZMod 3) :
    Algebra.trace (ZMod 3) (GaloisField 3 2) (algebraMap (ZMod 3) (GaloisField 3 2) a) =
      2 * a := by
  rw [Algebra.trace_algebraMap, GaloisField.finrank 3 (by norm_num : (2 : ℕ) ≠ 0),
    nsmul_eq_mul]
  norm_num

end Algebra.Sanity
