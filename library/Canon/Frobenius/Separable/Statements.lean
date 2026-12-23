/-
Separable symmetric Frobenius algebras and fully dualizable algebras with a trace: statement.
-/
import Canon.Frobenius.Separable

/-!
# Separable symmetric Frobenius algebras are fully dualizable algebras with a trace

Statement of the comparison, over an arbitrary commutative ring `k`, between separable symmetric
Frobenius algebras `(A, e, ε)` and fully dualizable algebras `A` with a symmetric non-degenerate
trace `ε` (Schommer-Pries, after Definition 3.70).
-/

open scoped TensorProduct

namespace Frobenius

/-- Let `k` be a commutative ring, `A` a `k`-algebra and `ε : A →ₗ[k] k` a trace (a linear
functional). Write `b(x, y) = ε (x * y)` for its bilinear form, `(LinearMap.mul k A).compr₂ ε`.

1. If `(A, e, ε)` is a symmetric Frobenius algebra for some `e` and `A` is separable, then `A` is
   fully dualizable, `ε` is symmetric, and `ε` is non-degenerate.
2. Conversely, if `A` is fully dualizable and `ε` is symmetric and non-degenerate, then there is
   a bicentral `e : A ⊗[k] A` for which `(A, e, ε)` is a symmetric Frobenius algebra; it is the
   copairing inverse to `b`; `A` is separable, so that `(A, e, ε)` is a separable symmetric
   Frobenius algebra; and no other element of `A ⊗[k] A` makes `(A, ·, ε)` a symmetric
   Frobenius algebra.
3. Hence `ε` is the counit of a separable symmetric Frobenius algebra structure on `A` exactly
   when `A` is fully dualizable and `ε` is symmetric and non-degenerate.

Catalogue: qt-prop-separable-symmetric-frobenius-algebras-are-fully-dualizable

First proved or stated (we believe): Schommer-Pries (2009), The Classification of Two-Dimensional Extended Topological Field Theories.
See more: schommer-pries-thesis-2d-extended-tqft p.264

Convention: a trace `ε` is non-degenerate when `x ↦ b(x, ·)` is a bijection of `A` onto its `k`-linear dual; vanishing of both kernels alone would make part 2 false for `k = A = ℤ`, `ε = 2`. -/
theorem separable_symmetric_frobenius_iff_fullyDualizable_trace
    {k A : Type*} [CommRing k] [Ring A] [Algebra k A] (ε : A →ₗ[k] k) :
    (∀ e : A ⊗[k] A, IsSymmetricFrobeniusTriple ε e → IsSeparableAlgebra k A →
      IsFullyDualizable k A ∧ (∀ x y : A, ε (x * y) = ε (y * x)) ∧
        Function.Bijective ((LinearMap.mul k A).compr₂ ε)) ∧
    (IsFullyDualizable k A → (∀ x y : A, ε (x * y) = ε (y * x)) →
      Function.Bijective ((LinearMap.mul k A).compr₂ ε) →
      ∃ e : A ⊗[k] A, IsBicentralElement e ∧ IsSymmetricFrobeniusTriple ε e ∧
        IsInverseCopairing ((LinearMap.mul k A).compr₂ ε) e ∧ IsSeparableAlgebra k A ∧
        ∀ e' : A ⊗[k] A, IsSymmetricFrobeniusTriple ε e' → e' = e) ∧
    (((∃ e : A ⊗[k] A, IsSymmetricFrobeniusTriple ε e) ∧ IsSeparableAlgebra k A) ↔
      IsFullyDualizable k A ∧ (∀ x y : A, ε (x * y) = ε (y * x)) ∧
        Function.Bijective ((LinearMap.mul k A).compr₂ ε)) := sorry

end Frobenius
