/-
Vanishing of the signature of a symmetric integer matrix with an isotropic coordinate subspace on
whose orthogonal the form vanishes.
-/
import Canon.LinearAlgebra.Matrix.Inertia
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Signature zero from an isotropic coordinate subspace

A symmetric integer matrix `A` is read as the real quadratic form `x ↦ xᵀ A x`.
-/

open Matrix

namespace Export

/-- Let `A` be a symmetric integer matrix and `S` a set of indices with `A i j = 0` for `i, j` in
`S`, so that the coordinate subspace `W` on `S` is totally isotropic.  If the real form
`x ↦ xᵀ A x` vanishes on `W^⊥`, the real vectors `x` with `(A x) i = 0` for every `i` in `S`, then
the signature of `A` is zero.

Catalogue: qt-thm-w-export-integralform-signature-eq-zero-of-isotropic -/
theorem signature_eq_zero_of_isotropic {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℤ) (hA : A.IsSymm) (S : Finset n)
    (hS : ∀ i ∈ S, ∀ j ∈ S, A i j = 0)
    (hW : ∀ x : n → ℝ, (∀ i ∈ S, (A.map (Int.cast : ℤ → ℝ) *ᵥ x) i = 0) →
      x ⬝ᵥ (A.map (Int.cast : ℤ → ℝ) *ᵥ x) = 0) :
    (A.map (Int.cast : ℤ → ℝ)).signature = 0 :=
  sorry

end Export
