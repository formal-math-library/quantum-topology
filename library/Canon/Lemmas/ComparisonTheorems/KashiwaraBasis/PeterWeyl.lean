/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The Peter–Weyl map of a family of matrix coefficients

The Peter–Weyl map of the quantum group of `sl₂` is the linear map from the direct sum, over all
`n ≥ 0`, of the tensor products of the dual of `V(n)` and of `V(n)` to the quantum coordinate ring
that is given by the matrix coefficients. The module `V(n)` lives on `K ^ (n + 1)`. The map is
bijective when the matrix coefficients of the coordinate forms and of the standard basis vectors are
a basis of the coordinate ring.

## Main results

* `ComparisonTheorems.KashiwaraBasis.bijective_toModule`: this criterion.
-/

open TensorProduct

namespace ComparisonTheorems.KashiwaraBasis

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]

/-- **The Peter–Weyl map is bijective**: let `Φ n` be linear maps from the tensor products of the
dual of `K ^ (n + 1)` and of `K ^ (n + 1)` to a vector space `W`. If their values on the tensor
products of the coordinate forms and of the standard basis vectors are a basis of `W`, then the map
on the direct sum given by the `Φ n` is bijective. -/
theorem bijective_toModule (b : Module.Basis (Σ n : ℕ, Fin (n + 1) × Fin (n + 1)) K W)
    (Φ : ∀ n : ℕ, Module.Dual K (Fin (n + 1) → K) ⊗[K] (Fin (n + 1) → K) →ₗ[K] W)
    (h : ∀ (n : ℕ) (k l : Fin (n + 1)),
      Φ n (LinearMap.proj k ⊗ₜ Pi.single l 1) = b ⟨n, k, l⟩) :
    Function.Bijective (DirectSum.toModule K ℕ W Φ) := by
  let B : Module.Basis (Σ n : ℕ, Fin (n + 1) × Fin (n + 1)) K
      (DirectSum ℕ fun n => Module.Dual K (Fin (n + 1) → K) ⊗[K] (Fin (n + 1) → K)) :=
    DFinsupp.basis fun n => (Pi.basisFun K (Fin (n + 1))).dualBasis.tensorProduct
      (Pi.basisFun K (Fin (n + 1)))
  have h1 : (DirectSum.toModule K ℕ W Φ) = (B.equiv b (Equiv.refl _) : _ →ₗ[K] W) := by
    refine B.ext fun ⟨n, k, l⟩ => ?_
    have h2 : (Pi.basisFun K (Fin (n + 1))).dualBasis k = LinearMap.proj k := by
      ext i
      simp
    have h3 : B ⟨n, k, l⟩ = DFinsupp.single n ((Pi.basisFun K (Fin (n + 1))).dualBasis k ⊗ₜ
        Pi.single l 1) := by simp [B, DFinsupp.basis]
    rw [LinearEquiv.coe_coe, Module.Basis.equiv_apply, Equiv.refl_apply, h3, h2, ← h]
    exact DirectSum.toModule_lof K n _
  rw [h1]
  exact (B.equiv b (Equiv.refl _)).bijective

end ComparisonTheorems.KashiwaraBasis
