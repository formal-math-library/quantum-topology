/-
The line `ℂ` with its multiplication and its inner product.
-/
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.PerfectPairing.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# The line `ℂ` with its multiplication and its inner product

The facts on the line `ℂ` which the modular functor of rank one needs: the multiplication of
`ℂ` is a perfect pairing, and the multiplication and the inner product of `ℂ` are compatible
with the identifications `ℂ ⊗ ℂ ≅ ℂ` and `⨁_μ ℂ ≅ ℂ`, a sum over one index, and with each
other.
-/

open scoped TensorProduct DirectSum ComplexConjugate

noncomputable section

namespace BordismB.ComplexLine

/-- The component of the image of `x` under the inverse of the identification of a direct sum
over one index with its summand is `x`. -/
theorem lid_symm_apply (x : ℂ) (μ : Unit) : (DirectSum.lid ℂ ℂ Unit).symm x μ = x :=
  (DirectSum.lid_apply (R := ℂ) _).symm.trans ((DirectSum.lid ℂ ℂ Unit).apply_symm_apply x)

/-- The multiplication of `ℂ` is a perfect pairing of the line with itself. -/
theorem isPerfPair_mul : (LinearMap.mul ℂ ℂ).IsPerfPair :=
  .of_injective
    (fun x y h => by simpa using congrArg (fun f : ℂ →ₗ[ℂ] ℂ => f 1) h)
    (fun x y h => by simpa using congrArg (fun f : ℂ →ₗ[ℂ] ℂ => f 1) h)

/-- The product of two pure tensors of `ℂ ⊗ ℂ`, read in `ℂ`, is the product of the products
of their factors. -/
theorem lid_tmul_mul_lid_tmul (x₁ x₂ y₁ y₂ : ℂ) :
    TensorProduct.lid ℂ ℂ (x₁ ⊗ₜ[ℂ] x₂) * TensorProduct.lid ℂ ℂ (y₁ ⊗ₜ[ℂ] y₂) =
      x₁ * y₁ * (x₂ * y₂) := by
  simp only [TensorProduct.lid_tmul, smul_eq_mul]
  ring

/-- A product in `ℂ` is the sum, with one term, of the products of the components in the direct
sum over one index. -/
theorem mul_eq_finsum_lid_symm (x y : ℂ) (f : Unit → Unit) :
    x * y = ∑ᶠ μ : Unit, (DirectSum.lid ℂ ℂ Unit).symm x μ *
      (DirectSum.lid ℂ ℂ Unit).symm y (f μ) := by
  rw [finsum_unique, lid_symm_apply, lid_symm_apply]

/-- The inner product of `ℂ`, as the core of an inner product space, is `conj x * y`. -/
theorem toCore_inner (x y : ℂ) :
    (InnerProductSpace.toCore : InnerProductSpace.Core ℂ ℂ).inner x y = conj x * y :=
  RCLike.inner_apply' x y

/-- The inner product of two pure tensors of `ℂ ⊗ ℂ`, read in `ℂ`, is the product of the inner
products of their factors. -/
theorem inner_lid_tmul (x₁ y₁ x₂ y₂ : ℂ) :
    (InnerProductSpace.toCore : InnerProductSpace.Core ℂ ℂ).inner
        (TensorProduct.lid ℂ ℂ (x₁ ⊗ₜ[ℂ] x₂)) (TensorProduct.lid ℂ ℂ (y₁ ⊗ₜ[ℂ] y₂)) =
      (InnerProductSpace.toCore : InnerProductSpace.Core ℂ ℂ).inner x₁ y₁ *
        (InnerProductSpace.toCore : InnerProductSpace.Core ℂ ℂ).inner x₂ y₂ := by
  simp only [toCore_inner, TensorProduct.lid_tmul, smul_eq_mul, map_mul]
  ring

/-- An inner product in `ℂ` is the sum, with one term, of the inner products of the components
in the direct sum over one index. -/
theorem inner_eq_finsum_lid_symm (x y : ℂ) :
    (InnerProductSpace.toCore : InnerProductSpace.Core ℂ ℂ).inner x y =
      ∑ᶠ μ : Unit, (InnerProductSpace.toCore : InnerProductSpace.Core ℂ ℂ).inner
        ((DirectSum.lid ℂ ℂ Unit).symm x μ) ((DirectSum.lid ℂ ℂ Unit).symm y μ) := by
  rw [finsum_unique, lid_symm_apply, lid_symm_apply]

/-- On the line `ℂ`, the vector `w` which represents through the multiplication the functional
`(·, v)` of the inner product is the conjugate of `v`, and the multiplication by `v` is the
functional `(·, w)`. -/
theorem mul_eq_inner_of_inner_eq_mul (v w : ℂ)
    (h : ∀ u : ℂ, (InnerProductSpace.toCore : InnerProductSpace.Core ℂ ℂ).inner v u = u * w)
    (t : ℂ) : v * t = (InnerProductSpace.toCore : InnerProductSpace.Core ℂ ℂ).inner w t := by
  have h1 := h 1
  rw [toCore_inner, mul_one, one_mul] at h1
  rw [toCore_inner, ← h1, Complex.conj_conj]

/-- A Hermitian inner product on the line `ℂ` is `conj v * u` times its value at `(1, 1)`. -/
theorem inner_eq_mul_inner_one (K : InnerProductSpace.Core ℂ ℂ) (v u : ℂ) :
    K.inner v u = conj v * u * K.inner 1 1 := by
  have h1 : K.inner v u = K.inner (v • (1 : ℂ)) (u • (1 : ℂ)) := by
    rw [smul_eq_mul, smul_eq_mul, mul_one, mul_one]
  have h2 : K.inner (1 : ℂ) (u • (1 : ℂ)) = u * K.inner 1 1 :=
    letI := K
    InnerProductSpace.Core.inner_smul_right (1 : ℂ) (1 : ℂ)
  rw [h1, K.smul_left, h2]
  ring

/-- A bilinear pairing on the line `ℂ` is `u * w` times its value at `(1, 1)`. -/
theorem pairing_eq_mul_pairing_one (P : ℂ →ₗ[ℂ] ℂ →ₗ[ℂ] ℂ) (u w : ℂ) :
    P u w = u * w * P 1 1 := by
  have h1 : P u w = P (u • (1 : ℂ)) (w • (1 : ℂ)) := by
    rw [smul_eq_mul, smul_eq_mul, mul_one, mul_one]
  rw [h1, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

/-- On the line `ℂ`, two Hermitian inner products `K`, `K'` and a pairing `P` which is not zero
make the square of the unitarity axiom commute exactly when `|P(1, 1)|²` is the product of the
values of `K` and of `K'` at `(1, 1)`. -/
theorem square_iff (K K' : InnerProductSpace.Core ℂ ℂ) (P : ℂ →ₗ[ℂ] ℂ →ₗ[ℂ] ℂ)
    (hP : P 1 1 ≠ 0) :
    (∀ v w : ℂ, (∀ u : ℂ, K.inner v u = P u w) → ∀ t : ℂ, P v t = K'.inner w t) ↔
      P 1 1 * conj (P 1 1) = K.inner 1 1 * K'.inner 1 1 := by
  have hc : conj (K.inner 1 1) = K.inner 1 1 := K.conj_inner_symm 1 1
  have ha : conj (P 1 1) ≠ 0 := (map_ne_zero _).2 hP
  constructor
  · intro h
    have h1 := h 1 (K.inner 1 1 / P 1 1) (fun u => by
      rw [inner_eq_mul_inner_one K 1 u, pairing_eq_mul_pairing_one P u, map_one]
      field_simp) 1
    rw [inner_eq_mul_inner_one K' _ 1, map_div₀, hc] at h1
    field_simp at h1
    rw [h1]
  · intro h v w hw t
    have h1 := hw 1
    rw [inner_eq_mul_inner_one K v 1, pairing_eq_mul_pairing_one P 1 w] at h1
    have h2 : v * K.inner 1 1 = conj w * conj (P 1 1) := by
      have := congrArg conj h1
      simpa [hc] using this
    rw [pairing_eq_mul_pairing_one P v t, inner_eq_mul_inner_one K' w t]
    have h3 : conj w = v * K.inner 1 1 / conj (P 1 1) := by
      rw [h2]
      field_simp
    rw [h3]
    field_simp
    rw [mul_assoc, h]
    ring

end BordismB.ComplexLine
