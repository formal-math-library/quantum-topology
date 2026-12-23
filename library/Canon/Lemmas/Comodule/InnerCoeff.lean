/-
Coefficients of a tensor against the vectors of an inner product space.
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Coefficients of a tensor against a vector

For a complex inner product space `X`, a complex vector space `A` and a vector `v` of `X`, the
coefficient map `⟪v, ·⟫ ⊗ id : X ⊗ A → A` sends `x ⊗ a` to `⟪v, x⟫ • a`.

* `TensorCat.innerCoeff A v`: the coefficient map of `v`.
* `TensorCat.innerCoeff_rTensor`: `⟪w, (f ⊗ id) t⟫ = ⟪f† w, t⟫`.
* `TensorCat.eq_zero_of_forall_innerCoeff`: on a finite-dimensional space the coefficient maps
  separate the tensors.
* `TensorCat.dual_innerCoeff`: a functional of `A` applied to a coefficient is the inner product
  with the contraction of the tensor by the functional.
-/

noncomputable section

open scoped TensorProduct ComplexConjugate

namespace TensorCat

/-! ### Coefficients of a tensor against a vector -/

section Coeff

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] (A : Type*) [AddCommGroup A] [Module ℂ A]

/-- The coefficient map `⟪v, ·⟫ ⊗ id : X ⊗ A → A` of a vector `v` of an inner product space. -/
def innerCoeff (v : X) : X ⊗[ℂ] A →ₗ[ℂ] A :=
  (TensorProduct.lid ℂ A).toLinearMap ∘ₗ (innerₛₗ ℂ v).rTensor A

/-- The coefficient map of `v` sends a pure tensor `x ⊗ₜ a` to `⟪v, x⟫ • a`. -/
@[simp]
theorem innerCoeff_tmul (v x : X) (a : A) :
    innerCoeff A v (x ⊗ₜ[ℂ] a) = inner ℂ v x • a := by
  simp [innerCoeff]

/-- The coefficient map `innerCoeff A v` is additive in the vector `v`. -/
theorem innerCoeff_add_left (v v' : X) (t : X ⊗[ℂ] A) :
    innerCoeff A (v + v') t = innerCoeff A v t + innerCoeff A v' t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x a => simp [inner_add_left, add_smul]
  | add t t' ht ht' => rw [map_add, ht, ht', map_add, map_add]; abel

/-- The coefficient map `innerCoeff A v` is conjugate-linear in the vector `v`: a scalar `c` on `v`
comes out as its conjugate. -/
theorem innerCoeff_smul_left (c : ℂ) (v : X) (t : X ⊗[ℂ] A) :
    innerCoeff A (c • v) t = conj c • innerCoeff A v t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x a => simp [inner_smul_left, mul_smul]
  | add t t' ht ht' => rw [map_add, ht, ht', map_add, smul_add]

/-- The coefficient map of the zero vector is zero on every tensor. -/
theorem innerCoeff_zero_left (t : X ⊗[ℂ] A) : innerCoeff A (0 : X) t = 0 := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x a => simp
  | add t t' ht ht' => rw [map_add, ht, ht', add_zero]

/-- Moving a linear map across the coefficient: `⟪w, f ·⟫ = ⟪f† w, ·⟫`. -/
theorem innerCoeff_rTensor [FiniteDimensional ℂ X] [FiniteDimensional ℂ Y] (f : X →ₗ[ℂ] Y)
    (w : Y) (t : X ⊗[ℂ] A) :
    innerCoeff A w (f.rTensor A t) = innerCoeff A (LinearMap.adjoint f w) t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x a => simp [LinearMap.adjoint_inner_left]
  | add t t' ht ht' => rw [map_add, map_add, ht, ht', map_add]

/-- The coefficient maps of the vectors of a finite-dimensional inner product space separate the
tensors. -/
theorem eq_zero_of_forall_innerCoeff [FiniteDimensional ℂ X] {t : X ⊗[ℂ] A}
    (h : ∀ v : X, innerCoeff A v t = 0) : t = 0 := by
  classical
  let b := stdOrthonormalBasis ℂ X
  have key : ∀ (t : X ⊗[ℂ] A) (i : Fin (Module.finrank ℂ X)),
      TensorProduct.equivFinsuppOfBasisLeft b.toBasis t i = innerCoeff A (b i) t := by
    intro t i
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x a =>
      rw [TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, innerCoeff_tmul,
        OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
    | add t t' ht ht' => rw [map_add, Finsupp.add_apply, ht, ht', map_add]
  apply (TensorProduct.equivFinsuppOfBasisLeft (N := A) b.toBasis).injective
  rw [map_zero]
  ext i
  rw [key, h, Finsupp.zero_apply]

/-- A functional on `A` applied to a coefficient is the inner product with the contraction of
the tensor by the functional. -/
theorem dual_innerCoeff (φ : A →ₗ[ℂ] ℂ) (v : X) (t : X ⊗[ℂ] A) :
    φ (innerCoeff A v t) = inner ℂ v (TensorProduct.rid ℂ X (φ.lTensor X t)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x a => simp [inner_smul_right, mul_comm]
  | add t t' ht ht' => rw [map_add, map_add, ht, ht', map_add, map_add, inner_add_right]

end Coeff

end TensorCat
