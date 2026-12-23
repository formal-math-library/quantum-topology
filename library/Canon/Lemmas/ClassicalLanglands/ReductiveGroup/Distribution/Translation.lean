/-
Translations of functions on an affine group scheme by linear forms.
-/
import Canon.RingTheory.HopfAlgebra.PointDerivation
import Canon.Lemmas.Hopf.PointTranslation
import Mathlib.RingTheory.Derivation.Basic

/-!
# Translations of functions by linear forms

A linear form `φ` on the functions `H` of an affine group scheme acts on `H` by
`f ↦ (id ⊗ φ) (Δ f)`.  For a point this is the right translation, for a point derivation it is
the left-invariant derivation of that tangent vector.  The action turns the convolution product
into composition, so it is a homomorphism `formTranslate` of algebras to `Module.End k H`.

## Main results

* `HopfAlgebra.formTranslate`: the homomorphism of algebras.
* `HopfAlgebra.apply_formTranslate`: `ψ (φ · f) = (ψ * φ) f`.
* `HopfAlgebra.formTranslate_leftShift`: it commutes with left translations.
* `HopfAlgebra.invariantDerivation`: the left-invariant derivation of a point derivation.
-/

noncomputable section

open Coalgebra TensorProduct WithConv

namespace HopfAlgebra

variable (k : Type*) [CommRing k] (H : Type*) [CommRing H] [HopfAlgebra k H]

/-- The translation of functions by a linear form `φ`, as a linear map:
`f ↦ (id ⊗ φ) (Δ f)`. -/
def formTranslateLinear : WithConv (H →ₗ[k] k) →ₗ[k] Module.End k H where
  toFun φ := (TensorProduct.rid k H).toLinearMap ∘ₗ φ.ofConv.lTensor H ∘ₗ comul
  map_add' φ ψ := by
    simp [LinearMap.lTensor_add, LinearMap.add_comp, LinearMap.comp_add]
  map_smul' c φ := by
    simp [LinearMap.lTensor_smul, LinearMap.smul_comp, LinearMap.comp_smul]

variable {k H}

/-- The value of a linear form at a translate is the convolution product. -/
theorem apply_formTranslateLinear (ψ φ : WithConv (H →ₗ[k] k)) (f : H) :
    ψ.ofConv (formTranslateLinear k H φ f) = (ψ * φ).ofConv f := by
  rw [LinearMap.convMul_apply]
  simp only [formTranslateLinear, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
    LinearEquiv.coe_coe]
  induction comul (R := k) f using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => simp [mul_comm]

/-- When the linear forms separate the functions, the translation turns the convolution product
into composition. -/
theorem formTranslateLinear_mul [Module.Projective k H] (φ ψ : WithConv (H →ₗ[k] k)) :
    formTranslateLinear k H (φ * ψ) = formTranslateLinear k H φ * formTranslateLinear k H ψ := by
  refine LinearMap.ext fun f ↦ sub_eq_zero.1
    ((Module.forall_dual_apply_eq_zero_iff k _).1 fun χ ↦ ?_)
  rw [map_sub, sub_eq_zero, Module.End.mul_apply, ← ofConv_toConv χ, apply_formTranslateLinear,
    apply_formTranslateLinear, apply_formTranslateLinear, mul_assoc]

/-- The unit of the convolution translates by the identity. -/
theorem formTranslateLinear_one : formTranslateLinear k H 1 = 1 := by
  refine LinearMap.ext fun f ↦ ?_
  simp [formTranslateLinear, LinearMap.convOne_def, Coalgebra.lTensor_counit_comul]

variable (k H) in
/-- The translation of functions by linear forms, a homomorphism of algebras from the convolution
algebra to the endomorphisms of `H`. -/
def formTranslate [Module.Projective k H] : WithConv (H →ₗ[k] k) →ₐ[k] Module.End k H :=
  AlgHom.ofLinearMap (formTranslateLinear k H) formTranslateLinear_one formTranslateLinear_mul

/-- The value of a linear form at a translate is the convolution product. -/
theorem apply_formTranslate [Module.Projective k H] (ψ φ : WithConv (H →ₗ[k] k)) (f : H) :
    ψ.ofConv (formTranslate k H φ f) = (ψ * φ).ofConv f :=
  apply_formTranslateLinear ψ φ f

/-- The value at the unit of a translate by `φ` is the value of `φ`. -/
theorem counit_formTranslate [Module.Projective k H] (φ : WithConv (H →ₗ[k] k)) (f : H) :
    counit (R := k) (formTranslate k H φ f) = φ.ofConv f := by
  have h := apply_formTranslate (1 : WithConv (H →ₗ[k] k)) φ f
  rw [one_mul] at h
  simpa [LinearMap.convOne_def] using h

/-- A linear form at a left translate is the convolution with the point. -/
theorem apply_leftShift_linear (g : H →ₐ[k] k) (φ : WithConv (H →ₗ[k] k)) (f : H) :
    φ.ofConv (leftShift g f) = (toConv g.toLinearMap * φ).ofConv f := by
  rw [LinearMap.convMul_apply]
  simp only [leftShift, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Bialgebra.comulAlgHom_apply]
  induction comul (R := k) f using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => simp

/-- Translations by linear forms commute with left translations. -/
theorem formTranslate_leftShift [Module.Projective k H] (g : H →ₐ[k] k)
    (φ : WithConv (H →ₗ[k] k)) (f : H) :
    formTranslate k H φ (leftShift g f) = leftShift g (formTranslate k H φ f) := by
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff k _).1 fun χ ↦ ?_)
  rw [map_sub, sub_eq_zero, ← ofConv_toConv χ, apply_formTranslate, apply_leftShift_linear,
    apply_leftShift_linear, apply_formTranslate, mul_assoc]

/-- The translate by a point derivation satisfies the Leibniz rule. -/
theorem formTranslateLinear_toForm_mul (ξ : PointDerivation k H) (a b : H) :
    formTranslateLinear k H (toConv (PointDerivation.toForm k H ξ)) (a * b) =
      a * formTranslateLinear k H (toConv (PointDerivation.toForm k H ξ)) b +
        b * formTranslateLinear k H (toConv (PointDerivation.toForm k H ξ)) a := by
  let Z : H ⊗[k] H →ₗ[k] H :=
    (TensorProduct.rid k H).toLinearMap ∘ₗ (PointDerivation.toForm k H ξ).lTensor H
  let V : H ⊗[k] H →ₗ[k] H :=
    (TensorProduct.rid k H).toLinearMap ∘ₗ (counit (R := k) (A := H)).lTensor H
  have hV : ∀ f : H, V (comul f) = f := fun f ↦ by
    simp [V, Coalgebra.lTensor_counit_comul]
  have hmul : ∀ u w, Z (u * w) = V u * Z w + V w * Z u := fun u w ↦ by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [add_mul, map_add, mul_add, hx, hy]; ring
    | tmul a b =>
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [mul_add, map_add, add_mul, hx, hy]; ring
      | tmul c d =>
        simp only [Z, V, LinearMap.comp_apply, LinearEquiv.coe_coe,
          Algebra.TensorProduct.tmul_mul_tmul, LinearMap.lTensor_tmul,
          PointDerivation.toForm_mul, TensorProduct.rid_tmul, Algebra.smul_def, map_add, map_mul]
        ring
  change Z (comul (a * b)) = a * Z (comul b) + b * Z (comul a)
  rw [Bialgebra.comul_mul, hmul, hV, hV]

variable (k H) in
/-- The left-invariant derivation of a point derivation `ξ`: `f ↦ (id ⊗ ξ) (Δ f)`. -/
def invariantDerivation [Module.Projective k H] (ξ : PointDerivation k H) : Derivation k H H :=
  Derivation.mk' (formTranslate k H (toConv (PointDerivation.toForm k H ξ)))
    fun a b ↦ formTranslateLinear_toForm_mul ξ a b

/-- The invariant derivation is the translation by the point derivation. -/
theorem invariantDerivation_apply [Module.Projective k H] (ξ : PointDerivation k H) (f : H) :
    invariantDerivation k H ξ f = formTranslate k H (toConv (PointDerivation.toForm k H ξ)) f :=
  rfl

end HopfAlgebra
