/-
The differential of a homomorphism of affine group schemes and the adjoint representation.
-/
import Canon.RingTheory.HopfAlgebra.PointDerivation
import Mathlib.RepresentationTheory.Basic

/-!
# Differentials and the adjoint representation

A homomorphism `Spec H' → Spec H` of affine group schemes is a map `φ : H → H'` of bialgebras; its
differential at the unit composes a point derivation with `φ` and respects brackets. The group of
`k`-points of `Spec H` acts on the Lie algebra by `PointDerivation.adjoint`, and this is a
representation.

## Main definitions

* `HopfAlgebra.PointDerivation.map φ`: the differential.
* `HopfAlgebra.lieAdjointRepresentation k H`: the adjoint representation.
-/

noncomputable section

open Coalgebra WithConv

namespace HopfAlgebra

variable {k : Type*} [CommRing k] {H : Type*} [CommRing H] [HopfAlgebra k H]
  {H' : Type*} [CommRing H'] [HopfAlgebra k H']

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The differential at the unit of the homomorphism `Spec H' → Spec H` given on functions by
`φ : H → H'`: the map of Lie algebras that sends `ξ` to `ξ ∘ φ`.

See more: standard textbooks -/
def PointDerivation.map (φ : H →ₐc[k] H') : PointDerivation k H' →ₗ⁅k⁆ PointDerivation k H where
  toFun ξ := PointDerivation.mk (PointDerivation.toForm k H' ξ ∘ₗ φ.toCoalgHom.toLinearMap)
    fun a b => by
      change toForm k H' ξ (φ (a * b)) = counit a * toForm k H' ξ (φ b) + toForm k H' ξ (φ a) * counit b
      simp [toForm_mul]
  map_add' ξ η := PointDerivation.ext fun a => by simp [map_add]
  map_smul' c ξ := PointDerivation.ext fun a => by simp [map_smul]
  map_lie' {ξ η} := PointDerivation.ext fun a => by
    simp only [toForm_mk, LinearMap.comp_apply, toForm_lie]
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.convMul_comp_coalgHom_distrib,
      LinearMap.convMul_comp_coalgHom_distrib]
    rfl

/-- The value of the differential. -/
@[simp]
theorem PointDerivation.toForm_map (φ : H →ₐc[k] H') (ξ : PointDerivation k H') (a : H) :
    PointDerivation.toForm k H (PointDerivation.map φ ξ) a = PointDerivation.toForm k H' ξ (φ a) :=
  rfl

/-- As a convolution of linear forms, the adjoint action of `g` is `g ξ g⁻¹`. -/
theorem PointDerivation.toConv_toForm_adjoint (g : H →ₐ[k] k) (ξ : PointDerivation k H) :
    toConv (PointDerivation.toForm k H (PointDerivation.adjoint g ξ)) =
      toConv g.toLinearMap * toConv (PointDerivation.toForm k H ξ) *
        toConv (pointInv g).toLinearMap := by
  have hl : ∀ (φ : WithConv (H →ₗ[k] k)) (h : H →ₐ[k] k) (f : H),
      φ.ofConv (leftShift h f) = (toConv h.toLinearMap * φ).ofConv f := by
    intro φ h f
    rw [LinearMap.convMul_apply]
    simp only [leftShift, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Bialgebra.comulAlgHom_apply]
    induction comul (R := k) f using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b => simp
  have hr : ∀ (φ : WithConv (H →ₗ[k] k)) (h : H →ₐ[k] k) (f : H),
      φ.ofConv (rightShift h f) = (φ * toConv h.toLinearMap).ofConv f := by
    intro φ h f
    rw [LinearMap.convMul_apply]
    simp only [rightShift, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Bialgebra.comulAlgHom_apply]
    induction comul (R := k) f using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b => simp [mul_comm]
  refine WithConv.ofConv_injective (LinearMap.ext fun f => ?_)
  change toForm k H (adjoint g ξ) f = _
  rw [adjoint_apply, pointConjugation, AlgHom.comp_apply, ← ofConv_toConv (toForm k H ξ), hl, hr]

variable (k H) in
/-- The adjoint representation of the group of `k`-points of `Spec H`, the algebra maps `H → k`
under convolution, on its Lie algebra.

See more: standard textbooks -/
def lieAdjointRepresentation :
    Representation k (WithConv (H →ₐ[k] k)) (PointDerivation k H) where
  toFun g := PointDerivation.adjoint g.ofConv
  map_one' := LinearMap.ext fun ξ => PointDerivation.ext fun a => by
    have h := PointDerivation.toConv_toForm_adjoint (1 : WithConv (H →ₐ[k] k)).ofConv ξ
    have h1 : (pointInv (1 : WithConv (H →ₐ[k] k)).ofConv) = (1 : WithConv (H →ₐ[k] k)).ofConv :=
      congrArg ofConv (inv_one (G := WithConv (H →ₐ[k] k)))
    rw [h1, AlgHom.toLinearMap_convOne, one_mul, mul_one] at h
    exact LinearMap.congr_fun (congrArg ofConv h) a
  map_mul' g h := LinearMap.ext fun ξ => PointDerivation.ext fun a => by
    have hinv : pointInv (g * h).ofConv = (toConv (pointInv h.ofConv) *
        toConv (pointInv g.ofConv)).ofConv := congrArg ofConv (mul_inv_rev g h)
    refine LinearMap.congr_fun (congrArg ofConv ?_) a
    rw [PointDerivation.toConv_toForm_adjoint, hinv, AlgHom.toLinearMap_convMul,
      AlgHom.toLinearMap_convMul, Module.End.mul_apply, PointDerivation.toConv_toForm_adjoint,
      PointDerivation.toConv_toForm_adjoint]
    simp only [mul_assoc]

/-- The values of the adjoint representation. -/
theorem lieAdjointRepresentation_apply (g : WithConv (H →ₐ[k] k)) (ξ : PointDerivation k H) :
    lieAdjointRepresentation k H g ξ = PointDerivation.adjoint g.ofConv ξ :=
  rfl

end HopfAlgebra
