import Canon.Lemmas.ClassicalLanglands.LocalFrame.OperatorEquiv
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.InverseImage
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Inverse images along an isomorphism of algebras

Modules over the differential operators of an algebra are modules over those of an isomorphic
algebra, and these are their inverse images.

## Main definitions

* `DerivedGeometry.SmoothCrystals.alongEquiv`: the functor.
* `DerivedGeometry.SmoothCrystals.inverseImageEquivIso`: the comparison.
-/

noncomputable section

universe u

open CategoryTheory TensorProduct

namespace DerivedGeometry.SmoothCrystals

attribute [local instance] functionsModule

variable {k A R : Type u} [CommRing k] [CommRing A] [Algebra k A] [CommRing R] [Algebra k R]
  [Algebra A R] [IsScalarTower k A R] [∀ n, Module.Finite A (PrincipalParts k A n)]
  [∀ n, Module.Projective A (PrincipalParts k A n)] (e : A ≃ₐ[k] R)

/-- The operators on an isomorphic algebra. -/
abbrev operatorsBack : differentialOperators k R →+* differentialOperators k A :=
  (differentialOperatorsEquiv e.symm).toRingEquiv.toRingHom

/-- Modules over the operators of an algebra as modules over those of an isomorphic one. -/
abbrev alongEquiv :
    ModuleCat.{u} (differentialOperators k A) ⥤ ModuleCat.{u} (differentialOperators k R) :=
  ModuleCat.restrictScalars.{u} (operatorsBack e)

omit [Algebra A R] [IsScalarTower k A R] [∀ n, Module.Finite A (PrincipalParts k A n)]
  [∀ n, Module.Projective A (PrincipalParts k A n)] in
instance isEquivalence_alongEquiv : (alongEquiv e).IsEquivalence := by
  let d : differentialOperators k R ≃+* differentialOperators k A :=
    (differentialOperatorsEquiv e.symm).toRingEquiv
  let E : ModuleCat.{u} (differentialOperators k A) ≌ ModuleCat.{u} (differentialOperators k R) :=
    ModuleCat.restrictScalarsEquivalenceOfRingEquiv d
  exact E.isEquivalence_functor

variable (he : ∀ a, algebraMap A R a = e a) (M : ModuleCat.{u} (differentialOperators k A))

include he in
/-- Operators act on the inverse image along an isomorphism through this isomorphism. -/
theorem inducedAction_one_tmul (P : differentialOperators k R) (m : M) :
    inducedAction M (mulOperator_smul M) P ((1 : R) ⊗ₜ[A] m) =
      (1 : R) ⊗ₜ[A] (operatorsBack e P • m) := by
  let Q : operators k A A := ⟨_, (mem_operators k A A).2 (operatorsBack e P).2⟩
  rw [inducedAction_tmul, show postcompose k A R P ((1 : R) ⊗ₜ[A] oneOperator k A) =
    (1 : R) ⊗ₜ[A] Q from transfer_ext fun r => ?_, LinearMap.lTensor_tmul, actionMap_apply]
  · rfl
  · rw [contract_postcompose]
    have h : (operatorsBack e P : Module.End k A) r = e.symm ((P : Module.End k R) (e r)) := rfl
    simpa [Q, oneOperator, Algebra.smul_def, he] using
      ((congrArg e h).trans (e.apply_symm_apply _)).symm

omit [IsScalarTower k A R] [∀ n, Module.Finite A (PrincipalParts k A n)]
  [∀ n, Module.Projective A (PrincipalParts k A n)] in
include he in
/-- Each element of the inverse image along an isomorphism comes from one element. -/
theorem bijective_one_tmul : Function.Bijective fun m : M => (1 : R) ⊗ₜ[A] m := by
  have h : Function.Bijective (algebraMap A R) := by
    rw [show ⇑(algebraMap A R) = e from funext he]
    exact e.bijective
  let l : A ≃ₗ[A] R := LinearEquiv.ofBijective (Algebra.linearMap A R) h
  have hl := ((TensorProduct.lid A M).symm.trans (TensorProduct.congr l
    (LinearEquiv.refl A M))).bijective
  refine (congrArg Function.Bijective (funext fun m => ?_)).mp hl
  exact congrArg (· ⊗ₜ[A] m) (map_one (algebraMap A R))

/-- A module as its inverse image along an isomorphism. -/
def toInverseImage : (alongEquiv e).obj M →ₗ[differentialOperators k R]
    (inverseImage k A R).obj M where
  toFun m := (1 : R) ⊗ₜ[A] (show M from m)
  map_add' m m' := TensorProduct.tmul_add 1 (show M from m) (show M from m')
  map_smul' P m := (inducedAction_one_tmul e he M P m).symm

/-- **The inverse image along an isomorphism** is the module itself. -/
def inverseImageEquivIso : alongEquiv e ≅ inverseImage k A R :=
  NatIso.ofComponents (fun M => (LinearEquiv.ofBijective (toInverseImage e he M)
    (bijective_one_tmul e he M)).toModuleIso) fun f => by
      exact ModuleCat.hom_ext (LinearMap.ext fun m =>
        (LinearMap.lTensor_tmul R (functionsMap f) 1 (show _ from m)).symm)

end DerivedGeometry.SmoothCrystals

end
