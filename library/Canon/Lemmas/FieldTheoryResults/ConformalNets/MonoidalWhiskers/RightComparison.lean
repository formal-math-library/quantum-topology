/-
The comparison of a whisker of tensor products with the tensor product of whiskers.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.HorizontalMaps.Split
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalWhiskers.BoundedVectors
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalWhiskers.Splitting
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalWhiskers.Vacuum
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorTensorLaws.HorizontalInterchange

/-!
# Whiskers of tensor products

The whisker of a tensor product of two sectors with a tensor product of two defects is the tensor
product of the two whiskers, by an isomorphism over the comparisons of composites of tensor
products of defects. Its operator is the interchange of horizontal fusion and tensor product,
after the comparison of vacuum sectors.

## Main definitions

* `FieldTheoryResults.ConformalNets.Operations.splitWhiskerRight`: the comparison.
-/

open CategoryTheory VonNeumannAlgebra VonNeumannAlgebra.HilbertTensor ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open SectorObj (upperFunctor lowerFunctor)
open BiInterval (isUpper_standard isLower_standard_reverse)

/-- The image of a composite of three, from the images of the three. -/
theorem map_comp₃_eq {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) {X Y Z W : C}
    {a : X ⟶ Y} {b : Y ⟶ Z} {c : Z ⟶ W} {a' : F.obj X ⟶ F.obj Y} {b' : F.obj Y ⟶ F.obj Z}
    {c' : F.obj Z ⟶ F.obj W} (ha : F.map a = a') (hb : F.map b = b') (hc : F.map c = c') :
    F.map (a ≫ b ≫ c) = a' ≫ b' ≫ c' := by
  rw [F.map_comp, F.map_comp, ha, hb, hc]

namespace Operations

variable (O : Operations) (M : O.MiddleSplitting) {H H' : SectorObj} {Y Y' : DefectObj}

/-- The tensor products of a composable sector and defect and of two others are composable. -/
theorem tensor_whiskerable (e : H.tgt = Y.src) (e' : H'.tgt = Y'.src) :
    (SectorObj.tensor H H').tgt = (DefectObj.tensor Y Y').src :=
  congrArg₂ FiniteNet.tensor e e'

/-- The property of the operator of the comparison. -/
abbrev IsRightWhiskerSplit (e : H.tgt = Y.src) (e' : H'.tgt = Y'.src)
    (T : (O.whiskerRightObj (SectorObj.tensor H H') (DefectObj.tensor Y Y')
        (tensor_whiskerable e e')).sector.sector.space →L[ℂ]
      (SectorObj.tensor (O.whiskerRightObj H Y e)
        (O.whiskerRightObj H' Y' e')).sector.sector.space) : Prop :=
  IsHorizontalInterchange (O.rightFusion H.sector (castSrc e))
    (O.rightFusion H'.sector (castSrc e'))
    (O.rightFusion (SectorObj.tensor H H').sector (castSrc (tensor_whiskerable e e')))
    (M.iso H.tgt H'.tgt) (SectorObj.space H H') (O.castVacuumSpace e e')
    (SectorObj.space (O.whiskerRightObj H Y e) (O.whiskerRightObj H' Y' e')) T

/-- There is a morphism over the comparisons of composites with the property. -/
theorem exists_splitWhiskerRight (e : H.tgt = Y.src) (e' : H'.tgt = Y'.src) :
    ∃ k : O.whiskerRightObj (SectorObj.tensor H H') (DefectObj.tensor Y Y')
          (tensor_whiskerable e e') ⟶
        SectorObj.tensor (O.whiskerRightObj H Y e) (O.whiskerRightObj H' Y' e'),
      upperFunctor.map k =
          O.splitTensor (X := upperFunctor.obj H) (X' := upperFunctor.obj H') e e' ∧
        lowerFunctor.map k =
          O.splitTensor (X := lowerFunctor.obj H) (X' := lowerFunctor.obj H') e e' ∧
        Function.Bijective k.toCLM ∧ O.IsRightWhiskerSplit M e e' k.toCLM := by
  have hU := SectorObj.isTensor H H'
  have hV := O.isTensor_castVacuumSpace e e'
  have hW := SectorObj.isTensor (O.whiskerRightObj H Y e) (O.whiskerRightObj H' Y' e')
  have hw := (M.isTensorSplit H.tgt H'.tgt)
  let c := O.rightFusion (SectorObj.tensor H H').sector (castSrc (tensor_whiskerable e e'))
  let W := SectorObj.space (O.whiskerRightObj H Y e) (O.whiskerRightObj H' Y' e')
  obtain ⟨u, hu⟩ := exists_unitary_isHorizontalInterchange hU hV hw W
    (O.rightFusion H.sector (castSrc e)) (O.rightFusion H'.sector (castSrc e')) c
  let a := O.splitTensor (X := upperFunctor.obj H) (X' := upperFunctor.obj H') e e'
  let b := O.splitTensor (X := lowerFunctor.obj H) (X' := lowerFunctor.obj H') e e'
  have hs : a.src = b.src := (O.splitTensor_src (X := upperFunctor.obj H)
    (X' := upperFunctor.obj H') e e').trans (O.splitTensor_src (X := lowerFunctor.obj H)
      (X' := lowerFunctor.obj H') e e').symm
  have ht : a.tgt = b.tgt := (O.splitTensor_tgt (X := upperFunctor.obj H)
    (X' := upperFunctor.obj H') e e').trans (O.splitTensor_tgt (X := lowerFunctor.obj H)
      (X' := lowerFunctor.obj H') e e').symm
  let ε : DefectIsoOver a.src a.tgt _ _ :=
    ⟨b.iso.hom, b.iso.bijective, b.iso.natural,
      fun q x => by rw [hs]; exact b.iso.natural_white q x,
      fun q x => by rw [ht]; exact b.iso.natural_black q x⟩
  obtain ⟨k, k₁, k₂, k₃, k₄, hk⟩ := exists_sectorHom_of_bimodule
    (H := O.whiskerRightObj (SectorObj.tensor H H') (DefectObj.tensor Y Y')
      (tensor_whiskerable e e'))
    (K := SectorObj.tensor (O.whiskerRightObj H Y e) (O.whiskerRightObj H' Y' e')) a.iso ε
    u.toContinuousLinearEquiv.toContinuousLinearMap
    (hu.comp_upper hU hV hW hw (κ := a.iso.hom BiInterval.standard)
      (O.isTensorMap_splitTensor (X := upperFunctor.obj H) (X' := upperFunctor.obj H') e e'
        BiInterval.standard).1
      (O.isTensorMap_splitTensor (X := upperFunctor.obj H) (X' := upperFunctor.obj H') e e'
        BiInterval.standard).2)
    (fun y => (hu.comp_lower hU hV hW hw (κ := b.iso.hom BiInterval.standard.reverse)
      (O.isTensorMap_splitTensor (X := lowerFunctor.obj H) (X' := lowerFunctor.obj H') e e'
        BiInterval.standard.reverse).1
      (O.isTensorMap_splitTensor (X := lowerFunctor.obj H) (X' := lowerFunctor.obj H') e e'
        BiInterval.standard.reverse).2 _).trans (congrArg (fun A => A ∘L _)
        (congrArg _ (b.iso.natural BiInterval.standard.flip y))))
  exact ⟨k, DefectHom.ext k₁ k₂ k₃, DefectHom.ext (k₁.trans hs) (k₂.trans ht) k₄,
    hk ▸ u.bijective, hk ▸ hu⟩

/-- The comparison of a whisker of tensor products with the tensor product of whiskers. -/
def splitWhiskerRight (e : H.tgt = Y.src) (e' : H'.tgt = Y'.src) :
    O.whiskerRightObj (SectorObj.tensor H H') (DefectObj.tensor Y Y')
        (tensor_whiskerable e e') ⟶
      SectorObj.tensor (O.whiskerRightObj H Y e) (O.whiskerRightObj H' Y' e') :=
  (O.exists_splitWhiskerRight M e e').choose

/-- Its upper defect is the comparison of composites. -/
theorem upper_splitWhiskerRight (e : H.tgt = Y.src) (e' : H'.tgt = Y'.src) :
    upperFunctor.map (O.splitWhiskerRight M e e') =
      O.splitTensor (X := upperFunctor.obj H) (X' := upperFunctor.obj H') e e' :=
  (O.exists_splitWhiskerRight M e e').choose_spec.1

/-- Its lower defect is the comparison of composites. -/
theorem lower_splitWhiskerRight (e : H.tgt = Y.src) (e' : H'.tgt = Y'.src) :
    lowerFunctor.map (O.splitWhiskerRight M e e') =
      O.splitTensor (X := lowerFunctor.obj H) (X' := lowerFunctor.obj H') e e' :=
  (O.exists_splitWhiskerRight M e e').choose_spec.2.1

/-- It is an isomorphism. -/
theorem isIso_splitWhiskerRight (e : H.tgt = Y.src) (e' : H'.tgt = Y'.src) :
    IsIso (O.splitWhiskerRight M e e') :=
  SectorObj.isIso_of_bijective _ (O.exists_splitWhiskerRight M e e').choose_spec.2.2.1

/-- It carries a fused product of tensor products to the tensor product of the fused products. -/
theorem isRightWhiskerSplit_splitWhiskerRight (e : H.tgt = Y.src) (e' : H'.tgt = Y'.src) :
    O.IsRightWhiskerSplit M e e' (O.splitWhiskerRight M e e').toCLM :=
  (O.exists_splitWhiskerRight M e e').choose_spec.2.2.2

/-- The comparison on a fused product of tensor products. -/
theorem splitWhiskerRight_apply (e : H.tgt = Y.src) (e' : H'.tgt = Y'.src)
    {ξ₁ : (O.middle H.tgt).boundedVectors H.sector.sector.firstBimodule}
    {ξ₂ : (O.middle H'.tgt).boundedVectors H'.sector.sector.firstBimodule}
    {ξ : (O.middle (H.tgt.tensor H'.tgt)).boundedVectors
      (SectorObj.tensor H H').sector.sector.firstBimodule}
    (hξ : ∀ v, SectorObj.space H H' (ξ.1 v) =
      map ξ₁.1 ξ₂.1 (M.iso H.tgt H'.tgt v))
    (η₁ : (O.vacuumFunctor.obj (castObj e)).sector.sector.space)
    (η₂ : (O.vacuumFunctor.obj (castObj e')).sector.sector.space) :
    (O.splitWhiskerRight M e e').toCLM
        ((O.rightFusion (SectorObj.tensor H H').sector (castSrc (tensor_whiskerable e e'))).iso
          ((O.rightFusion (SectorObj.tensor H H').sector
              (castSrc (tensor_whiskerable e e'))).product.tmul ξ
            ((O.castVacuumSpace e e').symm (tensorVector η₁ η₂)))) =
      (SectorObj.space (O.whiskerRightObj H Y e) (O.whiskerRightObj H' Y' e')).symm (tensorVector
        ((O.rightFusion H.sector (castSrc e)).iso
          ((O.rightFusion H.sector (castSrc e)).product.tmul ξ₁ η₁))
        ((O.rightFusion H'.sector (castSrc e')).iso
          ((O.rightFusion H'.sector (castSrc e')).product.tmul ξ₂ η₂))) :=
  (SectorObj.space (O.whiskerRightObj H Y e) (O.whiskerRightObj H' Y' e')).injective
    ((O.isRightWhiskerSplit_splitWhiskerRight M e e' ξ₁ ξ₂ ξ η₁ η₂ hξ).trans
      (LinearIsometryEquiv.apply_symm_apply
        (SectorObj.space (O.whiskerRightObj H Y e) (O.whiskerRightObj H' Y' e')) _).symm)

end Operations

end FieldTheoryResults.ConformalNets
