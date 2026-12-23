/-
The comparison of a left whisker of tensor products with the tensor product of left whiskers.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.HorizontalMaps.Split
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalWhiskers.BoundedVectors
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalWhiskers.LeftMaps
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalWhiskers.Splitting
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorTensorLaws.HorizontalInterchange

/-!
# Left whiskers of tensor products

The whisker of a tensor product of two defects with a tensor product of two sectors is the tensor
product of the two whiskers, by an isomorphism over the comparisons of composites of tensor
products of defects. Its operator is the interchange of horizontal fusion and tensor product,
after the comparison of vacuum sectors.

## Main definitions

* `FieldTheoryResults.ConformalNets.Operations.vacuumTensorSpace`: the vacuum sector of a tensor product of
  defects as a tensor product.
* `FieldTheoryResults.ConformalNets.Operations.splitWhiskerLeft`: the comparison.
-/

open CategoryTheory VonNeumannAlgebra VonNeumannAlgebra.HilbertTensor ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open SectorObj (upperFunctor lowerFunctor)
open BiInterval (isUpper_standard isLower_standard_reverse)

namespace Operations

variable (O : Operations) (M : O.MiddleSplitting) {H H' : SectorObj} {Y Y' : DefectObj}

/-- The vacuum sector of a tensor product of defects as the tensor product of theirs. -/
def vacuumTensorSpace (Y Y' : DefectObj) :
    (O.vacuumFunctor.obj (DefectObj.tensor Y Y')).sector.sector.space ≃ₗᵢ[ℂ]
      HilbertTensor (O.vacuumFunctor.obj Y).sector.sector.space
        (O.vacuumFunctor.obj Y').sector.sector.space :=
  O.castVacuumSpace (Y := Y) (Y' := Y') rfl rfl

/-- It makes the vacuum sector a tensor product of sectors. -/
theorem isTensor_vacuumTensorSpace (Y Y' : DefectObj) :
    Sector.IsTensor (DefectObj.tensorProduct Y Y') (DefectObj.tensorProduct Y Y')
      (O.vacuumFunctor.obj Y).sector.sector (O.vacuumFunctor.obj Y').sector.sector
      (O.vacuumFunctor.obj (DefectObj.tensor Y Y')).sector.sector (O.vacuumTensorSpace Y Y') :=
  O.isTensor_castVacuumSpace (Y := Y) (Y' := Y') rfl rfl

/-- Its inverse is the comparison of vacuum sectors. -/
theorem vacuumTensorSpace_symm (Y Y' : DefectObj) (t : HilbertTensor
    (O.vacuumFunctor.obj Y).sector.sector.space (O.vacuumFunctor.obj Y').sector.sector.space) :
    (O.vacuumTensorSpace Y Y').symm t = (O.vacuumComparison Y Y').toCLM
      ((SectorObj.space (O.vacuumFunctor.obj Y) (O.vacuumFunctor.obj Y')).symm t) :=
  O.castVacuumSpace_symm (Y := Y) (Y' := Y') rfl rfl t

/-- The tensor products of a composable defect and sector and of two others are composable. -/
theorem tensor_leftWhiskerable (e : Y.tgt = H.src) (e' : Y'.tgt = H'.src) :
    (DefectObj.tensor Y Y').tgt = (SectorObj.tensor H H').src :=
  tensor_castable e e'

/-- The property of the operator of the comparison. -/
abbrev IsLeftWhiskerSplit (e : Y.tgt = H.src) (e' : Y'.tgt = H'.src)
    (T : (O.whiskerLeftObj (DefectObj.tensor Y Y') (SectorObj.tensor H H')
        (tensor_leftWhiskerable e e')).sector.sector.space →L[ℂ]
      (SectorObj.tensor (O.whiskerLeftObj Y H e)
        (O.whiskerLeftObj Y' H' e')).sector.sector.space) : Prop :=
  IsHorizontalInterchange (O.leftFusion Y.defect (castSector e))
    (O.leftFusion Y'.defect (castSector e'))
    (O.leftFusion (DefectObj.tensor Y Y').defect (castSector (tensor_leftWhiskerable e e')))
    (M.iso Y.tgt Y'.tgt) (O.vacuumTensorSpace Y Y') (castSectorSpace e e')
    (SectorObj.space (O.whiskerLeftObj Y H e) (O.whiskerLeftObj Y' H' e')) T

/-- There is a morphism over the comparisons of composites with the property. -/
theorem exists_splitWhiskerLeft (e : Y.tgt = H.src) (e' : Y'.tgt = H'.src) :
    ∃ k : O.whiskerLeftObj (DefectObj.tensor Y Y') (SectorObj.tensor H H')
          (tensor_leftWhiskerable e e') ⟶
        SectorObj.tensor (O.whiskerLeftObj Y H e) (O.whiskerLeftObj Y' H' e'),
      upperFunctor.map k =
          O.splitTensor (Y := upperFunctor.obj H) (Y' := upperFunctor.obj H') e e' ∧
        lowerFunctor.map k =
          O.splitTensor (Y := lowerFunctor.obj H) (Y' := lowerFunctor.obj H') e e' ∧
        Function.Bijective k.toCLM ∧ O.IsLeftWhiskerSplit M e e' k.toCLM := by
  have hU := O.isTensor_vacuumTensorSpace Y Y'
  have hV := isTensor_castSectorSpace e e'
  have hW := SectorObj.isTensor (O.whiskerLeftObj Y H e) (O.whiskerLeftObj Y' H' e')
  have hw := (M.isTensorSplit Y.tgt Y'.tgt)
  let c := O.leftFusion (DefectObj.tensor Y Y').defect
    (castSector (tensor_leftWhiskerable e e'))
  let W := SectorObj.space (O.whiskerLeftObj Y H e) (O.whiskerLeftObj Y' H' e')
  obtain ⟨u, hu⟩ := exists_unitary_isHorizontalInterchange hU hV hw W
    (O.leftFusion Y.defect (castSector e)) (O.leftFusion Y'.defect (castSector e')) c
  let a := O.splitTensor (Y := upperFunctor.obj H) (Y' := upperFunctor.obj H') e e'
  let b := O.splitTensor (Y := lowerFunctor.obj H) (Y' := lowerFunctor.obj H') e e'
  have hs : a.src = b.src := (O.splitTensor_src (Y := upperFunctor.obj H)
    (Y' := upperFunctor.obj H') e e').trans (O.splitTensor_src (Y := lowerFunctor.obj H)
      (Y' := lowerFunctor.obj H') e e').symm
  have ht : a.tgt = b.tgt := (O.splitTensor_tgt (Y := upperFunctor.obj H)
    (Y' := upperFunctor.obj H') e e').trans (O.splitTensor_tgt (Y := lowerFunctor.obj H)
      (Y' := lowerFunctor.obj H') e e').symm
  let ε : DefectIsoOver a.src a.tgt _ _ :=
    ⟨b.iso.hom, b.iso.bijective, b.iso.natural,
      fun q x => by rw [hs]; exact b.iso.natural_white q x,
      fun q x => by rw [ht]; exact b.iso.natural_black q x⟩
  obtain ⟨k, k₁, k₂, k₃, k₄, hk⟩ := exists_sectorHom_of_bimodule
    (H := O.whiskerLeftObj (DefectObj.tensor Y Y') (SectorObj.tensor H H')
      (tensor_leftWhiskerable e e'))
    (K := SectorObj.tensor (O.whiskerLeftObj Y H e) (O.whiskerLeftObj Y' H' e')) a.iso ε
    u.toContinuousLinearEquiv.toContinuousLinearMap
    (hu.comp_upper hU hV hW hw (κ := a.iso.hom BiInterval.standard)
      (O.isTensorMap_splitTensor (Y := upperFunctor.obj H) (Y' := upperFunctor.obj H') e e'
        BiInterval.standard).1
      (O.isTensorMap_splitTensor (Y := upperFunctor.obj H) (Y' := upperFunctor.obj H') e e'
        BiInterval.standard).2)
    (fun y => (hu.comp_lower hU hV hW hw (κ := b.iso.hom BiInterval.standard.reverse)
      (O.isTensorMap_splitTensor (Y := lowerFunctor.obj H) (Y' := lowerFunctor.obj H') e e'
        BiInterval.standard.reverse).1
      (O.isTensorMap_splitTensor (Y := lowerFunctor.obj H) (Y' := lowerFunctor.obj H') e e'
        BiInterval.standard.reverse).2 _).trans (congrArg (fun A => A ∘L _)
        (congrArg _ (b.iso.natural BiInterval.standard.flip y))))
  exact ⟨k, DefectHom.ext k₁ k₂ k₃, DefectHom.ext (k₁.trans hs) (k₂.trans ht) k₄,
    hk ▸ u.bijective, hk ▸ hu⟩

/-- The comparison of a left whisker of tensor products with the tensor product of left
whiskers. -/
def splitWhiskerLeft (e : Y.tgt = H.src) (e' : Y'.tgt = H'.src) :
    O.whiskerLeftObj (DefectObj.tensor Y Y') (SectorObj.tensor H H')
        (tensor_leftWhiskerable e e') ⟶
      SectorObj.tensor (O.whiskerLeftObj Y H e) (O.whiskerLeftObj Y' H' e') :=
  (O.exists_splitWhiskerLeft M e e').choose

/-- Its upper defect is the comparison of composites. -/
theorem upper_splitWhiskerLeft (e : Y.tgt = H.src) (e' : Y'.tgt = H'.src) :
    upperFunctor.map (O.splitWhiskerLeft M e e') =
      O.splitTensor (Y := upperFunctor.obj H) (Y' := upperFunctor.obj H') e e' :=
  (O.exists_splitWhiskerLeft M e e').choose_spec.1

/-- Its lower defect is the comparison of composites. -/
theorem lower_splitWhiskerLeft (e : Y.tgt = H.src) (e' : Y'.tgt = H'.src) :
    lowerFunctor.map (O.splitWhiskerLeft M e e') =
      O.splitTensor (Y := lowerFunctor.obj H) (Y' := lowerFunctor.obj H') e e' :=
  (O.exists_splitWhiskerLeft M e e').choose_spec.2.1

/-- It is an isomorphism. -/
theorem isIso_splitWhiskerLeft (e : Y.tgt = H.src) (e' : Y'.tgt = H'.src) :
    IsIso (O.splitWhiskerLeft M e e') :=
  SectorObj.isIso_of_bijective _ (O.exists_splitWhiskerLeft M e e').choose_spec.2.2.1

/-- It carries a fused product of tensor products to the tensor product of the fused products. -/
theorem isLeftWhiskerSplit_splitWhiskerLeft (e : Y.tgt = H.src) (e' : Y'.tgt = H'.src) :
    O.IsLeftWhiskerSplit M e e' (O.splitWhiskerLeft M e e').toCLM :=
  (O.exists_splitWhiskerLeft M e e').choose_spec.2.2.2

/-- The comparison on a fused product of tensor products. -/
theorem splitWhiskerLeft_apply (e : Y.tgt = H.src) (e' : Y'.tgt = H'.src)
    {ξ₁ : (O.middle Y.tgt).boundedVectors (O.vacuumFunctor.obj Y).sector.sector.firstBimodule}
    {ξ₂ : (O.middle Y'.tgt).boundedVectors (O.vacuumFunctor.obj Y').sector.sector.firstBimodule}
    {ξ : (O.middle (Y.tgt.tensor Y'.tgt)).boundedVectors
      (O.vacuumFunctor.obj (DefectObj.tensor Y Y')).sector.sector.firstBimodule}
    (hξ : ∀ v, O.vacuumTensorSpace Y Y' (ξ.1 v) =
      map ξ₁.1 ξ₂.1 (M.iso Y.tgt Y'.tgt v))
    (η₁ : (castSectorObj e).sector.sector.space) (η₂ : (castSectorObj e').sector.sector.space) :
    (O.splitWhiskerLeft M e e').toCLM
        ((O.leftFusion (DefectObj.tensor Y Y').defect
            (castSector (tensor_leftWhiskerable e e'))).iso
          ((O.leftFusion (DefectObj.tensor Y Y').defect
              (castSector (tensor_leftWhiskerable e e'))).product.tmul ξ
            ((castSectorSpace e e').symm (tensorVector η₁ η₂)))) =
      (SectorObj.space (O.whiskerLeftObj Y H e) (O.whiskerLeftObj Y' H' e')).symm (tensorVector
        ((O.leftFusion Y.defect (castSector e)).iso
          ((O.leftFusion Y.defect (castSector e)).product.tmul ξ₁ η₁))
        ((O.leftFusion Y'.defect (castSector e')).iso
          ((O.leftFusion Y'.defect (castSector e')).product.tmul ξ₂ η₂))) :=
  (SectorObj.space (O.whiskerLeftObj Y H e) (O.whiskerLeftObj Y' H' e')).injective
    ((O.isLeftWhiskerSplit_splitWhiskerLeft M e e' ξ₁ ξ₂ ξ η₁ η₂ hξ).trans
      (LinearIsometryEquiv.apply_symm_apply
        (SectorObj.space (O.whiskerLeftObj Y H e) (O.whiskerLeftObj Y' H' e')) _).symm)

end Operations

end FieldTheoryResults.ConformalNets
