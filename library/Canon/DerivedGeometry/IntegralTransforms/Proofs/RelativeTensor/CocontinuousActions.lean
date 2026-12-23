import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.Pushforward
import Canon.FurtherTheory.QCModule
import Canon.Lemmas.DerivedGeometry.AlgebraPushouts
import Canon.Lemmas.DerivedGeometry.SimplicialModules.Proofs.TensorColimits
import Canon.Lemmas.FurtherTheory.ModuleAlong.Cocontinuous
import Canon.Lemmas.FoundationalLemmas.MonoidalTensorUnique
import Canon.Lemmas.FoundationalLemmas.SiftedComplete.Binary
import Canon.Lemmas.InfinityCat.MonoidalProductOfSymmetric

/-!
# Sheaves are cocontinuously tensored over sheaves on the base

For a map `f : X ⟶ Y` of prestacks, sheaves on `X`, as left and as right tensored over sheaves on
`Y` through pullback, have small colimits, and tensor products and actions preserve them in each
variable.

## Main results

* `DerivedGeometry.Prestack.hasSmallColimits_qc`
* `DerivedGeometry.Prestack.preservesColimitsInEachVariable_of_isMonoidalProduct`
* `DerivedGeometry.Prestack.isCocontinuouslyTensored_qc`
* `DerivedGeometry.Prestack.isCocontinuouslyTensored_right_qc`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory SSet InfinityCat FurtherTheory
open InfinityCat.SymmetricMonoidalInfinityCategory

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- Sheaves have small colimits. -/
theorem hasSmallColimits_qc (Y : Prestack k) :
    HasSmallColimits.{u} (deltaUnderlying 1 (associativeMonoidal (qcProj Y)) : SSet.{u + 1}) := by
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  have := isSymmetricMonoidal_qcProj hq Y
  have := isIso_associativeUnderlying (qcProj Y)
  exact exists_isColimitCocone_of_iso (asIso (associativeUnderlying (qcProj Y))).symm
    (qc_stable_cocomplete hq Y).2.1

/-- Tensor products of sheaves preserve small colimits in each variable. -/
theorem preservesColimitsInEachVariable_of_isMonoidalProduct (Y : Prestack k)
    {T : (deltaUnderlying 1 (associativeMonoidal (qcProj Y)) : SSet.{u + 1}) ⊗
        (deltaUnderlying 1 (associativeMonoidal (qcProj Y)) : SSet.{u + 1}) ⟶
      deltaUnderlying 1 (associativeMonoidal (qcProj Y))}
    (hT : IsMonoidalProduct (associativeMonoidal (qcProj Y)) T) :
    PreservesColimitsInEachVariable.{u} T := by
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  have := isSymmetricMonoidal_qcProj hq Y
  have := isIso_associativeUnderlying (qcProj Y)
  have := (isDeltaMonoidal_associativeMonoidal (qcProj Y)).isCoCartesianFibration.1
  have := quasicategory_nDelta_one.{u + 1}
  have := quasicategory_fibre (associativeMonoidal (qcProj Y)) (NDelta.corolla.{u + 1} 1)
  have : SSet.Quasicategory (underlying (qcProj Y) : SSet.{u + 1}) :=
    (qc_stable_cocomplete hq Y).1.quasicategory
  obtain ⟨T₀, hT₀⟩ := FoundationalLemmas.exists_isTensorProduct (qcMonoidal hq Y)
  have hα := isEquivalence_of_isIso (associativeUnderlying (qcProj Y))
  have h := (FoundationalLemmas.MonoidalTensor.areNaturallyEquivalent_of_isMonoidalProduct hT
    hT₀.isMonoidalProduct).comp_right (associativeUnderlying (qcProj Y))
  simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id] at h
  exact ModuleAlong.preservesColimitsInEachVariable_of_comp hα
    hα.preservesSmallColimits hα.preservesSmallColimits (preservesColimitsInEachVariable_qc hq
      isCompatibleWithColimitsOfShape_familyFibreProj_simplicialModuleFamilyProj Y T₀ hT₀) h

variable {X Y : Prestack k} (f : X ⟶ Y)

/-- **Sheaves on `X` are cocontinuously tensored from the left over sheaves on `Y`.** -/
theorem isCocontinuouslyTensored_qc : IsCocontinuouslyTensored.{u}
    (associativeMonoidal (qcProj Y)) (qcModule f).hom := by
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  have := isSymmetricMonoidal_qcProj hq X
  have := isSymmetricMonoidal_qcProj hq Y
  exact ModuleAlong.isCocontinuouslyTensored (isDeltaMonoidal_associativeMonoidal (qcProj Y))
    (isDeltaMonoidal_associativeMonoidal (qcProj X)) (isMonoidalFunctor_qcMonoidalPullback hq f)
    (hasSmallColimits_qc Y) (fun _ => preservesColimitsInEachVariable_of_isMonoidalProduct Y)
    (hasSmallColimits_qc X) (fun _ => preservesColimitsInEachVariable_of_isMonoidalProduct X)
    (preservesSmallColimits_qcMonoidalPullback_of_commRing f)

/-- **Sheaves on `X` are cocontinuously tensored from the right over sheaves on `Y`.** -/
theorem isCocontinuouslyTensored_right_qc : IsCocontinuouslyTensored.{u}
    (reversedMonoidal (associativeMonoidal (qcProj Y))) (qcRightModule f).hom := by
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  have := isSymmetricMonoidal_qcProj hq X
  have := isSymmetricMonoidal_qcProj hq Y
  exact ModuleAlong.isCocontinuouslyTensored_right
    (isDeltaMonoidal_associativeMonoidal (qcProj Y))
    (isDeltaMonoidal_associativeMonoidal (qcProj X)) (isMonoidalFunctor_qcMonoidalPullback hq f)
    (hasSmallColimits_qc Y) (fun _ => preservesColimitsInEachVariable_of_isMonoidalProduct Y)
    (hasSmallColimits_qc X) (fun _ => preservesColimitsInEachVariable_of_isMonoidalProduct X)
    (preservesSmallColimits_qcMonoidalPullback_of_commRing f)

end DerivedGeometry.Prestack
