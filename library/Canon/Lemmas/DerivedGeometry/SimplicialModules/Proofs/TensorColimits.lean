import Canon.Lemmas.DerivedGeometry.SimplicialModules.Proofs.FibreColimits
import Canon.Lemmas.DerivedGeometry.SimplicialModules.SlotColimits
import Canon.Lemmas.InfinityCat.TensorColimitsComm

/-!
# Tensor products of modules over a simplicial algebra preserve colimits

The transports of pairs with a fixed member preserve colimits, so the modules over a simplicial
algebra are compatible with small colimits.

## Main results

* `DerivedGeometry.isCompatibleWithColimitsOfShape_algebraModulesProj`.
* `DerivedGeometry.isCompatibleWithColimitsOfShape_familyFibreProj_simplicialModuleFamilyProj`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  InfinityCat.RelativeLocalization SimplicialDifferential CobordismGeneral.Localisation

namespace DerivedGeometry

open SimplicialModuleTuple

variable {k : Type u} [CommRing k]

/-- **The modules over a simplicial algebra are compatible with small colimits.** -/
theorem isCompatibleWithColimitsOfShape_algebraModulesProj
    (A : SimplicialObject (CommAlgCat.{u} k)) (K : SSet.{u + 1})
    (hK : ∀ n, Small.{u} (K.obj n)) :
    IsCompatibleWithColimitsOfShape K (𝟙 NFin.{u + 1}) (algebraModulesProj A) := by
  have hp := isSymmetricMonoidal_algebraModulesProj A
  have := hp.isCoCartesianFibration.1
  have : Quasicategory (underlying (algebraModulesProj A) : SSet.{u + 1}) :=
    quasicategory_fibre _ _
  refine (isCompatibleWithColimitsOfShape_id_iff K _).2 ⟨?_, fun n i V G hG => ?_⟩
  · obtain ⟨l, hl, -⟩ := exists_localisations_algebraModules A
    exact hasColimitsOfShape_totalQuasiIsos_localisation
      (D := ⟨(underlying (algebraModulesProj A) : SSet.{u + 1}), inferInstance⟩)
      (isLocalizationAt_nerveMap_fibreResolution_comp A hl) hK
  · obtain ⟨F, ι, hι⟩ := exists_transportFunctor A (FinPtd.fold.{u + 1} 2)
    obtain ⟨l, N, hl, hl'⟩ := exists_localisation_isTensorFunctor ι hι hG
    exact preservesColimitsOfShape_of_slotTransport ι hι N hl hl' K

/-- **The fibres of the family of modules over simplicial algebras are compatible with small
colimits.** -/
theorem isCompatibleWithColimitsOfShape_familyFibreProj_simplicialModuleFamilyProj
    (s : (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) _⦋0⦌) (K : SSet.{u + 1})
    (hK : ∀ n, Small.{u} (K.obj n)) :
    IsCompatibleWithColimitsOfShape K (𝟙 NFin.{u + 1})
      (familyFibreProj (simplicialModuleFamilyProj k) s) := by
  obtain ⟨A, rfl⟩ := nerveEquiv.symm.surjective s
  exact isCompatibleWithColimitsOfShape_algebraModulesProj A K hK

end DerivedGeometry
