import Canon.Lemmas.DerivedGeometry.SmoothCrystals.CrystalFamily.Family
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Descent.TupleLocalization
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Points.Proofs.CrystalFamily
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Proofs.AssemblyLocalization
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Proofs.AssemblyTop
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Proofs.ExtendedFamilies
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.QCohComparison.Proofs.Localization

/-!
# The comparisons on smooth schemes from their local properties

Over a field of characteristic zero modules descend along flat maps and the stacks of schemes have
the points of the schemes on ordinary algebras, so the families of inverse images and of crystals
at points extend to all dg points, and the first localises complexes.  The step on crystals is
thereby reduced to two properties of any extension: on each scheme it localises complexes of
D-modules and pullback forgets the action.

## Main results

* `DerivedGeometry.exists_isCrystalPointComparison_of_single`: the crystal comparison alone.
* `DerivedGeometry.exists_crystals_equiv_dModules_of_families`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  InfinityCat.diagramMappingSimplex InfinityCat.RelativeLocalization AlgebraicGeometry

noncomputable section

namespace DerivedGeometry

open Prestack

variable {k : Type u} [Field k] [CharZero k]
  {F : (smoothSeparatedFiniteType k).FullSubcategory ⥤ Prestack k}
  (η : (smoothSeparatedFiniteType k).ι ⋙ schemeOrdinaryPoints k ⟶ F ⋙ ObjectProperty.ι _)

/-- **The comparison of crystals.**  An extension of the crystals at points in reductions whose
functors localise single complexes compares crystals with D-modules. -/
theorem exists_isCrystalPointComparison_of_single
    (hη : ∀ X, IsUniversalMapTo IsDerivedStack (η.app X))
    (hsingle : ∀ Λ, IsExtendedCrystal η (reductionPairs.family (smoothSeparatedFiniteType k)) Λ →
      ∀ X, ∃ (s : nerve (isKFlatDModuleComplex X.obj).FullSubcategory ⟶ (dModuleOver X).toSSet)
        (l : nerve (isKFlatDModuleComplex X.obj).FullSubcategory ⟶ DMod (F.obj X)),
        s ≫ (operatorFibre DModuleTuple.proj X).ι = nerveMap (DModuleTuple.single X) ∧
        l ≫ (DMod (F.obj X)).ι = s ≫ Λ X ∧
        IsLocalizationAt (nerveEdges ((SmoothCrystals.qcQuasiIso X.obj).inverseImage
          (SmoothCrystals.fromKFlat X.obj))) l) :
    ∃ Φ Λ, IsCrystalPointComparison F Φ Λ ∧
      IsExtendedCrystal η (reductionPairs.family (smoothSeparatedFiniteType k)) Λ ∧
      ∀ X, ∃ L, IsCompatibleLocalization (Λ X) L := by
  obtain ⟨Φ, Λ, hΦ, he⟩ := exists_isFamilyOver_crystalPairs_of_isUniversalMapTo η hη
    (reductionPairs.isFamily_family _ η) (reductionPairs.isCoCartesianEdge_family _)
  have hs := hsingle Λ ⟨Φ, hΦ, he⟩
  refine ⟨Φ, Λ, ⟨hΦ, fun X => ?_⟩, ⟨Φ, hΦ, he⟩, fun X => ?_⟩
  · obtain ⟨s, l, hs, hlι, hl⟩ := hs X
    exact isLocalization_of_isFamilyOver_dModuleTuple (fun _ h => h.1) hΦ X hs hlι
      (qcQuasiIso_inverseImage_fromKFlat X.obj ▸ hl)
  · obtain ⟨s, l, hs, hlι, hl⟩ := hs X
    have := X.property.2.2
    have : X.obj.left.IsSeparated := ⟨by
      rw [Limits.terminal.hom_ext (Limits.terminal.from X.obj.left)
        (X.obj.hom ≫ Limits.terminal.from _)]
      infer_instance⟩
    have : CompactSpace X.obj.left := QuasiCompact.compactSpace_of_compactSpace X.obj.hom
    exact exists_isCompatibleLocalization_of_isLocalizationAt hs hlι hl

/-- **The step on crystals from families.**  It is enough that the functors of families extending
the crystals at points in reductions localise complexes on each scheme and forget the action. -/
theorem exists_crystals_equiv_dModules_of_families (k : Type u) [Field k] [CharZero k]
    (hsingle : ∀ (F : (smoothSeparatedFiniteType k).FullSubcategory ⥤ Prestack k)
      (η : (smoothSeparatedFiniteType k).ι ⋙ schemeOrdinaryPoints k ⟶ F ⋙ ObjectProperty.ι _),
      (∀ X, IsUniversalMapTo IsDerivedStack (η.app X)) → ∀ Λ,
      IsExtendedCrystal η (reductionPairs.family (smoothSeparatedFiniteType k)) Λ → ∀ X,
      ∃ (s : nerve (isKFlatDModuleComplex X.obj).FullSubcategory ⟶ (dModuleOver X).toSSet)
        (l : nerve (isKFlatDModuleComplex X.obj).FullSubcategory ⟶ DMod (F.obj X)),
        s ≫ (operatorFibre DModuleTuple.proj X).ι = nerveMap (DModuleTuple.single X) ∧
        l ≫ (DMod (F.obj X)).ι = s ≫ Λ X ∧
        IsLocalizationAt (nerveEdges ((SmoothCrystals.qcQuasiIso X.obj).inverseImage
          (SmoothCrystals.fromKFlat X.obj))) l)
    (hforget : ∀ (F : (smoothSeparatedFiniteType k).FullSubcategory ⥤ Prestack k)
      (η : (smoothSeparatedFiniteType k).ι ⋙ schemeOrdinaryPoints k ⟶ F ⋙ ObjectProperty.ι _),
      (∀ X, IsUniversalMapTo IsDerivedStack (η.app X)) → ∀ c D Λ Λ₀,
      IsExtendedCrystal η (reductionPairs.family (smoothSeparatedFiniteType k)) Λ →
      IsExtendedInverseImage η c D Λ₀ →
        ∀ X q, IsToDeRham (Y := F.obj X) q → IsForgetfulSquare q (Λ X) (Λ₀ X)) :
    let P := smoothSeparatedFiniteType k
    (∃ (F : P.FullSubcategory ⥤ Prestack k)
      (η : P.ι ⋙ schemeAnimatedPoints k ⟶ F ⋙ ObjectProperty.ι _),
      ∀ X, IsUniversalMapTo IsDerivedStack (η.app X)) ∧
    ∀ (F : P.FullSubcategory ⥤ Prestack k)
      (η : P.ι ⋙ schemeAnimatedPoints k ⟶ F ⋙ ObjectProperty.ι _),
      (∀ X, IsUniversalMapTo IsDerivedStack (η.app X)) →
      HasInverseImagesAndTensors P ∧
      ∃ Φ Λ Φ₀ Λ₀, IsCrystalComparison F Φ Λ ∧ IsQCohComparison F Φ₀ Λ₀ ∧
        ∀ X : P.FullSubcategory,
          (∃ q, IsToDeRham (Y := F.obj X) q) ∧
          (∀ q, IsToDeRham (Y := F.obj X) q → IsForgetfulPullback q (Λ X) (Λ₀ X)) ∧
          ∃ L, IsDModuleLocalization (Λ X) L ∧
            ∃ h K, Nonempty (((isQuasicoherentDModule X.obj).ι.mapHomologicalComplex
                (ComplexShape.up ℤ)).obj K ≅
                  (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj
                    (DModule.structureSheaf X.obj).obj) ∧
              SymmetricMonoidalInfinityCategory.IsUnitObject
                ⟨_, qcohProj (deRham (F.obj X)), h⟩ (L.app _ (ComposableArrows.mk₀ K)) := by
  refine exists_crystals_equiv_dModules_of_comparisons k fun F η hη => ?_
  obtain ⟨c⟩ := nonempty_cocartesianLifts_qcsSchemes (k := k)
  obtain ⟨D⟩ := DiscreteHomotopy.nonempty (k := k)
  obtain ⟨Φ, Λ, hcomp, hext, hL⟩ := exists_isCrystalPointComparison_of_single η hη (hsingle F η hη)
  obtain ⟨Φ₀, Λ₀, hΦ₀, he₀⟩ := exists_isFamilyOver_qcoh_smooth η
    (fun R S φ hφ X hX hR =>
      (((modules_satisfy_flatDescent_proved k).2 R S φ hφ).2 X hX hR).2.2.2.1) c D hη
  exact ⟨Φ, Λ, Φ₀, Λ₀, hcomp,
    ⟨hΦ₀, fun X => isLocalization_of_extends_family hη hΦ₀ he₀ X⟩,
    fun X => ⟨hforget F η hη c D Λ Λ₀ hext ⟨Φ₀, hΦ₀, he₀⟩ X, hL X⟩⟩

end DerivedGeometry

end
