import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Forgetful.Proofs.ForgetfulPullback
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Proofs.AssemblyComparisons

/-!
# Crystals on smooth schemes from the localisation of single complexes

Pullback along the maps to de Rham prestacks forgets the action, so the step on crystals follows
as soon as families extending the crystals at points in reductions localise complexes of
D-modules on each scheme.

## Main results

* `DerivedGeometry.exists_crystals_equiv_dModules_of_singles`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  AlgebraicGeometry

noncomputable section

namespace DerivedGeometry

open Prestack

/-- **The step on crystals from single complexes.** -/
theorem exists_crystals_equiv_dModules_of_singles (k : Type u) [Field k] [CharZero k]
    (hsingle : ∀ (F : (smoothSeparatedFiniteType k).FullSubcategory ⥤ Prestack k)
      (η : (smoothSeparatedFiniteType k).ι ⋙ schemeOrdinaryPoints k ⟶ F ⋙ ObjectProperty.ι _),
      (∀ X, IsUniversalMapTo IsDerivedStack (η.app X)) → ∀ Λ,
      IsExtendedCrystal η (reductionPairs.family (smoothSeparatedFiniteType k)) Λ → ∀ X,
      ∃ (s : nerve (isKFlatDModuleComplex X.obj).FullSubcategory ⟶ (dModuleOver X).toSSet)
        (l : nerve (isKFlatDModuleComplex X.obj).FullSubcategory ⟶ DMod (F.obj X)),
        s ≫ (operatorFibre DModuleTuple.proj X).ι = nerveMap (DModuleTuple.single X) ∧
        l ≫ (DMod (F.obj X)).ι = s ≫ Λ X ∧
        IsLocalizationAt (nerveEdges ((SmoothCrystals.qcQuasiIso X.obj).inverseImage
          (SmoothCrystals.fromKFlat X.obj))) l) :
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
                ⟨_, qcohProj (deRham (F.obj X)), h⟩ (L.app _ (ComposableArrows.mk₀ K)) :=
  exists_crystals_equiv_dModules_of_families k hsingle
    fun _ η hη _ _ _ _ hΛ hΛ₀ X _ hq =>
      isForgetfulSquare_of_isExtendedCrystal η hη hΛ hΛ₀ X hq

end DerivedGeometry

end
