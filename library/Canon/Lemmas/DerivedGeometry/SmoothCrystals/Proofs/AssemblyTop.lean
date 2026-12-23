import Canon.DerivedGeometry.DerivedStack
import Canon.DerivedGeometry.SmoothVarieties
import Canon.InfinityCat.EquivalentOver
import Canon.Lemmas.DerivedGeometry.SchemeStacks.Unit
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Forgetful.Unit
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.InverseImageTensor.Lifts
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Proofs.TotalComparisons
import Canon.Lemmas.DerivedGeometry.ToDeRham

/-!
# Crystals on smooth varieties from the two comparisons

The existence of the derived stacks, inverse images and tensor products, the maps to de Rham
prestacks and the unit are unconditional; the rest of the step follows from a crystal and a
quasi-coherent comparison for which pullback forgets the action and which localise all complexes.

## Main results

* `DerivedGeometry.exists_crystals_equiv_dModules_of_comparisons`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  AlgebraicGeometry

noncomputable section

namespace DerivedGeometry

open Prestack

/-- The step on crystals from comparisons with their compatibilities. -/
theorem exists_crystals_equiv_dModules_of_comparisons (k : Type u) [Field k] [CharZero k]
    (h : ∀ (F : (smoothSeparatedFiniteType k).FullSubcategory ⥤ Prestack k)
      (η : (smoothSeparatedFiniteType k).ι ⋙ schemeOrdinaryPoints k ⟶
        F ⋙ ObjectProperty.ι _),
      (∀ X, IsUniversalMapTo IsDerivedStack (η.app X)) →
      ∃ Φ Λ Φ₀ Λ₀, IsCrystalPointComparison F Φ Λ ∧ IsQCohPointComparison F Φ₀ Λ₀ ∧
        ∀ X, (∀ q, IsToDeRham (Y := F.obj X) q → IsForgetfulSquare q (Λ X) (Λ₀ X)) ∧
          ∃ L, IsCompatibleLocalization (Λ X) L) :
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
  intro P
  refine ⟨exists_isUniversalMapTo_schemeAnimatedPoints k P.ι,
    fun F η hη => ⟨hasInverseImagesAndTensors, ?_⟩⟩
  obtain ⟨η', hη'⟩ := exists_isUniversalMapTo_schemeOrdinaryPoints η hη
  obtain ⟨Φ, Λ, Φ₀, Λ₀, hΛ, hΛ₀, hX⟩ := h F η' hη'
  have hP : ∀ X, P X → Smooth X.hom := fun _ h => h.1
  obtain ⟨Ψ₀, hΨ₀⟩ := exists_isQCohComparison hΛ₀
  obtain ⟨Ψ, hΨ⟩ := exists_isCrystalComparison η hη hΛ
  refine ⟨Ψ, Λ, Ψ₀, Λ₀, hΨ, hΨ₀, fun X => ⟨exists_isToDeRham _,
    fun q hq => ((hX X).1 q hq).isForgetfulPullback, ?_⟩⟩
  obtain ⟨L, hL⟩ := (hX X).2
  exact ⟨L, hL.isDModuleLocalization η hη hΛ,
    exists_isUnitObject_of_isCompatibleLocalization hP hΛ X hL⟩

end DerivedGeometry

end
