import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.ClassicalPointsEquivalence
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Forgetful.FamilySides
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Forgetful.Proofs.LiftedFiniteType
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Forgetful.Proofs.LiftedRestriction
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Proofs.ExtendedFamilies

/-!
# Pullback along the map to the de Rham prestack forgets the action

On the derived stack of a smooth separated scheme of finite type, the functors of an extended
family of crystals and of an extended family of inverse images are related by pullback along any
map to the de Rham prestack: it forgets the action.

## Main results

* `DerivedGeometry.isForgetfulSquare_of_isExtendedCrystal`.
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

/-- **Pullback along a map to the de Rham prestack forgets the action.** -/
theorem isForgetfulSquare_of_isExtendedCrystal
    (hη : ∀ X, IsUniversalMapTo IsDerivedStack (η.app X))
    {c : CocartesianLifts (Scheme.KFlatTuple.proj.{u} (P := qcsSchemes k))} {D : DiscreteHomotopy k}
    {Λ : ∀ X, (dModuleOver X).toSSet ⟶ DModTensor (F.obj X)}
    (hΛ : IsExtendedCrystal η (reductionPairs.family (smoothSeparatedFiniteType k)) Λ)
    {Λ₀ : ∀ X, kFlatFibre X ⟶ QCohTensor (F.obj X)}
    (hΛ₀ : IsExtendedInverseImage η c D Λ₀)
    (X : (smoothSeparatedFiniteType k).FullSubcategory) {q : F.obj X ⟶ deRham (F.obj X)}
    (hq : IsToDeRham q) : IsForgetfulSquare q (Λ X) (Λ₀ X) := by
  obtain ⟨Φ, hΦ, he⟩ := hΛ
  obtain ⟨Φ₀, hΦ₀, he₀⟩ := hΛ₀
  have : Smooth X.obj.hom := inferInstance
  have : LocallyOfFinitePresentation X.obj.hom := inferInstance
  have hcl : InfinityCat.IsEquivalence (schemeOnClassicalPoints (η.app X)) :=
    isEquivalence_schemeOnClassicalPoints (isEquivalence_toAnimated k) _ (hη X)
  obtain ⟨j, hjs, hj⟩ := liftedPoints.exists_finiteTypeLifts D F η X
    (isEquivalence_restrict_toDgPointsAt_smooth η D X (hη X))
  obtain ⟨W, hW₀, hW₁, hW⟩ := exists_homotopy_reductionPoints D F η hq hcl hjs
  have hM := isCoCartesianFibration_moduleFamilyProj (k := k)
  exact isForgetfulSquare_of_points (hΦ.proj X) (hΦ₀.proj X) hj W hW₀ hW₁ hW
    (CatTransfer.areNaturallyEquivalentOver_trans hM
      (areNaturallyEquivalentOver_crystal_side smoothSeparatedFiniteType_le_qcsSchemes c η X hΦ he)
      (CatTransfer.areNaturallyEquivalentOver_symm hM
        (areNaturallyEquivalentOver_inverseImage_side smoothSeparatedFiniteType_le_qcsSchemes c η X
          D hΦ₀ he₀ hjs)))

end DerivedGeometry

end
