import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.DerivedGeometry.SmoothVarieties
import Canon.Lemmas.ClassicalLanglands.KFlatFamily.Family
import Canon.Lemmas.DerivedGeometry.FlatDescent.DescentCones
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.QCohComparison.EdgeClause
import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement

/-!
# Inverse images for smooth separated schemes of finite type

Over a field of characteristic zero, given flat descent of modules, the family of inverse images
at lifted points extends to the pairs with dg points of the stacks.

## Main results

* `DerivedGeometry.exists_isFamilyOver_qcoh_smooth`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  InfinityCat.diagramMappingSimplex InfinityCat.RelativeLocalization AlgebraicGeometry

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k]

omit [CharZero k] in
/-- Smooth separated schemes of finite type are quasi-compact and separated. -/
theorem smoothSeparatedFiniteType_le_qcsSchemes :
    smoothSeparatedFiniteType k ≤ qcsSchemes k :=
  fun _ h => ⟨h.2.2, h.2.1⟩

omit [CharZero k] in
/-- Chosen coCartesian lifts of tuples of K-flat complexes exist. -/
theorem nonempty_cocartesianLifts_qcsSchemes :
    Nonempty (CocartesianLifts (Scheme.KFlatTuple.proj.{u} (P := qcsSchemes k))) :=
  CocartesianLifts.nonempty _ fun A {_} f => Scheme.KFlatTuple.exists_isStronglyCocartesian A f

variable {F : (smoothSeparatedFiniteType k).FullSubcategory ⥤ Prestack k}
  (η : (smoothSeparatedFiniteType k).ι ⋙ schemeOrdinaryPoints k ⟶ F ⋙ ObjectProperty.ι _)

/-- **The family of inverse images of K-flat complexes extends**, given flat descent. -/
theorem exists_isFamilyOver_qcoh_smooth
    (hflat : ∀ (R S : {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : R.1 ⟶ S.1),
      CommDGAlgCat.IsFaithfullyFlatMap φ →
      ∀ X : nerve (AsSmall.{u + 1} AugmentedSimplexCategory) ⟶ DGAlgebra k,
        IsAugmentedCechConerve (algebraEdge φ) X →
        X.app (op ⦋0⦌) augmentationIndex = algebraVertex R →
          InfinityCat.IsEquivalence (coCartesianSectionsRestrict (moduleFamilyProj k)
            (X ▷ NFin.{u + 1}) cosimplicialInclusion))
    (c : CocartesianLifts (Scheme.KFlatTuple.proj.{u} (P := qcsSchemes k)))
    (D : DiscreteHomotopy k) (hη : ∀ X, IsUniversalMapTo IsDerivedStack (η.app X)) :
    ∃ (Φ : qcohPairs F ⟶ moduleFamily k)
      (Λ : ∀ X, kFlatFibre X ⟶ Prestack.QCohTensor (F.obj X)),
      IsFamilyOver Scheme.KFlatTuple.proj F Φ Λ ∧
      AreNaturallyEquivalentOver (moduleFamilyProj k) (liftedPairs.toQCohPairs D F η ≫ Φ)
        (liftedPairs.family smoothSeparatedFiniteType_le_qcsSchemes c D F η) := by
  have hT := isEquivalence_toAnimated k
  obtain ⟨XM, qM, j, hqM, hj, hw⟩ :=
    IsCoCartesianFamily.exists_replacement (isCoCartesianFamily_moduleFamilyProj k) hT
  exact exists_isFamilyOver_qcoh smoothSeparatedFiniteType_le_qcsSchemes c D F η hT
    (isCoCartesianFibration_moduleFamilyProj k) hqM.1 hj hw
    (isEquivalence_restrict_descentCone hT hflat hqM.1 hj hw) hη

end DerivedGeometry

end
