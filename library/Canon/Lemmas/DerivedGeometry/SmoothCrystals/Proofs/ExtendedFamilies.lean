import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Points.ReductionPoints
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Proofs.AssemblyFamilies
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Resolution.KFlatLocalization

/-!
# Families of crystals and of inverse images at all points

The functors of crystals and of inverse images on smooth schemes that come from families extending
those at the points in reductions and at lifted points.

## Main results

* `DerivedGeometry.IsExtendedCrystal`
* `DerivedGeometry.IsExtendedInverseImage`
* `DerivedGeometry.isSeparated_hom_smoothSeparatedFiniteType`
* `DerivedGeometry.qcQuasiIso_inverseImage_fromKFlat`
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

/-- The functors `Λ` come from a family extending the crystals `Φ'` at classical points. -/
def IsExtendedCrystal
    (Φ' : (pairs (operatorToBase (DModuleTuple.proj (P := smoothSeparatedFiniteType k)))
      (ReductionPoint.diagram (smoothSeparatedFiniteType k).ι) : SSet.{u + 1}) ⟶ moduleFamily k)
    (Λ : ∀ X, (dModuleOver X).toSSet ⟶ DModTensor (F.obj X)) : Prop :=
  ∃ Φ : crystalPairs F ⟶ moduleFamily k,
    IsFamilyOver DModuleTuple.proj (F ⋙ deRhamFunctor k) Φ Λ ∧
      AreNaturallyEquivalentOver (moduleFamilyProj k)
        (pairsMap (ReductionPoint.toPointsFamily η) ≫ Φ) Φ'

/-- The functors `Λ₀` come from a family extending the inverse images at lifted points. -/
def IsExtendedInverseImage (c : CocartesianLifts (Scheme.KFlatTuple.proj.{u} (P := qcsSchemes k)))
    (D : DiscreteHomotopy k) (Λ₀ : ∀ X, kFlatFibre X ⟶ QCohTensor (F.obj X)) : Prop :=
  ∃ Φ₀ : qcohPairs F ⟶ moduleFamily k, IsFamilyOver Scheme.KFlatTuple.proj F Φ₀ Λ₀ ∧
    AreNaturallyEquivalentOver (moduleFamilyProj k) (liftedPairs.toQCohPairs D F η ≫ Φ₀)
      (liftedPairs.family smoothSeparatedFiniteType_le_qcsSchemes c D F η)

instance isSeparated_hom_smoothSeparatedFiniteType
    (X : (smoothSeparatedFiniteType k).FullSubcategory) : IsSeparated X.obj.hom :=
  X.property.2.1

omit [CharZero k] in
/-- The quasi-isomorphisms of complexes with K-flat underlying complexes are detected on the
underlying complexes. -/
theorem qcQuasiIso_inverseImage_fromKFlat (X : Over (Spec (CommRingCat.of k))) :
    (SmoothCrystals.qcQuasiIso X).inverseImage (SmoothCrystals.fromKFlat X) =
      (HomologicalComplex.quasiIso X.left.Modules (ComplexShape.up ℤ)).inverseImage
        ((isKFlatDModuleComplex X).ι ⋙ forgetActionComplex X) := by
  ext K L f
  refine ((MorphismProperty.arrow_mk_iso_iff (HomologicalComplex.quasiIso _ _)
    (Arrow.isoMk ((SmoothCrystals.fromKFlatIso X).app K) ((SmoothCrystals.fromKFlatIso X).app L)
      ((SmoothCrystals.fromKFlatIso X).hom.naturality f).symm)).trans
      (HomologicalComplex.mem_quasiIso_iff _)).trans ?_
  exact (HomologicalComplex.quasiIso_map_iff_of_preservesHomology f.hom (forgetAction X)).symm.trans
    (HomologicalComplex.mem_quasiIso_iff _).symm

end DerivedGeometry

end
