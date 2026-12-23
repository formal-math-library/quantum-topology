import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.DerivedGeometry.SmoothVarieties
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.ClassicalPointsEquivalence
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Points.CrystalExtension
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Points.LiftedPoints
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Points.Proofs.DeRhamUniversal

/-!
# D-modules on stacks of schemes at classical points

For the derived stack of a separated scheme locally of finite type over a field of characteristic
zero, D-modules are the coCartesian sections over the points of finite type; so on the stacks of
smooth separated schemes of finite type, families of modules at classical points extend to the
pairs of the crystal comparison.

## Main results

* `DerivedGeometry.ReductionPoint.isEquivalence_restrict_of_isUniversalMapTo`;
* `DerivedGeometry.SmoothCrystals.ClassicalPoint.isEquivalence_restrict_of_isUniversalMapTo`;
* `DerivedGeometry.exists_isFamilyOver_crystalPairs_of_isUniversalMapTo`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  InfinityCat.diagramMappingSimplex AlgebraicGeometry

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {Y : Prestack k}
  (η : (schemeOrdinaryPoints k).obj X ⟶ Y.obj)

/-- **D-modules on the stack of a scheme are the sections over its classical points.** -/
theorem ReductionPoint.isEquivalence_restrict_of_isUniversalMapTo [LocallyOfFiniteType X.hom]
    [IsSeparated X.hom] (hη : IsUniversalMapTo IsDerivedStack η) :
    InfinityCat.IsEquivalence (coCartesianSectionsRestrict (moduleFamilyProj k)
      (Prestack.dgPoints.algebra (Prestack.deRham Y) ▷ NFin.{u + 1}) (toDgPoints η)) :=
  have hT := isEquivalence_toAnimated k
  have he := isEquivalence_schemeOnClassicalPoints hT η hη
  isEquivalence_restrict η hT (isUniversalMapTo_restrictedPoints_deRham hT η he) he

open SmoothCrystals in
/-- **D-modules on the stack of a smooth affine scheme are the sections over the points of finite
type of its algebra.** -/
theorem SmoothCrystals.ClassicalPoint.isEquivalence_restrict_of_isUniversalMapTo {R : Type u}
    [CommRing R] [Algebra k R] [Algebra.Smooth k R]
    (p : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k R)) ⟶ X) [IsIso p]
    [LocallyOfFiniteType X.hom] [IsSeparated X.hom] (hη : IsUniversalMapTo IsDerivedStack η) :
    InfinityCat.IsEquivalence (coCartesianSectionsRestrict (moduleFamilyProj k)
      (Prestack.dgPoints.algebra (Prestack.deRham Y) ▷ NFin.{u + 1})
      (nerveMap (toReductionPoint p) ≫ ReductionPoint.toDgPoints η)) :=
  have hT := isEquivalence_toAnimated k
  have he := isEquivalence_schemeOnClassicalPoints hT η hη
  ClassicalPoint.isEquivalence_restrict p η hT
    (ReductionPoint.isUniversalMapTo_restrictedPoints_deRham hT η he) he

/-- **Families at classical points extend to the pairs of the crystal comparison**, on derived
stacks of smooth separated schemes of finite type. -/
theorem exists_isFamilyOver_crystalPairs_of_isUniversalMapTo
    {F : (smoothSeparatedFiniteType k).FullSubcategory ⥤ Prestack k}
    (η : (smoothSeparatedFiniteType k).ι ⋙ schemeOrdinaryPoints k ⟶ F ⋙ ObjectProperty.ι _)
    (hη : ∀ X, IsUniversalMapTo IsDerivedStack (η.app X))
    {Φ' : (pairs (operatorToBase (DModuleTuple.proj (P := smoothSeparatedFiniteType k)))
      (ReductionPoint.diagram (smoothSeparatedFiniteType k).ι) : SSet.{u + 1}) ⟶ moduleFamily k}
    (hΦ' : IsFamily (operatorToNFin (DModuleTuple.proj (P := smoothSeparatedFiniteType k)))
      (ReductionPoint.toPointsFamily η ≫ dgPointsAlgebras (F ⋙ Prestack.deRhamFunctor k)) (𝟙 _)
      (moduleFamilyProj k) (𝟙 _) Φ')
    (hcart : ∀ e : (pairs (operatorToBase (DModuleTuple.proj (P := smoothSeparatedFiniteType k)))
        (ReductionPoint.diagram (smoothSeparatedFiniteType k).ι) : SSet.{u + 1}) _⦋1⦌,
      (DModuleTuple.proj (P := smoothSeparatedFiniteType k)).IsStronglyCocartesian
          ((DModuleTuple.proj (P := smoothSeparatedFiniteType k)).map
            (show ComposableArrows (DModuleTuple (smoothSeparatedFiniteType k)) 1 from e.1.1).hom)
          (show ComposableArrows (DModuleTuple (smoothSeparatedFiniteType k)) 1 from e.1.1).hom →
        IsCoCartesianEdge (moduleFamilyProj k) (Φ'.app _ e)) :
    ∃ (Φ : crystalPairs F ⟶ moduleFamily k)
      (Λ : ∀ X, (dModuleOver X).toSSet ⟶ Prestack.DModTensor (F.obj X)),
      IsFamilyOver DModuleTuple.proj (F ⋙ Prestack.deRhamFunctor k) Φ Λ ∧
        AreNaturallyEquivalentOver (moduleFamilyProj k)
          (pairsMap (ReductionPoint.toPointsFamily η) ≫ Φ) Φ' := by
  have hT := isEquivalence_toAnimated k
  have he : ∀ X, InfinityCat.IsEquivalence (schemeOnClassicalPoints (η.app X)) := fun X =>
    isEquivalence_schemeOnClassicalPoints hT _ (hη X)
  refine exists_isFamilyOver_crystalPairs η hT (fun X => ?_) he hΦ' hcart
  have : Smooth ((smoothSeparatedFiniteType k).ι.obj X).hom := X.property.1
  have : IsSeparated ((smoothSeparatedFiniteType k).ι.obj X).hom := X.property.2.1
  exact ReductionPoint.isUniversalMapTo_restrictedPoints_deRham hT (η.app X) (he X)

end DerivedGeometry

end
