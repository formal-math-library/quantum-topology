import Canon.Lemmas.DerivedGeometry.FunctorPrestack
import Canon.Lemmas.DerivedGeometry.IndProper.AdjointableSquares
import Canon.Lemmas.DerivedGeometry.IndProper.ClosedImmersionLocus

/-!
# Closed immersions of schemes on de Rham prestacks of functors of points

A morphism of schemes is the one underlying the map of prestacks `A ↦ X(π₀ A)`, and the de Rham
prestacks of these are those of the functors of points.  So what holds for the de Rham map of a
map of prestacks with a closed immersion beneath holds for the functors of points.

## Main results

* `DerivedGeometry.ClosedSupport.isUniversallyLeftAdjointable_functorDeRham_of_sections`.
-/

universe u

open CategoryTheory Simplicial Opposite Limits SSet AlgebraicGeometry InfinityCat
  InfinityCat.MarkedPair

noncomputable section

namespace DerivedGeometry.ClosedSupport

open Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {X₀ Z₀ : Over (Spec (CommRingCat.of k))}
  (i₀ : Z₀ ⟶ X₀) [IsClosedImmersion i₀.left] [InnerFibration (moduleFamilyProj k)]
  [SSet.Quasicategory (moduleFamily k)]

/-- **A closed immersion of schemes is universally left adjointable on de Rham prestacks of
functors of points when restriction of sections to its loci has fully faithful left adjoints onto
the sections with zero values on the complements.** -/
theorem isUniversallyLeftAdjointable_functorDeRham_of_sections
    (hM : IsCoCartesianFibration (moduleFamilyProj k))
    (H : ∀ (A : (animatedAlgebras k) _⦋0⦌) (t : Prestack.Spec A ⟶
        deRham (functorPrestack ((Scheme.schemePoints (CommRingCat.of k)).obj X₀))),
      ∃ L : sectionsOver (moduleOneProj k) ((InfinityCat.fullSubcomplex _
            (dgPointsIn ((Hom.points t).app _ ⁻¹'
              deRhamLocusSet (classicalElements _) (Set.range i₀.left)))).ι ≫
            dgPoints.algebra (Prestack.Spec A)) ⟶
          sectionsOver (moduleOneProj k) (dgPoints.algebra (Prestack.Spec A)),
        IsLeftAdjoint L (restriction (moduleOneProj k) (InfinityCat.fullSubcomplex _
            (dgPointsIn ((Hom.points t).app _ ⁻¹'
              deRhamLocusSet (classicalElements _) (Set.range i₀.left)))).ι rfl) ∧
          InfinityCat.IsFullyFaithful L ∧ essentialImage L = InfinityCat.fullSubcomplex _
            (zeroSections ((Hom.points t).app _ ⁻¹'
              deRhamLocusSet (classicalElements _) (Set.range i₀.left)ᶜ))) :
    IsUniversallyLeftAdjointable
      ((functorDeRham k).map ((Scheme.schemePoints (CommRingCat.of k)).map i₀)) :=
  (isUniversallyLeftAdjointable_deRhamMap_of_sections (isUnderlyingMap_functorPrestackMap i₀)
      isUnderlyingScheme_functorPrestack isUnderlyingScheme_functorPrestack hM H).of_square
    (isPointwiseEquivalence_functorDeRhamToDeRham _)
    (isPointwiseEquivalence_functorDeRhamToDeRham _)
    (functorDeRhamToDeRham_naturality _).symm

end DerivedGeometry.ClosedSupport

end
