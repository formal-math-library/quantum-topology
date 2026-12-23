import Canon.Bridge.Proofs.DerivedGeometry.PointsColimit.Comparison

/-!
# Algebras that corepresent families of points are colimits of polynomial algebras

If a family of points of a diagram of polynomial algebras in a semifree algebra `R` makes the
simplices of maps out of `R` into the strict families of points, up to weak equivalence, then the
cocone of the family is a colimit in the infinity-category of dg algebras.

## Main results

* `DerivedGeometry.isColimitCocone_pointsCocone`
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory SSet InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k] {K : SSet.{u}}
  {p : K ⟶ nerve (PolynomialAlgebraCat k)} {R : SemifreeObj k}

/-- A family of points that corepresents the strict families gives a colimit cocone. -/
theorem isColimitCocone_pointsCocone (c : PointsFamily p (cycleAlgebra R.1))
    (hc : ∀ S : SemifreeObj k, HigherCat.IsWeakEquivalence (mapsToPoints c S.1)) :
    IsColimitCocone (pointsCocone c) (CoherentNerve.vertexOf R) := by
  refine CoherentNerve.StrictCocone.isColimitCocone_cylinder (pointsStrictCocone c) fun S => ?_
  have h := mapsToPoints_pointsToCocones p S (C := Over.mk (𝟙 K)) (R := R) c
  have e : HigherCat.IsWeakEquivalence (SSet.uliftFunctor.{u + 1, u}.map (mapsToPoints c S.1)) :=
    (SSet.Ulift.isWeakEquivalence_iff_higherCat _).1 ((SSet.Ulift.isWeakEquivalence_map_iff _).2
      ((SSet.Ulift.isWeakEquivalence_iff_higherCat _).2 (hc S)))
  exact h ▸ e.comp (isWeakEquivalence_pointsToCocones p S (Over.mk (𝟙 K)))

end DerivedGeometry
