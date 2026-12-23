import Canon.DerivedGeometry.PointCohomology
import Canon.Lemmas.DerivedGeometry.PointCohomology.Modules
import Canon.Lemmas.DerivedGeometry.QCohInitialPoint
import Canon.Lemmas.DerivedGeometry.UnitSheaf
import Canon.Lemmas.InfinityCat.Segal.FamilySegal

/-!
# Evaluation of D-modules on the point at the ground ring is an equivalence

## Main results

* `DerivedGeometry.Prestack.isEquivalence_underlyingEvaluation_groundDeRhamPoint`: D-modules on
  the point are the modules over the ground ring, by evaluation at the dg point that defines their
  cohomology.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet

namespace DerivedGeometry.Prestack

/-- Evaluation at a strongly initial dg point is an equivalence of the underlying categories. -/
theorem isEquivalence_underlyingEvaluation_of_isStronglyInitial {k : Type u} [CommRing k]
    [Algebra ℚ k] (Y : Prestack k) {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    (hy : InfinityCat.IsStronglyInitial y) :
    InfinityCat.IsEquivalence (underlyingEvaluation Y y) := by
  have := quasicategory_dgAlgebra k
  have := InfinityCat.quasicategory_tensor_NFin (DGAlgebra k)
  have hq := isCoCartesianFibration_moduleFamilyProj k
  have := hq.1
  have : InnerFibration (modProj ((dgPoints.algebra Y).app _ y)) :=
    ⟨MorphismProperty.of_isPullback (P := innerFibrations) (isPullback_mod _)
      (mem_innerFibrations _)⟩
  have : Quasicategory (InfinityCat.underlying (modProj ((dgPoints.algebra Y).app _ y)) :
      SSet.{u + 1}) :=
    InfinityCat.quasicategory_fibre (modProj _) _
  obtain ⟨e, he, hei⟩ := exists_isEquivalence_of_isStronglyInitial hq Y hy
  convert he using 1
  exact (cancel_mono (InfinityCat.underlying (modProj _)).ι).1
    ((Subcomplex.lift_ι _ _).trans hei.symm)

/-- **D-modules on the point are the modules over the ground ring**, by evaluation at the dg point
that defines their cohomology. -/
theorem isEquivalence_underlyingEvaluation_groundDeRhamPoint (k : Type u) [CommRing k]
    [Algebra ℚ k] :
    InfinityCat.IsEquivalence (underlyingEvaluation (deRham (point k)) (groundDeRhamPoint k)) :=
  isEquivalence_underlyingEvaluation_of_isStronglyInitial _
    (isStronglyInitial_deRham_point _ rfl)

end DerivedGeometry.Prestack
