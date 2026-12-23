/-
The dg points of a prestack are its points.
-/
import Canon.Lemmas.DerivedGeometry.QCohInitialPoint
import Canon.Lemmas.InfinityCat.FamilyTensor.Pairs
import Canon.Lemmas.InfinityCat.LeftFibrationLocality
import Canon.Lemmas.LanglandsTheory.Tori.IsofibrationBaseChange
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence

/-!
# The dg points of a prestack are its points

A dg point of a prestack is a point together with a semifree dg algebra that presents its algebra.
Over a `ℚ`-algebra every animated algebra has such a presentation, in an essentially unique way, so
the dg points and the points form equivalent infinity-categories.

## Main results

* `DerivedGeometry.Prestack.isEquivalence_dgPoints_points`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Limits SSet InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- **The dg points of a prestack are its points**, the pairs of an affine scheme and a map from it:
over a `ℚ`-algebra the map that forgets the dg algebra is an equivalence of infinity-categories. -/
theorem isEquivalence_dgPoints_points [Algebra ℚ k] (Y : Prestack k) :
    IsEquivalence ((dgPoints Y).ι ≫ fst Y.points (DGAlgebra k)) := by
  have := animatedAlgebras.quasicategory k
  exact LanglandsTheory.isEquivalence_of_isPullback_precomp
    (LanglandsTheory.isEquivalence_pullbackPrecomp (isIsofibration_of_isCoCartesianFibration
      (leftFibrations.isCoCartesianFibration Y.2))
      (SatakeTheory.RankOne.DerivedGeometry.isEquivalence_toAnimated k) (𝟙 _))
    (isPullback_dgPoints Y) (IsPullback.id_horiz Y.proj) (Category.comp_id _).symm _
    (Category.comp_id _) (isPullback_dgPoints Y).w

end DerivedGeometry.Prestack
