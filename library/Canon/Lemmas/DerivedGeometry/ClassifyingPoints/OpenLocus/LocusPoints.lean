import Canon.DerivedGeometry.ClassicalStack
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.OpenLocus.AwayHom
import Canon.Lemmas.DerivedGeometry.OpenSubfunctor.Pairs
import Mathlib.RingTheory.RingHom.Etale

/-!
# The points of a functor at which a function is invertible

A function on a functor `X` of algebras assigns to every point over `R` an element of `R`,
naturally.  The points at which it is invertible form a subfunctor, into which every point has a
universal map, to its localisation at the value of the function.

## Main definitions and results

* `DerivedGeometry.FunctionLocus.unitSubfunctor`, `FunctionLocus.locus`: the subfunctor.
* `DerivedGeometry.FunctionLocus.hasEtaleLocalisations`: the localisations.
-/

universe u

open CategoryTheory

noncomputable section

namespace DerivedGeometry.FunctionLocus

variable {k : Type u} [CommRing k] {X : CommAlgCat.{u} k ⥤ Type u} (a : ∀ R, X.obj R → R)
  (ha : ∀ {R S : CommAlgCat.{u} k} (f : R ⟶ S) (x : X.obj R), f.hom (a R x) = a S (X.map f x))

/-- The points at which the function is invertible. -/
def unitSubfunctor : Subfunctor X where
  obj R := {x | IsUnit (a R x)}
  map f x hx := by
    change IsUnit (a _ (X.map f x))
    rw [← ha f x]
    exact hx.map f.hom

/-- The subfunctor of points at which the function is invertible. -/
abbrev locus : CommAlgCat.{u} k ⥤ Type u := (unitSubfunctor a ha).toFunctor

/-- The points of the subfunctor, among the points. -/
abbrev locusPoints : (locus a ha).Elements ⥤ X.Elements :=
  OpenSubfunctor.points (unitSubfunctor a ha)

/-- Localising at the value of the function is the universal map into the subfunctor. -/
theorem hasEtaleLocalisations : OpenSubfunctor.HasEtaleLocalisations (unitSubfunctor a ha) :=
  fun t => by
    refine ⟨CommAlgCat.away (a t.1 t.2), CommAlgCat.awayMap (a t.1 t.2), ?_, ?_, fun B g hg => ?_⟩
    · change (algebraMap t.1 (Localization.Away (a t.1 t.2))).Etale
      rw [RingHom.Etale, toAlgebra_algebraMap]
      exact Algebra.Etale.of_isLocalizationAway (a t.1 t.2)
    · change IsUnit (a _ (X.map (CommAlgCat.awayMap (a t.1 t.2)) t.2))
      rw [← ha]
      exact CommAlgCat.isUnit_awayMap _
    · have h : IsUnit (g.hom (a t.1 t.2)) := by
        rw [ha g]
        exact hg
      exact ⟨CommAlgCat.awayDesc g h, CommAlgCat.awayMap_awayDesc g h, fun f hf =>
        CommAlgCat.awayHom_ext (hf.trans (CommAlgCat.awayMap_awayDesc g h).symm)⟩

end DerivedGeometry.FunctionLocus
