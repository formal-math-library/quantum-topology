import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilyLifts
import Canon.Lemmas.DerivedGeometry.DGModule.NonzeroModule
import Canon.Lemmas.DerivedGeometry.DeRhamPoint

/-!
# A D-module on the point that is not zero

D-modules on the point are modules over the ground ring, and over a nontrivial ring one of these
is not zero.

## Main results

* `DerivedGeometry.Prestack.exists_not_isZeroVertex_dmod_point`.
-/

universe u

open CategoryTheory Simplicial SSet

namespace DerivedGeometry.Prestack

/-- Over a nontrivial ring some D-module on the point is not zero. -/
theorem exists_not_isZeroVertex_dmod_point (k : Type u) [CommRing k] [Algebra ℚ k]
    [Nontrivial k] :
    ∃ M : (DMod (point k) : SSet.{u + 1}) _⦋0⦌,
      ¬ IsZeroVertex (DMod (point k) : SSet.{u + 1}) M := by
  obtain ⟨y, -, e, he, -⟩ := exists_isEquivalence_dmod_point (k := k)
    (isCoCartesianFibration_moduleFamilyProj k)
  exact exists_not_isZeroVertex_of_isEquivalence_moduleCategory k he

end DerivedGeometry.Prestack
