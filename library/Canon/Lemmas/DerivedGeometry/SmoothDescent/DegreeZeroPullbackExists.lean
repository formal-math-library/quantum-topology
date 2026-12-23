import Canon.Lemmas.DerivedGeometry.SmoothDescent.DegreeZeroPullbackOfHomology
import Canon.Lemmas.DerivedGeometry.SmoothDescent.ModuleFunctorDatum
import Canon.Lemmas.DerivedGeometry.SmoothDescent.SheafPointBaseChange
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.SpecSheaves

/-!
# Existence of the degree-zero pullback

A sheaf with connective pullback to a family of points has a degree-zero pullback to the family:
its homology in degree zero commutes with the maps out of the members.

## Main results

* `DerivedGeometry.Prestack.exists_isDegreeZeroPullback`
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k} {ι : Type (u + 1)}
  {v : ι → Y.points _⦋0⦌} {F : (QCoh Y : SSet.{u + 1}) _⦋0⦌}

/-- A sheaf with connective pullback to a family is connective at every dg point that is equivalent
to a member. -/
theorem connective_valueTuple_of_iso (hF : F ∈ atlasConnective Y v) {i : ι}
    {w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (m : hoObj w.1.1 ≅ hoObj (v i)) :
    ∀ a, ∀ n : ℤ, n < 0 → ((valueTuple Y F w).obj a).toDGModule.HomologyVanishes n := by
  have := pointSlice.quasicategory_base Y
  obtain ⟨w', ⟨m'⟩, hw'⟩ := hF i
  obtain ⟨a, -⟩ := exists_isInvertibleEdge_of_iso ⟨m' ≪≫ m.symm⟩
  obtain ⟨e, -⟩ := (SatakeTheory.AnimatedEquivalence.isEquivalence_dgPoints_fst Y).exists_edge_lift
    (x := w') (x' := w) a (SSet.Edge.id _)
  exact connective_valueTuple_of_edge F (isCoCartesianFibration_moduleFamilyProj k) e hw'

/-- **A sheaf with connective pullback to a family has a degree-zero pullback.** -/
theorem exists_isDegreeZeroPullback (hF : F ∈ atlasConnective Y v) :
    ∃ D : ModuleDescentDatum (animatedAlgebras.piZero k) Y.proj v,
      IsDegreeZeroPullback Y v F D := by
  have := pointSlice.quasicategory_base Y
  have := quasicategory_dgPoints Y
  have := isEquivalence_hoFunctor_map
    (SatakeTheory.AnimatedEquivalence.isEquivalence_dgPoints_fst Y)
  obtain ⟨D, φ, hφc, hφn⟩ := TuplePoints.exists_descentDatum (u := v) (dgPoints.point Y)
    (sheafPointHomology F) (sheafPointRingIso F) fun E ⟨m⟩ => by
      rw [sheafPointHomology_map_homMk]
      exact isSemilinearBaseChange_sheafEdge F E (connective_valueTuple_of_iso hF m)
  exact ⟨D, isDegreeZeroPullback_of_pointEquiv φ hφc hφn⟩

end DerivedGeometry.Prestack
