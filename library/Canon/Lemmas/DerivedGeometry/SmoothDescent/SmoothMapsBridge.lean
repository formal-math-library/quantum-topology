import Canon.DerivedGeometry.SmoothPoints
import Canon.Lemmas.DerivedGeometry.SmoothDescent.SmoothAffines.Restriction
import Canon.Lemmas.DerivedGeometry.SmoothDescent.SmoothMapsLift

/-!
# Restriction to the smooth maps between smooth affines, from descent to the smooth dg points

The smooth dg points are the preimage of the affines smooth over a prestack with the smooth maps
between them.  So sheaves restrict isomorphically to these affines as soon as sections over the
dg points descend to the smooth ones.

## Main results

* `DerivedGeometry.Prestack.preimage_smoothAffinesSmoothMaps`
* `DerivedGeometry.Prestack.isEquivalence_diagramRestriction_smoothAffinesSmoothMaps_of_descends`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open InfinityCat.MarkedPair (Descends baseAt)

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] (Y : Prestack k)

/-- The smooth dg points lie over the affines smooth over the prestack with smooth maps. -/
theorem preimage_smoothAffinesSmoothMaps :
    (smoothAffinesSmoothMaps Y).unop.preimage (dgPoints.point Y) = smoothPoints Y :=
  Subfunctor.ext (funext fun n => Set.ext fun z => forall_congr' fun w => by
    simp only [← NatTrans.naturality_apply, Set.mem_ofPred_eq]
    rw [← SSet.δ_naturality_apply, ← SSet.δ_naturality_apply]
    rfl)

variable [Algebra ℚ k]

/-- **Restriction to the smooth maps between smooth affines is an equivalence** if sections
descend to the smooth dg points. -/
theorem isEquivalence_diagramRestriction_smoothAffinesSmoothMaps_of_descends
    (h : Descends (moduleFamilyProj k)
      (baseAt (dgPoints.algebra Y ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1)) (smoothPoints Y).ι) :
    InfinityCat.IsEquivalence (diagramRestriction Y (smoothAffinesSmoothMaps Y).ι) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have := animatedAlgebras.quasicategory k
  have := (Y.2 : SSet.leftFibrations Y.proj).innerFibration
  have : Quasicategory Y.points := SSet.quasicategory_of_innerFibration Y.proj
  have hq := (isCoCartesianFamily_moduleFamilyProj k).1
  obtain ⟨G, hG₀, hG⟩ := exists_equivalentPoints_lift_smoothAffinesSmoothMaps Y
  refine (isEquivalence_diagramRestriction_iff_of_lift Y _ G hG₀ hG).2
    ((descends_diagramPointsMap_iff Y _ hq.1 _).2 ?_)
  refine (MarkedPair.descends_toBase_ι_iff hq.1 _ (smoothAffinesSmoothMaps Y).unop _).2 ?_
  rw [show (smoothAffinesSmoothMaps Y).unop.preimage ((dgPoints Y).ι ≫ fst _ _) = smoothPoints Y
    from preimage_smoothAffinesSmoothMaps Y]
  exact h

end DerivedGeometry.Prestack
