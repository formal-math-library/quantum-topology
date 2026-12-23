/-
Data for the holomorphic triangles of the triple of the zero-framed unknot.
-/
import Canon.Lemmas.FloerTheory.TriangleStepTests.FingerTriples
import Canon.FloerAnalysis.TurnedUnknot.Triple

/-!
# Triangle data for the zero-framed unknot

The marked points, the open set and the metric are those of the finger move of the meridian, whose
triple has the same circles in another order.

## Main definitions

* `FloerAnalysis.TurnedUnknot.triangleData`
-/

open scoped Manifold ContDiff Real
open Set
open HeegaardFloer FloerAnalysis.CliffordFinger TorusSphereMaps FloerTheory.CliffordMoves
open FloerAnalysis.UnknotTrace FloerAnalysis.FingerSteps

noncomputable section

namespace FloerAnalysis.TurnedUnknot

/-- The outgoing end with the opposite orientation. -/
abbrev reversedSide : BasedThreeManifold :=
  ⟨sideBased.carrier, -sideBased.orientation, sideBased.basepoint⟩

/-- The finger and the longitude cross transversally. -/
theorem transverse_finger'_upper (i j : Fin (1 + 1 - 1)) (s t : Circle) :
    ((starRingEnd ℂ) (velocity (finger' i) s) * velocity (upperCircle j) t).im ≠ 0 := by
  rw [velocity_finger', show velocity (upperCircle j) t = Complex.I from
    AngleTorus.deriv_chartAt_snd _ t]
  simp

/-- The third circle, with data for triangles. -/
def triangleData : TripleData (X := reversedSide) sideDiagram where
  third := upperCircle
  isTripleDiagram := isTripleDiagram_of_third (X := reversedSide) (D := sideDiagram)
    (TorusCircles.isSmoothEmbedding_longitudeCurve _)
    (fun i j h => absurd (Subsingleton.elim (α := Fin 1) i j) h) fun p hp =>
      TorusCircles.mem_compl_longitude swap_point_fst_ne fun h => hp (TorusCircles.mem_longitude.2 h)
  transverse_lower i j s t _ := transverse_finger'_upper i j s t
  transverse_upper i j s t _ := TorusCircles.velocity_cross _ _ i j s t
  no_triple_point i j l := by
    have h := no_triple_point' j l i
    rw [inter_right_comm, inter_comm (range (lowerCircle j))] at h
    exact h
  marked := lowerData.marked
  basepoint_mem := lowerData.basepoint_mem
  nearDiagonal := lowerData.nearDiagonal
  metric := lowerData.metric
  exists_isNearlySymmetric := lowerData.exists_isNearlySymmetric.imp fun _ h => ⟨h.2.2, h.1, h.2.1⟩
  meetsEveryRegion := by
    have h := lowerData.meetsEveryRegion
    have e : (⋃ k, range (lowerCircle k) ∪ range (upperCircle k) ∪ range (finger' k)) =
        ⋃ k, range (finger' k) ∪ range (lowerCircle k) ∪ range (upperCircle k) :=
      iUnion_congr fun k => by rw [union_comm, union_assoc]
    exact e ▸ h
  disjoint_closure := by
    have h := lowerData.disjoint_closure
    rw [union_comm, ← union_assoc] at h
    exact h

end FloerAnalysis.TurnedUnknot

end
