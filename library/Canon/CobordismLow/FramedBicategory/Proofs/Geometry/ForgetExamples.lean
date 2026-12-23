import Canon.CobordismLow.Framed.Examples
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.ForgetPoints
import Canon.Other.Proofs.TQFT.Extended.DisjointUnion
import Canon.Other.Proofs.TQFT.Extended.Point

/-!
# The signs of the standard framed points

The standard positive and negative points have the signs `1` and `-1`, and the empty framed
0-manifold underlies the empty signed one.

## Main results

* `CobordismLow.FramedPoints.orientedPoints_positive`: the positive point has sign `1`.
* `CobordismLow.FramedPoints.orientedPoints_negative`: the negative point has sign `-1`.
-/

open Set

noncomputable section

namespace CobordismLow

namespace FramedPoints

/-- The signed points of one framed point. -/
theorem orientedPoints_singleton (v : Fin 2 → ℝ × ℝ) (hv : LinearIndependent ℝ v) :
    (singleton 0 v hv).orientedPoints = Canon.BordismPoints.point
      (detSign (!![(v 0).1, (v 0).2; (v 1).1, (v 1).2]).det) := by
  refine Canon.BordismPoints.ext (Canon.SignedSubmanifold.eq_of_agreeOn_univ fun x _ ↦ ?_)
  have hmem : x ∈ (singleton 0 v hv).carrier ↔ x ∈ ({0} : Set Ambient) := by simp [singleton]
  refine ⟨hmem, fun w a ↦ ?_⟩
  change (x ∈ (singleton 0 v hv).carrier ∧ _) ↔ (x ∈ ({0} : Set Ambient) ∧ _)
  rw [hmem]
  refine and_congr_right fun hx ↦ ?_
  rw [mem_singleton_iff.1 hx]
  simp [frameDet, frameMatrix, singleton]

/-- The standard positive point has sign `1`. -/
theorem orientedPoints_positive : positive.orientedPoints = Canon.BordismPoints.point 1 := by
  rw [positive, orientedPoints_singleton]
  simp [Matrix.det_fin_two, detSign_of_pos]

/-- The standard negative point has sign `-1`. -/
theorem orientedPoints_negative : negative.orientedPoints = Canon.BordismPoints.point (-1) := by
  rw [negative, orientedPoints_singleton]
  simp [Matrix.det_fin_two, detSign_of_neg]

/-- No framed points underlie no signed points. -/
theorem orientedPoints_empty : empty.orientedPoints = Canon.BordismPoints.empty := by
  refine Canon.BordismPoints.ext (Canon.SignedSubmanifold.eq_of_agreeOn_univ fun x _ ↦
    ⟨iff_of_false (Finset.notMem_empty x) id, fun w a ↦
      iff_of_false (fun h ↦ Finset.notMem_empty x h.1) id⟩)

end FramedPoints

end CobordismLow
