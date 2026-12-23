import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.ForgetSurface
import Canon.Lemmas.CobordismLow.FrameDet

/-!
# The signs of framed points

A framed point has the sign of the orientation of its basis of the plane of heights and times. The
orientation of the thickening is then the double cylinder on the signed points.

## Main definitions

* `CobordismLow.FramedPoints.frameDet`: the determinant of the basis at a point.
* `CobordismLow.FramedPoints.orientedPoints`: the signed points.
-/

open Set Topology Filter

noncomputable section

namespace CobordismLow

namespace FramedPoints

variable (X : FramedPoints)

/-- The matrix of the basis at a point in the standard basis of heights and times. -/
def frameMatrix (x : Ambient) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(X.frame x 0).1, (X.frame x 0).2; (X.frame x 1).1, (X.frame x 1).2]

/-- The determinant of the basis at a point. -/
def frameDet (x : Ambient) : ℝ := (X.frameMatrix x).det

/-- The determinant of the basis at a point is that of the pair of vectors. -/
theorem frameDet_eq (x : Ambient) : X.frameDet x = CobordismLow.frameDet (X.frame x) :=
  Matrix.det_fin_two_of _ _ _ _

/-- At a point of the set the frame has nonzero determinant. -/
theorem frameDet_ne_zero {x : Ambient} (hx : x ∈ X.carrier) : X.frameDet x ≠ 0 := by
  have he : (X.frameMatrix x).row =
      (LinearEquiv.finTwoArrow ℝ ℝ).symm.toLinearMap ∘ X.frame x := by
    funext i j
    fin_cases i <;> fin_cases j <;> simp [frameMatrix]
  refine IsUnit.ne_zero ((Matrix.isUnit_iff_isUnit_det _).1 ?_)
  rw [← Matrix.linearIndependent_rows_iff_isUnit, he]
  exact (X.linearIndependent x hx).map' _ (LinearEquiv.ker _)

/-- The signed points underlying framed points: each has the sign of the determinant of its
basis. -/
def orientedPoints : Canon.BordismPoints ℤˣ where
  toSubmanifold := .ofFinite X.carrier.finite_toSet fun x ↦ detSign (X.frameDet x)
  isCompact := X.carrier.finite_toSet.isCompact

/-- The oriented points have the same carrier. -/
theorem carrier_orientedPoints :
    X.orientedPoints.toSubmanifold.carrier = (X.carrier : Set Ambient) := rfl

/-- The sign of a framed point. -/
theorem hasSign_orientedPoints {x : Ambient} (hx : x ∈ X.carrier) (v : Fin 0 → Ambient) :
    X.orientedPoints.toSubmanifold.HasSign x v (detSign (X.frameDet x)) :=
  ⟨hx, rfl⟩

/-- The orientation of the thickening is the double cylinder on the signed points. -/
theorem orientation_sheet : X.sheet.orientation = X.orientedPoints.sheet := by
  have hset : X.sheet.carrier = X.orientedPoints.sheet.carrier := Set.ext fun q ↦
    ⟨fun h ↦ ⟨trivial, trivial, h⟩, fun h ↦ h.2.2⟩
  refine FramedSurface.orientation_eq hset fun q hq ↦ ?_
  have h0 := (X.orientedPoints.toSubmanifold.cylinder.hasSign_cylinderFrame
    (X.orientedPoints.toSubmanifold.hasSign_cylinderFrame (p := q.2.2) (v := Fin.elim0)
      (X.hasSign_orientedPoints hq _) q.2.1) q.1)
  have he : X.sheet.frame q = Canon.frameComb (X.frameMatrix q.2.2)
      (Canon.cylinderFrame (Canon.cylinderFrame (Fin.elim0 : Fin 0 → Ambient))) := by
    funext i
    fin_cases i <;>
      simp [sheet, frameMatrix, Canon.frameComb, Canon.cylinderFrame, Fin.sum_univ_two]
  rw [he]
  rcases (X.frameDet_ne_zero hq).lt_or_gt with h | h
  · have := Canon.SignedSubmanifold.hasSign_of_det_neg _ h0 (A := X.frameMatrix q.2.2) h
    rwa [detSign_of_neg h, neg_neg] at this
  · have := Canon.SignedSubmanifold.hasSign_of_det_pos _ h0 (A := X.frameMatrix q.2.2) h
    rwa [detSign_of_pos h] at this

end FramedPoints

end CobordismLow
