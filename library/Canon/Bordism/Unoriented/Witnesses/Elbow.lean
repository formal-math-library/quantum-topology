/-
The elbow: the interval as an unoriented bordism from two points to the empty manifold.
-/
import Canon.Bordism.Unoriented.Bend
import Canon.Bordism.Unoriented.Witnesses.Interval
import Canon.Bordism.Witnesses.Interval
import Canon.Lemmas.Bordism.Unoriented.Dual
import Canon.Lemmas.Bordism.Unoriented.Equiv
import Canon.Lemmas.Bordism.Unoriented.Forget
import Canon.Lemmas.Bordism.Unoriented.ForgetBend

/-!
# The elbow

The interval `[0, 1]`, with both end points read as incoming, is an unoriented bordism from two
points to the empty manifold, the elbow; with both read as outgoing it is a bordism from the
empty manifold to two points.  These are the evaluation and the coevaluation which make the
point its own dual in the unoriented bordism category.

This is where the unoriented bordism category parts from the oriented one.  The elbow is the
bordism under an oriented bordism exactly when the two points carry opposite signs: it is the
bordism under the bent oriented interval, from a negative and a positive point to the empty
manifold, and it is not equivalent to the bordism under any oriented bordism from two positive
points, or from two negative points, to the empty manifold.

## Main definitions

* `Unoriented.BordismB.elbow`: the interval as a bordism from two points to the empty manifold.
* `Unoriented.BordismB.coelbow`: the interval as a bordism from the empty manifold to two points.

## Main statements

* `Unoriented.BordismB.forget_bendOut_interval`, `Unoriented.BordismB.forget_bendOut_negInterval`:
  the elbow is the bordism under the bent oriented interval, for either orientation.
* `Unoriented.BordismB.not_elbow_equiv_forget_point_sum_point`,
  `Unoriented.BordismB.not_elbow_equiv_forget_negPoint_sum_negPoint`: the elbow is not
  equivalent to the bordism under an oriented bordism whose two incoming points have the same
  sign.
* `Unoriented.BordismB.forget_ne_mk_elbow`: its class is not in the image of the forgetful map on
  classes of oriented bordisms from two positive points to the empty manifold.
* `Unoriented.BordismB.interval_equiv_cylinder`: the interval is equivalent to the cylinder over
  the point.
* `Unoriented.BordismB.mk_elbow_eq_evaluation`, `Unoriented.BordismB.mk_coelbow_eq_coevaluation`:
  the classes of the elbow and of its mirror are the evaluation and the coevaluation of the
  duality of the point with itself.
* `Unoriented.BordismB.mk_coelbow_whiskerRight_comp_whiskerLeft_mk_elbow`: straightening a
  zigzag made of the two gives the identity of the point, up to the unit isomorphisms.
-/

namespace Unoriented

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory

noncomputable section

namespace BordismB

/-- The elbow: the interval `[0, 1]` as a bordism from two points to the empty manifold.  The
first point is the end point `1` and the second point is the end point `0`. -/
def elbow : BordismB (point.sum point) (ClosedManifold.empty 0) :=
  interval.bendOut

/-- The interval `[0, 1]` as a bordism from the empty manifold to two points.  The first point
is the end point `1` and the second point is the end point `0`. -/
def coelbow : BordismB (ClosedManifold.empty 0) (point.sum point) :=
  interval.bendIn

/-- The real coordinate of a point of the collar of the first incoming point of the elbow: the
point with half-line coordinate `t` goes to `1 - t / (1 + 2 t)`. -/
theorem coe_elbow_inCollar_inl (t : EuclideanHalfSpace 1) (x : point.carrier) :
    ((show Set.Icc (0 : ℝ) 1 from elbow.inCollar (t, Sum.inl x)) : ℝ) =
      1 - Manifold.halfLineCoord t / (1 + 2 * Manifold.halfLineCoord t) :=
  coe_interval_outCollar (t, x)

/-- The real coordinate of a point of the collar of the second incoming point of the elbow: the
point with half-line coordinate `t` goes to `t / (1 + 2 t)`. -/
theorem coe_elbow_inCollar_inr (t : EuclideanHalfSpace 1) (x : point.carrier) :
    ((show Set.Icc (0 : ℝ) 1 from elbow.inCollar (t, Sum.inr x)) : ℝ) =
      Manifold.halfLineCoord t / (1 + 2 * Manifold.halfLineCoord t) :=
  coe_interval_inCollar (t, x)

/-- Both oriented points have the point as underlying manifold. -/
theorem forget_point : _root_.BordismB.point.forget = point :=
  rfl

/-- Both oriented points have the point as underlying manifold. -/
theorem forget_negPoint : _root_.BordismB.negPoint.forget = point :=
  rfl

/-- The bordism under the oriented interval is the interval. -/
theorem forget_interval : _root_.BordismB.interval.forget = interval :=
  rfl

/-- The bordism under the interval with the opposite orientation is the interval. -/
theorem forget_negInterval : _root_.BordismB.negInterval.forget = interval :=
  rfl

/-- The elbow is the bordism under the bent oriented interval, an oriented bordism from a
negative and a positive point to the empty manifold. -/
theorem forget_bendOut_interval : _root_.BordismB.interval.bendOut.forget = elbow :=
  rfl

/-- The elbow is the bordism under the bent interval with the opposite orientation, an oriented
bordism from a positive and a negative point to the empty manifold. -/
theorem forget_bendOut_negInterval : _root_.BordismB.negInterval.bendOut.forget = elbow :=
  rfl

/-- The elbow is not equivalent to the bordism under any oriented bordism from two positive
points to the empty manifold: for an orientation of the segment, the collar of one end point
preserves orientation and the collar of the other reverses it. -/
theorem not_elbow_equiv_forget_point_sum_point
    (W : _root_.BordismB (_root_.BordismB.point.sum _root_.BordismB.point)
      (_root_.BordismB.ClosedOrientedManifold.empty 0)) : ¬ elbow.Equiv W.forget := by
  have : PreconnectedSpace elbow.carrier :=
    Subtype.preconnectedSpace (isPreconnected_Icc (a := (0 : ℝ)) (b := 1))
  exact _root_.BordismB.not_equiv_forget_of_preservesAt_of_preservesAt_neg
    (M := _root_.BordismB.point.sum _root_.BordismB.point)
    (N := _root_.BordismB.ClosedOrientedManifold.empty 0) elbow
    _root_.BordismB.interval.orientation
    (p := (Manifold.halfLineMk 0, Sum.inr (0 : EuclideanSpace ℝ (Fin 0))))
    (q := (Manifold.halfLineMk 0, Sum.inl (0 : EuclideanSpace ℝ (Fin 0))))
    (by simp [Manifold.halfLineMk]) (by simp [Manifold.halfLineMk])
    (Manifold.Orientation.preservesAt_elimCollar_inr
      (_root_.BordismB.interval.preserves_inCollar _))
    (Manifold.Orientation.preservesAt_elimCollar_inl
      (_root_.BordismB.interval.reverses_outCollar _)) W

/-- The elbow is not equivalent to the bordism under any oriented bordism from two negative
points to the empty manifold. -/
theorem not_elbow_equiv_forget_negPoint_sum_negPoint
    (W : _root_.BordismB (_root_.BordismB.negPoint.sum _root_.BordismB.negPoint)
      (_root_.BordismB.ClosedOrientedManifold.empty 0)) : ¬ elbow.Equiv W.forget := by
  have : PreconnectedSpace elbow.carrier :=
    Subtype.preconnectedSpace (isPreconnected_Icc (a := (0 : ℝ)) (b := 1))
  exact _root_.BordismB.not_equiv_forget_of_preservesAt_of_preservesAt_neg
    (M := _root_.BordismB.negPoint.sum _root_.BordismB.negPoint)
    (N := _root_.BordismB.ClosedOrientedManifold.empty 0) elbow
    _root_.BordismB.negInterval.orientation
    (p := (Manifold.halfLineMk 0, Sum.inr (0 : EuclideanSpace ℝ (Fin 0))))
    (q := (Manifold.halfLineMk 0, Sum.inl (0 : EuclideanSpace ℝ (Fin 0))))
    (by simp [Manifold.halfLineMk]) (by simp [Manifold.halfLineMk])
    (Manifold.Orientation.preservesAt_elimCollar_inr
      (_root_.BordismB.negInterval.preserves_inCollar _))
    (Manifold.Orientation.preservesAt_elimCollar_inl
      (_root_.BordismB.negInterval.reverses_outCollar _)) W

/-- The class of the elbow, a morphism from two points to the empty manifold in the unoriented
bordism category of dimension one, is not the image of a morphism of the oriented bordism
category from two positive points to the empty manifold. -/
theorem forget_ne_mk_elbow
    (f : _root_.BordismB.Hom (_root_.BordismB.point.sum _root_.BordismB.point)
      (_root_.BordismB.ClosedOrientedManifold.empty 0)) : f.forget ≠ Hom.mk elbow := by
  obtain ⟨W, rfl⟩ := _root_.BordismB.Hom.exists_rep f
  intro h
  exact not_elbow_equiv_forget_point_sum_point W ((equiv_equivalence _ _).symm (Quotient.exact h))

/-- The segment is diffeomorphic to its product with the one-point space `ℝ⁰`, by
`a ↦ (a, 0)`. -/
def intervalProdPoint :
    Set.Icc (0 : ℝ) 1 ≃ₘ^∞⟮𝓡∂ 1, (𝓡∂ 1).prod (𝓡 0)⟯
      (Set.Icc (0 : ℝ) 1 × EuclideanSpace ℝ (Fin 0)) where
  toFun := fun a => (a, 0)
  invFun := Prod.fst
  left_inv := fun _ => rfl
  right_inv := fun _ => Prod.ext rfl (Subsingleton.elim _ _)
  contMDiff_toFun := contMDiff_id.prodMk contMDiff_const
  contMDiff_invFun := contMDiff_fst

/-- The interval is equivalent to the cylinder over the point. -/
theorem interval_equiv_cylinder : interval.Equiv (cylinder point) :=
  equiv_cylinder_of_diffeomorph interval intervalProdPoint
    (fun _ => Prod.ext rfl (Subsingleton.elim _ _))
    (fun _ => Prod.ext rfl (Subsingleton.elim _ _))

/-- The class of the elbow is the evaluation of the duality of the point with itself in the
unoriented bordism category. -/
theorem mk_elbow_eq_evaluation : Hom.mk elbow = ε_ point point :=
  Quotient.sound interval_equiv_cylinder.bendOut

/-- The class of the interval read as a bordism from the empty manifold to two points is the
coevaluation of the duality of the point with itself in the unoriented bordism category. -/
theorem mk_coelbow_eq_coevaluation : Hom.mk coelbow = η_ point point :=
  Quotient.sound interval_equiv_cylinder.bendIn

/-- Straightening a zigzag: the interval bent to a bordism from the empty manifold to two
points, next to the point, followed by the point next to the elbow, is the identity of the point
up to the unit isomorphisms of the disjoint union. -/
theorem mk_coelbow_whiskerRight_comp_whiskerLeft_mk_elbow :
    ((Hom.mk coelbow : 𝟙_ (ClosedManifold 0) ⟶ point ⊗ point) ▷ point) ≫
        (α_ point point point).hom ≫
          (point ◁ (Hom.mk elbow : point ⊗ point ⟶ 𝟙_ (ClosedManifold 0))) =
      (λ_ point).hom ≫ (ρ_ point).inv := by
  rw [mk_coelbow_eq_coevaluation, mk_elbow_eq_evaluation]
  exact ExactPairing.evaluation_coevaluation point point

end BordismB

end

end Unoriented
