/-
The blackboard framing of a knot in Euclidean 3-space with respect to a plane of projection.
-/
import Canon.Knot.Framed

/-!
# The blackboard framing with respect to a plane

A knot in `ℝ³` whose orthogonal projection to a plane `P` is an immersed curve has a framing that
belongs to this projection: the field of vectors along the knot that are normal to the knot and
parallel to `P`.  The band that the field spans lies flat on the plane of the drawing.

## Main definitions

* `Knot.FramedLink.IsBlackboardIn K P`: the field of the framed knot `K` in `ℝ³` is normal to the
  knot and parallel to the plane `P`, and no tangent line of the knot is perpendicular to `P`.
-/

open scoped Manifold ContDiff

namespace Knot

namespace FramedLink

/-- The framed knot `K` in `ℝ³` carries the blackboard framing with respect to the plane `P`:
the affine subspace `P` of `ℝ³` is a plane, that is, its direction has dimension `2`, and at
every parameter `t` three things hold.  The velocity of the knot at `t` is not perpendicular to
`P`, so that the orthogonal projection of the knot to `P` has nowhere vanishing velocity; the
vector `K.framing 0 t` of the field is perpendicular to the velocity of the knot at `t`; and this
vector lies in the direction of `P`.  The field, which vanishes nowhere as for every framed knot,
is thus normal to the knot and parallel to `P` at every point.  Only the direction of `P` enters,
not its position in space.

See more: cdm-vassiliev-book p.32
See more: cdm-vassiliev-book p.32
Convention: the plane of projection is any affine plane of `ℝ³` and the projection to it is the orthogonal one; of a knot diagram in the plane only this is asked, that the projected curve has nowhere vanishing velocity, and its multiple points are not restricted. -/
def IsBlackboardIn (K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1)
    (P : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))) : Prop :=
  Module.finrank ℝ P.direction = 2 ∧
    ∀ t, deriv (K.toFun 0) t ∉ P.directionᗮ ∧
      inner ℝ (K.framing 0 t) (deriv (K.toFun 0) t) = 0 ∧ K.framing 0 t ∈ P.direction

end FramedLink

end Knot
