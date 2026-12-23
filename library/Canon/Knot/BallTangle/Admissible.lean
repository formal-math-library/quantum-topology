/-
Admissible local moves on framed oriented tangles in a ball, after Habiro, Bottom tangles and
universal invariants, section 5.
-/
import Canon.Knot.BallTangle.Framed
import Canon.Knot.BallTangle.Trivial

/-!
# Admissible local moves

A local move on framed oriented tangles replaces a copy of a tangle `t` in a ball by another
tangle `t'` in the same ball. It is determined by the pair `(t, t')`, which has to be compatible:
the two tangles have the same ends, and at every end the same orientation and the same framing.
The move is admissible when `t` and `t'` are admissible tangles: tangles without closed components
that a diffeomorphism of the ball moves into a disc.

## Main definitions

* `Knot.FramedBallTangle.IsAdmissiblePair t t'`: the pair `(t, t')` is compatible and consists of
  admissible tangles; the local move that it determines is then admissible.
-/

open Set Metric

namespace Knot.FramedBallTangle

variable {c : EuclideanSpace ℝ (Fin 3)} {r : ℝ} {PI PO : Set (EuclideanSpace ℝ (Fin 3))}

/-- The vectors that point from the arcs of a framed tangle `T` towards their parallels: the
pairs `(p, w)` of a point `p` of an arc of `T` and a vector `w` that is a positive multiple of the
vector of the framing at `p` plus any multiple of the velocity of the arc at `p`. -/
def arcFramings (T : FramedBallTangle c r PI PO) :
    Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
  {q | ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, ∃ a b : ℝ, 0 < a ∧
    q = (T.arc i t, a • T.arcFrame i t + b • deriv (T.arc i) t)}

/-- Two framed oriented tangles `t` and `t'` in the closed ball `B` with the same inputs and the
same outputs are compatible. Their ends are the same points of the sphere `∂B`, and each of them
is a starting point of an arc of both or an end point of an arc of both, so that the orientations
agree there; the condition is that the framings agree there as well: at every point `p` of the
sphere the parallels of `t` and of `t'` leave `p` in the same direction along the sphere, that is,
the vectors tangent to the sphere at `p` that point from `t` towards its parallel are those that
point from `t'` towards its parallel. -/
def IsCompatible (t t' : FramedBallTangle c r PI PO) : Prop :=
  ∀ p ∈ sphere c r, ∀ w : EuclideanSpace ℝ (Fin 3), inner ℝ w (p - c) = 0 →
    ((p, w) ∈ t.arcFramings ↔ (p, w) ∈ t'.arcFramings)

/-- The pair `(t, t')` of framed oriented tangles in the closed ball `B` is admissible, so that
the local move that it determines, the replacement of a copy of `t` in a tangle by the
corresponding copy of `t'`, is an admissible local move. The pair is compatible: `t` and `t'` have
the same ends, and at every end the same orientation and the same framing. And `t` and `t'` are
admissible tangles: each has no closed component and is moved into the equatorial disc of `B` by
some diffeomorphism of `B` onto itself, which need not keep the orientation of `B`.

See more: habiro-bottom-tangles p.28
See more: habiro-bottom-tangles p.28
Convention: an admissible tangle is a trivial tangle of a round ball, the name that the passage records for it: no closed component, and moved into the equatorial disc by a diffeomorphism of the ball (the form that entries p.6731 leaves free); equal ends and orientations are in the type; equal framing at an end: the parallels leave it in the same direction along `∂B`; both empty if `r ≤ 0`.
-/
def IsAdmissiblePair (t t' : FramedBallTangle c r PI PO) : Prop :=
  t.IsCompatible t' ∧ t.toBallTangle.IsTrivial ∧ t'.toBallTangle.IsTrivial

end Knot.FramedBallTangle
