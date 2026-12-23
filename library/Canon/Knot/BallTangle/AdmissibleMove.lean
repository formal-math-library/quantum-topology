/-
The relation between framed oriented tangles given by an admissible local move, after Habiro,
Bottom tangles and universal invariants, section 5.
-/
import Canon.Knot.BallTangle.Admissible

/-!
# Tangles related by an admissible local move

A compatible pair `(t, t')` of framed oriented tangles in a ball `B` determines a local move: a
tangle `u'` in a ball `D` comes from a tangle `u` by a `(t, t')`-move when `u` contains a copy of
`t` in an embedded copy of `B` and `u'` is isotopic to the tangle obtained from `u` by replacing
this copy of `t` by the corresponding copy of `t'`, which is bent near its ends where it would
otherwise meet the rest of `u` in a corner. The move is admissible when the pair is.

## Main definitions

* `Knot.FramedBallTangle.IsAdmissibleMove u u'`: the tangle `u'` comes from `u` by an admissible
  local move.
* `Knot.FramedBallTangle.IsMove t t' u u'`: the tangle `u'` comes from `u` by a `(t, t')`-move.
* `Knot.FramedBallTangle.Isotopic T T'`: isotopy of framed oriented tangles in a ball relative
  to the boundary.
-/

open Set Metric
open scoped ContDiff

namespace Knot.FramedBallTangle

variable {c d : EuclideanSpace ℝ (Fin 3)} {r s : ℝ}
  {PI PO QI QO : Set (EuclideanSpace ℝ (Fin 3))}

/-- The marked points of a framed oriented tangle `T`: the triples `(p, v, w)` of a point `p` of
a component of `T`, a positive multiple `v` of the velocity of the component at `p`, and a vector
`w` that is a positive multiple of the vector of the framing at `p` plus any multiple of the
velocity. The set of these triples records the points of `T`, its orientation and the side of
each component on which its parallel lies. -/
def figure (T : FramedBallTangle c r PI PO) :
    Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
  {q | (∃ i, ∃ t ∈ Icc (0 : ℝ) 1, ∃ e a b : ℝ, 0 < e ∧ 0 < a ∧
      q = (T.arc i t, e • deriv (T.arc i) t, a • T.arcFrame i t + b • deriv (T.arc i) t)) ∨
    ∃ j t, ∃ e a b : ℝ, 0 < e ∧ 0 < a ∧
      q = (T.circle j t, e • deriv (T.circle j) t,
        a • T.circleFrame j t + b • deriv (T.circle j) t)}

/-- The image of a set `S` of marked points under a map `f` defined on the set `A`: a point is
moved by `f`, and the two vectors at it by the derivative of `f` within `A` at the point. -/
def pushWithin (A : Set (EuclideanSpace ℝ (Fin 3)))
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (S : Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))) :
    Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
  (fun q => (f q.1, fderivWithin ℝ f A q.1 q.2.1, fderivWithin ℝ f A q.1 q.2.2)) '' S

/-- Two framed oriented tangles `T` and `T'` in the same closed ball `B` are isotopic relative to
the boundary: some smooth family `h_u`, `0 ≤ u ≤ 1`, of diffeomorphisms of `B` onto itself, the
slices `h_u = H(·, u)` of one smooth map `H` on `B × [0, 1]`, starts with the identity map `h_0`,
keeps each point of the sphere `∂B` in its place at all times `u`, and ends with a map `h_1` that
takes `T` onto `T'` together with its orientation and its framing: the marked points of `T'` are
the images of the marked points of `T`. -/
def Isotopic (T T' : FramedBallTangle c r PI PO) : Prop :=
  ∃ H : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3),
    ContDiffOn ℝ ∞ H (closedBall c r ×ˢ Icc (0 : ℝ) 1) ∧
    (∀ u ∈ Icc (0 : ℝ) 1, IsBallDiffeomorphism c r fun x => H (x, u)) ∧
    (∀ x ∈ closedBall c r, H (x, 0) = x) ∧
    (∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ sphere c r, H (x, u) = x) ∧
    pushWithin (closedBall c r) (fun x => H (x, 1)) T.figure = T'.figure

/-- The framed oriented tangle `u'` in the closed ball `D` comes from the tangle `u` in `D` by a
`(t, t')`-move, for framed oriented tangles `t` and `t'` in the closed ball `B`; both balls have
positive radius. There are a map `f` that embeds `B` in the interior of `D` and preserves the
orientation (it is smooth and injective on `B`, and its derivative has positive determinant at
every point of `B`), a tangle `t''` in `B` to which `t'` is isotopic relative to the boundary, and
a tangle `u''` in `D` isotopic to `u'` relative to the boundary, such that the image of `t` is the
part of `u` in `f(B)`, the image of `t''` is the part of `u''` in `f(B)`, and `u` and `u''` have
the same part outside the interior of `f(B)`, the image of the open ball; each time the two sides
agree as sets of marked points, that is, with the orientations and the framings.

The tangle `t''` serves the smoothness of `u''` at the sphere that bounds `f(B)`. Compatible
tangles `t` and `t'` have the same ends, but they may leave the sphere in different directions
there. The copy of `t'` then continues the rest of `u` with a corner, and `t'` has to be bent near
its ends, by an isotopy that fixes the sphere, before it takes the place of `t`. -/
def IsMove (t t' : FramedBallTangle c r PI PO) (u u' : FramedBallTangle d s QI QO) : Prop :=
  0 < r ∧ 0 < s ∧ ∃ f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
    ContDiffOn ℝ ∞ f (closedBall c r) ∧ InjOn f (closedBall c r) ∧
    (∀ x ∈ closedBall c r, 0 < (fderivWithin ℝ f (closedBall c r) x).det) ∧
    MapsTo f (closedBall c r) (ball d s) ∧
    ∃ t'' : FramedBallTangle c r PI PO, t'.Isotopic t'' ∧
      ∃ u'' : FramedBallTangle d s QI QO, u''.Isotopic u' ∧
        pushWithin (closedBall c r) f t.figure = {q ∈ u.figure | q.1 ∈ f '' closedBall c r} ∧
        pushWithin (closedBall c r) f t''.figure = {q ∈ u''.figure | q.1 ∈ f '' closedBall c r} ∧
        {q ∈ u.figure | q.1 ∉ f '' ball c r} = {q ∈ u''.figure | q.1 ∉ f '' ball c r}

/-- The framed oriented tangle `u'` in the closed ball `D` comes from the tangle `u` in `D` by an
admissible local move. The tangles `u` and `u'` are compatible: they have the same ends, with
the same orientation and the same framing at each of them. And `u'` comes from `u` by a
`(t, t')`-move for some admissible pair `(t, t')` of tangles in some ball `B`: a copy of `t` in
`u`, the part of `u` in an embedded copy of `B` in the interior of `D`, is replaced by the
corresponding copy of `t'`, and the result is isotopic to `u'` relative to the boundary. The pair
is admissible when it is compatible and `t` and `t'` are admissible tangles.

See more: habiro-bottom-tangles p.28
See more: habiro-bottom-tangles p.28
Convention: a 3-ball is a round ball of `ℝ³`; tangles are smooth, `f` is a smooth embedding and isotopy is smooth and fixes the boundary; agreement in orientation and framing is equality of the sets of triples (point, positive multiples of the velocity, vectors towards the parallel), pushed forward by derivatives; the interior of `f(B)` is the image of the open ball; an admissible pair is `IsAdmissiblePair`; no move if the radius of `B` or of `D` is not positive.
-/
def IsAdmissibleMove (u u' : FramedBallTangle d s QI QO) : Prop :=
  u.IsCompatible u' ∧ ∃ (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ)
    (PI PO : Set (EuclideanSpace ℝ (Fin 3))) (t t' : FramedBallTangle c r PI PO),
    t.IsAdmissiblePair t' ∧ IsMove t t' u u'

end Knot.FramedBallTangle
