/-
Local moves of oriented knots in three-space, after Chmutov, Duzhin and Mostovoy, Introduction to
Vassiliev knot invariants, and Ohtsuki, Problems on invariants of knots and 3-manifolds.
-/
import Canon.Knot.BallTangle
import Canon.Knot.Basic

/-!
# Local moves of knots

A local move is given by two tangles `T` and `T'` in one closed ball `D` which coincide, with
their orientations, near the sphere `∂D`. It is applied to a knot `K` in an embedded copy `B` of
`D` in which `K` appears as the copy of `T`: this part of `K` is exchanged for the copy of `T'`,
and the knot is left as it is outside `B`.

## Main definitions

* `Knot.LocalMove`: the pairs of tangles that define the local moves.
* `Knot.LocalMove.IsObtainedFrom m K' K`: the knot `K'` is obtained from the knot `K` by the move
  `m`.
-/

open Set Metric
open scoped ContDiff Manifold

namespace Knot

/-- The vectors that point in the direction of the orientation of a link in `ℝ³`: the pairs
`(p, w)` of a point `p` of the link and a positive multiple `w` of the velocity of the component
through `p`. -/
def Link.tangents {n : ℕ} (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
  {q | ∃ i t, ∃ a : ℝ, 0 < a ∧ q = (L i t, a • deriv (L i) t)}

/-- A pair of tangles `source` and `target` in the closed ball of positive radius `radius` about
`center` that have the same oriented points in a neighbourhood of the boundary sphere. In
particular the two tangles have the same boundary points, each oriented in the same way, into
the ball or out of it. Such a pair is the data of a local move, the replacement of a copy of
`source` by the corresponding copy of `target`; the move itself is
`Knot.LocalMove.IsObtainedFrom`. The ball is a round one, and the neighbourhood of the sphere is
a collar `{p : radius - ε < dist p center}`, which every neighbourhood contains. -/
structure LocalMove where
  /-- The centre of the ball. -/
  center : EuclideanSpace ℝ (Fin 3)
  /-- The radius of the ball. -/
  radius : ℝ
  radius_pos : 0 < radius
  /-- The tangle that is taken out. -/
  source : BallTangle center radius
  /-- The tangle that is put in. -/
  target : BallTangle center radius
  coincide_near_sphere : ∃ ε > 0,
    {q ∈ source.tangents | radius - ε < dist q.1 center} =
      {q ∈ target.tangents | radius - ε < dist q.1 center}

namespace LocalMove

variable (m : LocalMove)

/-- The ball in which the two tangles of the move lie. -/
def ball : Set (EuclideanSpace ℝ (Fin 3)) := closedBall m.center m.radius

/-- The map `f` embeds the ball of the move in `ℝ³` and preserves the orientation: it is smooth
and injective on the ball, and its derivative has a positive determinant at every point of it. -/
def IsPlacement (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ContDiffOn ℝ ∞ f m.ball ∧ InjOn f m.ball ∧
    ∀ x ∈ m.ball, 0 < (fderivWithin ℝ f m.ball x).det

/-- The image of a set of oriented points of the ball of the move under a map `f`: the points are
moved by `f`, the vectors at them by the derivative of `f`. -/
def push (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (S : Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))) :
    Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
  (fun q => (f q.1, fderivWithin ℝ f m.ball q.1 q.2)) '' S

/-- The same move in the opposite direction: `target` is taken out and `source` is put in. -/
def symm : LocalMove where
  center := m.center
  radius := m.radius
  radius_pos := m.radius_pos
  source := m.target
  target := m.source
  coincide_near_sphere := m.coincide_near_sphere.imp fun _ h => ⟨h.1, h.2.symm⟩

/-- The knot `K'` is obtained from the knot `K` by the local move `m`: there is an embedded copy
`B` of the ball of the move, placed by an orientation-preserving diffeomorphism `f`, such that
the part of `K` in `B` is the copy of the source, the part of `K'` in `B` is the copy of the
target, and `K` and `K'` are the same outside `B`, the orientations included each time. Thus
`K'` is `K` with the copy of the source exchanged for the copy of the target, when that is a
knot, that is, connected.

See more: cdm-vassiliev-book p.423
See more: ohtsuki-problems-invariants p.40
See more: cdm-vassiliev-book p.423
Convention: a ball `B` in `ℝ³` with a diffeomorphism to the ball `D` of the move is given by the inverse `f`, a smooth orientation-preserving embedding of `D`; `D` is round, agreement near `∂D` is agreement on a collar; knots are one-component links, compared as oriented point sets. -/
def IsObtainedFrom (K' K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    Prop :=
  ∃ f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), m.IsPlacement f ∧
    {q ∈ K.tangents | q.1 ∈ f '' m.ball} = m.push f m.source.tangents ∧
    {q ∈ K'.tangents | q.1 ∈ f '' m.ball} = m.push f m.target.tangents ∧
    {q ∈ K.tangents | q.1 ∉ f '' m.ball} = {q ∈ K'.tangents | q.1 ∉ f '' m.ball}

end LocalMove

end Knot
