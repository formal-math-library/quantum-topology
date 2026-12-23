/-
Tangles in a closed ball of three-space and their isotopy relative to the boundary sphere, after
Chmutov, Duzhin and Mostovoy, Introduction to Vassiliev knot invariants, appendix A.1.
-/
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Tangles in a ball, up to isotopy fixing the boundary

A tangle in a closed ball `B` of `ℝ³` is a compact oriented one-dimensional submanifold of `B`
that meets the sphere `∂B` transversally, exactly in its boundary points. Two tangles in `B` are
isotopic when a smooth isotopy of `B`, starting at the identity and fixing `∂B` pointwise, ends
at a diffeomorphism that carries one onto the other with its orientation.

## Main definitions

* `Knot.BallTangle c r`: the tangles in the closed ball of centre `c` and radius `r`.
* `Knot.BallTangle.Isotopic T T'`: the tangles `T` and `T'` are isotopic.
-/

open Set Metric
open scoped ContDiff

namespace Knot

/-- A tangle in the closed ball `B` of centre `c` and radius `r` in three-space: a smooth curve in
`B`, compact and oriented, possibly with several components, that is properly embedded. It is
given by its components: finitely many arcs, the images of `[0, 1]` under the smooth maps
`arc i`, and finitely many closed components, the images of the smooth maps `circle j` of period
`1`. Every `arc i` is an immersion that is injective on `[0, 1]`, every `circle j` is an
immersion that is injective on `[0, 1)`, and different components do not meet; so the union of
the components is a compact submanifold of dimension one whose boundary points are the ends
`arc i 0` and `arc i 1` of the arcs, and the increasing parameter orients it. Proper embedding
means: the ends of the arcs lie on the sphere `∂B`, where the velocity of the arc is not tangent
to the sphere, and all other points of the arcs and all points of the closed components lie in
the open ball. Arcs or closed components may be absent.

See more: cdm-vassiliev-book p.418
See more: cdm-vassiliev-book p.418
Convention: a round ball of `ℝ³`; the tangle is given by parametrisations of its components, finitely many arcs and circles, oriented by the parameter; of `arc i` only the part at parameters from 0 to 1 matters; numbering and parametrisation are harmless for isotopy; for `r ≤ 0` only the empty tangle.
-/
structure BallTangle (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ) where
  /-- The number of arcs. -/
  arcs : ℕ
  /-- The number of closed components. -/
  circles : ℕ
  /-- The arcs; only the restriction of `arc i` to `[0, 1]` matters. -/
  arc : Fin arcs → ℝ → EuclideanSpace ℝ (Fin 3)
  /-- The closed components, as maps of period `1`. -/
  circle : Fin circles → ℝ → EuclideanSpace ℝ (Fin 3)
  arc_contDiff : ∀ i, ContDiff ℝ ∞ (arc i)
  circle_contDiff : ∀ j, ContDiff ℝ ∞ (circle j)
  circle_periodic : ∀ j, Function.Periodic (circle j) 1
  arc_deriv_ne_zero : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, deriv (arc i) t ≠ 0
  circle_deriv_ne_zero : ∀ j t, deriv (circle j) t ≠ 0
  arc_injective : ∀ i i', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
    arc i t = arc i' t' → i = i' ∧ t = t'
  circle_injective : ∀ j j', ∀ t ∈ Ico (0 : ℝ) 1, ∀ t' ∈ Ico (0 : ℝ) 1,
    circle j t = circle j' t' → j = j' ∧ t = t'
  arc_ne_circle : ∀ i j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ t', arc i t ≠ circle j t'
  arc_mem_ball : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, arc i t ∈ ball c r
  circle_mem_ball : ∀ j t, circle j t ∈ ball c r
  arc_zero_mem_sphere : ∀ i, arc i 0 ∈ sphere c r
  arc_one_mem_sphere : ∀ i, arc i 1 ∈ sphere c r
  arc_zero_transverse : ∀ i, inner ℝ (deriv (arc i) 0) (arc i 0 - c) ≠ 0
  arc_one_transverse : ∀ i, inner ℝ (deriv (arc i) 1) (arc i 1 - c) ≠ 0

namespace BallTangle

variable {c : EuclideanSpace ℝ (Fin 3)} {r : ℝ}

/-- The set of points of a tangle: the union of its arcs and of its closed components. -/
def carrier (T : BallTangle c r) : Set (EuclideanSpace ℝ (Fin 3)) :=
  (⋃ i, T.arc i '' Icc (0 : ℝ) 1) ∪ ⋃ j, range (T.circle j)

/-- The vectors that point in the direction of the orientation of a tangle: the pairs `(p, w)` of
a point `p` of the tangle and a positive multiple `w` of the velocity, at `p`, of the
parametrisation of the component through `p`. -/
def tangents (T : BallTangle c r) :
    Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
  {q | (∃ i, ∃ t ∈ Icc (0 : ℝ) 1, ∃ a : ℝ, 0 < a ∧ q = (T.arc i t, a • deriv (T.arc i) t)) ∨
    ∃ j t, ∃ a : ℝ, 0 < a ∧ q = (T.circle j t, a • deriv (T.circle j) t)}

end BallTangle

/-- The map `h` restricts to a diffeomorphism of the closed ball of centre `c` and radius `r`
onto itself: it is smooth on the ball and maps it into itself, and so does a map `g` that is
inverse to `h` on the ball. -/
def IsBallDiffeomorphism (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ)
    (h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ContDiffOn ℝ ∞ h (closedBall c r) ∧ MapsTo h (closedBall c r) (closedBall c r) ∧
    ∃ g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      ContDiffOn ℝ ∞ g (closedBall c r) ∧ MapsTo g (closedBall c r) (closedBall c r) ∧
        InvOn g h (closedBall c r) (closedBall c r)

namespace BallTangle

variable {c : EuclideanSpace ℝ (Fin 3)} {r : ℝ}

/-- The map `h` of the closed ball `B` carries the tangle `T` onto the tangle `T'` preserving the
orientation: the image under `h` of the set of points of `T` is the set of points of `T'`, and
the derivative of `h` within `B` sends every vector that points in the direction of the
orientation of `T` at a point `p` to a vector that points in the direction of the orientation of
`T'` at `h p`. -/
def IsCarriedOnto (T T' : BallTangle c r)
    (h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  h '' T.carrier = T'.carrier ∧
    ∀ q ∈ T.tangents, (h q.1, fderivWithin ℝ h (closedBall c r) q.1 q.2) ∈ T'.tangents

/-- Two tangles `T` and `T'` in the same closed ball `B` are isotopic relative to the boundary:
some smooth family `h_u`, `0 ≤ u ≤ 1`, of diffeomorphisms of `B` onto itself, the slices
`h_u = H(·, u)` of one smooth map `H` on `B × [0, 1]`, starts with the identity map `h_0`, keeps
each point of the sphere `∂B` in its place at all times `u`, and ends with a map `h_1` that takes
`T` onto `T'` together with its orientation.

See more: cdm-vassiliev-book p.418
See more: cdm-vassiliev-book p.418
Convention: smoothness on the closed sets `B × I`, `I` the unit interval, and `B` is smoothness within them (`ContDiffOn`), with derivatives taken within `B`; `h_1` preserves the orientation when its derivative sends positive multiples of the velocities of `T` to positive multiples of the velocities of `T'`.
-/
def Isotopic (T T' : BallTangle c r) : Prop :=
  ∃ H : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3),
    ContDiffOn ℝ ∞ H (closedBall c r ×ˢ Icc (0 : ℝ) 1) ∧
    (∀ u ∈ Icc (0 : ℝ) 1, IsBallDiffeomorphism c r fun x => H (x, u)) ∧
    (∀ x ∈ closedBall c r, H (x, 0) = x) ∧
    (∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ sphere c r, H (x, u) = x) ∧
    T.IsCarriedOnto T' fun x => H (x, 1)

end BallTangle

end Knot
