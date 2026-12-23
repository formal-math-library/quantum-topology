import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Interval.Set.Basic

/-!
# Marked diagrams of tangles in a ball

Khovanov and Rozansky take a tangle to be a compact oriented 1-manifold properly embedded in a
ball, with its end points on a fixed great circle of the boundary sphere. The projection of a
tangle in generic position to the plane of the great circle is its diagram, and a marked diagram
is a diagram with finitely many marks, points of the diagram other than its crossings, among them
the end points, such that every segment of the diagram between two crossings contains a mark.

The ball is the closed unit ball of `ℝ³` with coordinates `(x, y, z)`, the great circle is the
unit circle of the plane `y = 0`, and the projection forgets `y`.

## Main definitions

* `KhovanovRozansky.TangleInBall k l`: the tangles with `k` arcs and `l` closed components.
* `KhovanovRozansky.TangleInBall.MarkedDiagram L`: the marked diagrams of the tangle `L`.
-/

open Set
open scoped ContDiff

namespace KhovanovRozansky

/-- The open unit ball of `ℝ³`, with coordinates `(x, y, z)`. -/
def openBall : Set (ℝ × ℝ × ℝ) :=
  {p | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 < 1}

/-- The great circle in which the plane `y = 0` meets the unit sphere of `ℝ³`. -/
def greatCircle : Set (ℝ × ℝ × ℝ) :=
  {p | p.2.1 = 0 ∧ p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 1}

/-- A tangle in a ball, with `k` arcs and `l` closed components: a smooth embedding of a compact
oriented one-dimensional manifold into the closed unit ball of `ℝ³` that sends the boundary
points to the great circle of the unit sphere in the plane `y = 0` and all other points into the
open ball.

The manifold is the disjoint union of `k` intervals `[0, 1]` and `l` circles `ℝ/ℤ`, each oriented
by the increasing parameter; both numbers may be zero. The `i`-th interval is embedded by the
restriction of `arc i` to `[0, 1]` and the `j`-th circle by the `1`-periodic map `circle j`. An
injective immersion of a compact manifold is an embedding, which is how the embedding condition
is stated.

See more: khovanov-rozansky-matrix-factorizations-i p.81
Convention: the ball is the closed unit ball of `ℝ³` and the great circle is the unit circle of the plane `y = 0`; the manifold is `k` unit intervals and `l` circles `ℝ/ℤ`, oriented by the increasing parameter; circle maps have period 1 on `ℝ`, interval maps restrict smooth maps on `ℝ`.
-/
structure TangleInBall (k l : ℕ) where
  /-- The arcs; only the restriction of `arc i` to `[0, 1]` matters. -/
  arc : Fin k → ℝ → ℝ × ℝ × ℝ
  /-- The closed components, as `1`-periodic maps. -/
  circle : Fin l → ℝ → ℝ × ℝ × ℝ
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
  arc_mem_openBall : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, arc i t ∈ openBall
  circle_mem_openBall : ∀ j t, circle j t ∈ openBall
  arc_zero_mem : ∀ i, arc i 0 ∈ greatCircle
  arc_one_mem : ∀ i, arc i 1 ∈ greatCircle

namespace TangleInBall

variable {k l : ℕ}

/-- The image of a tangle: the union of its arcs and of its closed components. -/
def carrier (L : TangleInBall k l) : Set (ℝ × ℝ × ℝ) :=
  (⋃ i, L.arc i '' Icc (0 : ℝ) 1) ∪ ⋃ j, range (L.circle j)

/-- The parametrisation of a component of a tangle: the arc `L.arc i` for `Sum.inl i` and the
closed curve `L.circle j` for `Sum.inr j`. -/
def curve (L : TangleInBall k l) (x : Fin k ⊕ Fin l) : ℝ → ℝ × ℝ × ℝ :=
  Sum.elim L.arc L.circle x

/-- The parameters of a component: the interval `[0, 1]` for an arc and all real numbers for a
closed component, which is run through once on every interval of length `1`. -/
def parameters (x : Fin k ⊕ Fin l) : Set ℝ :=
  Sum.elim (fun _ => Icc (0 : ℝ) 1) (fun _ => univ) x

/-- The points of a tangle together with the velocity vector of the parametrisation at each of
them. -/
def jets (L : TangleInBall k l) : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :=
  {j | ∃ x, ∃ t ∈ parameters x, j = (L.curve x t, deriv (L.curve x) t)}

/-- The projection of `ℝ³` along the `y`-axis onto the `(x, z)`-plane, the plane of the great
circle. -/
def proj (p : ℝ × ℝ × ℝ) : ℝ × ℝ :=
  (p.1, p.2.2)

/-- The projection of a tangle to the plane of the great circle is generic: the projected
velocity vanishes nowhere, two distinct points of the tangle over the same point of the plane
have linearly independent projected velocities, and at most two points of the tangle lie over
any point of the plane. The projection is then the diagram of the tangle. -/
def HasGenericProjection (L : TangleInBall k l) : Prop :=
  (∀ j ∈ L.jets, proj j.2 ≠ 0) ∧
  (∀ j ∈ L.jets, ∀ j' ∈ L.jets, j.1 ≠ j'.1 → proj j.1 = proj j'.1 →
    (proj j.2).1 * (proj j'.2).2 - (proj j.2).2 * (proj j'.2).1 ≠ 0) ∧
  ∀ p ∈ L.carrier, ∀ q ∈ L.carrier, ∀ r ∈ L.carrier,
    proj p = proj q → proj q = proj r → p = q ∨ q = r ∨ p = r

/-- The crossings of the diagram of a tangle: the points of the plane over which lie two distinct
points of the tangle. -/
def crossings (L : TangleInBall k l) : Set (ℝ × ℝ) :=
  {c | ∃ p ∈ L.carrier, ∃ q ∈ L.carrier, p ≠ q ∧ proj p = c ∧ proj q = c}

/-- A marked diagram of a tangle `L` in a ball: the projection of `L` to the plane of the great
circle is generic, so that it is a diagram of `L`, and finitely many points of the diagram are
chosen as marks, in such a way that every segment of the diagram whose two ends are crossings
contains a mark. A mark is a point placed on a strand of the diagram: it is not a crossing, so
that exactly one point of the tangle lies over it. The end points of the diagram, which lie on
the great circle, are marks.

A segment whose ends are crossings is the projection of a piece of a component of `L` between two
parameters `s < t` that lie over crossings, with no parameter over a crossing in between; for a
closed component the parameters are taken in `ℝ`, so that a segment may pass the parameter `0`.
A closed component without crossings need not carry a mark.

See more: khovanov-rozansky-matrix-factorizations-i p.81
Convention: the marks are given as a finite set of points of the plane of the great circle that lie on the diagram and are not crossings; the end points of the arcs belong to this set; the number of marks is not fixed.
-/
structure MarkedDiagram (L : TangleInBall k l) where
  /-- The projection of the tangle is generic. -/
  generic : L.HasGenericProjection
  /-- The marks, as points of the plane of the great circle. -/
  marks : Set (ℝ × ℝ)
  /-- There are finitely many marks. -/
  finite_marks : marks.Finite
  /-- The marks lie on the diagram. -/
  marks_subset : marks ⊆ proj '' L.carrier
  /-- No mark is a crossing: a mark lies on one strand of the diagram. -/
  notMem_crossings : ∀ p ∈ marks, p ∉ L.crossings
  /-- The end points of the diagram are marks. -/
  boundary_mem : ∀ i, proj (L.arc i 0) ∈ marks ∧ proj (L.arc i 1) ∈ marks
  /-- Every segment between two crossings contains a mark. -/
  exists_mark : ∀ (x : Fin k ⊕ Fin l), ∀ s ∈ parameters x, ∀ t ∈ parameters x, s < t →
    proj (L.curve x s) ∈ L.crossings → proj (L.curve x t) ∈ L.crossings →
    (∀ u ∈ Ioo s t, proj (L.curve x u) ∉ L.crossings) →
    ∃ u ∈ Ioo s t, proj (L.curve x u) ∈ marks

end TangleInBall

end KhovanovRozansky
