/-
Hyperbolic cone manifolds of dimension three.
-/
import Canon.Hyperbolic.UpperHalfSpace
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Hyperbolic cone manifolds

Around a geodesic of hyperbolic 3-space one has cylindrical coordinates `(r, θ, ζ)`: the distance
`r ≥ 0` from the geodesic, the angle `θ` of rotation about it and the height `ζ` along it.  The
angle is counted modulo `2π`.  Counting it modulo another number `α > 0` gives the model hyperbolic
cone of cone angle `α`; a hyperbolic cone manifold looks, near each of its points, like a ball of
hyperbolic space or like a ball about an axis point of such a cone.

A point of the model cone is written as a pair `(w, ζ)` of a complex number and a real number:
`|w|` is the distance `r` from the axis, the argument of `w` is the angle `θ` rescaled from a full
turn `α` to a full turn `2π`, and `ζ` is the height.  The axis is the set of pairs `(0, ζ)`.

## Main definitions

* `Hyperbolic.IsConeManifold.coneDist`: the distance function of the model cone of cone angle `α`.
* `Hyperbolic.IsConeManifold`: a metric space is a hyperbolic cone manifold with a given singular
  locus and a given cone angle at each point of it.
-/

open Real ComplexConjugate

noncomputable section

namespace Hyperbolic

/-- The distance between two points `p = (w, ζ)` and `q = (w', ζ')` of the model hyperbolic cone
of cone angle `α`.  The point `(w, ζ)` has cylindrical coordinates `r = |w|`, the distance from
the axis, `θ = α / (2π) · arg w`, the angle about the axis, counted modulo `α`, and height `ζ`
along the axis.  The metric of the cone is `dr² + sinh² r dθ² + cosh² r dζ²`, so the distance `d`
of two points is given by `cosh d = cosh (ζ - ζ') cosh r cosh r' - sinh r sinh r' cos φ`, where `φ`
is the angle between the two points seen from the axis: their angular distance modulo `α`, or `π`
if that is larger (a shortest path then passes through the axis). -/
def IsConeManifold.coneDist (α : ℝ) (p q : ℂ × ℝ) : ℝ :=
  arcosh (cosh (p.2 - q.2) * cosh ‖p.1‖ * cosh ‖q.1‖ -
    sinh ‖p.1‖ * sinh ‖q.1‖ * cos (min (α / (2 * π) * |Complex.arg (p.1 * conj q.1)|) π))

/-- A metric space `Y` is a hyperbolic cone manifold of dimension three with singular locus
contained in `Sing` and cone angle `α y > 0` at each point `y` of `Sing`: every point outside
`Sing` is the centre of a ball of `Y` that is isometric to a ball of hyperbolic 3-space, and every
point `y` of `Sing` is the centre of a ball of `Y` that is isometric to a ball about a point on the
axis of the model cone of cone angle `α y`, the points of `Sing` being those that go to the axis.

See more: purcell-hyperbolic-knot-theory p.120
Convention: the singular locus and the cone angle at each of its points are data, and only the values of `α` on `Sing` are used; where `α y = 2π` the points of `Sing` are smooth points too, and `Sing` is there any set that is locally a geodesic. -/
def IsConeManifold (Y : Type*) [MetricSpace Y] (Sing : Set Y) (α : Y → ℝ) : Prop :=
  (∀ y, y ∉ Sing → ∃ ε : ℝ, 0 < ε ∧ ∃ f : Y → UpperHalfSpace,
    (∀ a ∈ Metric.ball y ε, ∀ b ∈ Metric.ball y ε, dist (f a) (f b) = dist a b) ∧
    f '' Metric.ball y ε = Metric.ball (f y) ε) ∧
  ∀ y, y ∈ Sing → 0 < α y ∧ ∃ ε : ℝ, 0 < ε ∧ ∃ ψ : Y → ℂ × ℝ,
    (∀ a ∈ Metric.ball y ε, (ψ a).1 = 0 ↔ a ∈ Sing) ∧
    (∀ a ∈ Metric.ball y ε, ∀ b ∈ Metric.ball y ε,
      IsConeManifold.coneDist (α y) (ψ a) (ψ b) = dist a b) ∧
    ψ '' Metric.ball y ε = {c | IsConeManifold.coneDist (α y) (ψ y) c < ε}

end Hyperbolic
