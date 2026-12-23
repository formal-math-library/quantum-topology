import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Hyperbolic 3-space: the upper half-space model in coordinates

This file gives the coordinate formulas of the upper half-space model of hyperbolic 3-space. The
structures built on them (metric space, action of `SL(2, ℂ)`, isometry group) are in
`Canon.Hyperbolic.UpperHalfSpace`.

## Main definitions

* `Hyperbolic.UpperHalfSpace`: the type of points `(z, t)` with `z : ℂ` and `0 < t`, with the
  topology and the Borel structure of a subset of `ℂ × ℝ`.
* `Hyperbolic.UpperHalfSpace.hyperbolicDist`: the hyperbolic distance.
* `Hyperbolic.UpperHalfSpace.hyperbolicVolume`: the hyperbolic volume `dx dy dt / t³`; it is the
  `volume` of the `MeasureSpace` instance.
-/

open MeasureTheory

noncomputable section

namespace Hyperbolic

/-- The underlying set of the upper half-space model of hyperbolic 3-space: the points `(z, t)`
of `ℂ × ℝ` with `t > 0`. -/
def UpperHalfSpace : Type :=
  { p : ℂ × ℝ // 0 < p.2 }

namespace UpperHalfSpace

instance : TopologicalSpace UpperHalfSpace :=
  instTopologicalSpaceSubtype

instance : MeasurableSpace UpperHalfSpace :=
  Subtype.instMeasurableSpace

instance : BorelSpace UpperHalfSpace :=
  Subtype.borelSpace _

/-- The coordinate of a point in the boundary plane `ℂ`. -/
def z (p : UpperHalfSpace) : ℂ :=
  p.1.1

/-- The height of a point above the boundary plane. -/
def t (p : UpperHalfSpace) : ℝ :=
  p.1.2

/-- The hyperbolic distance of the upper half-space model of hyperbolic 3-space, the distance of
the Riemannian metric `(dx² + dy² + dt²) / t²`: half the distance has hyperbolic sine the
Euclidean distance of the two points divided by `2 √(t s)`, where `t` and `s` are their heights.
It is the least length of a curve for this metric, by `Checks.ArcLength.isLeast_hyperbolicDist`.
Equivalently it is the number `d ≥ 0` with
`cosh d = 1 + (|p.z - q.z|² + (p.t - q.t)²) / (2 p.t q.t)`, by
`Hyperbolic.UpperHalfSpace.eq_hyperbolicDist_iff`.

See more: purcell-hyperbolic-knot-theory p.49 ; thurston-gt3m-notes p.22
Convention: the hyperbolic metric of the upper half-space is given by its distance function in closed form, the geodesic distance of the Riemannian metric `(dx² + dy² + dt²) / t²`, and not by the metric tensor. -/
def hyperbolicDist (p q : UpperHalfSpace) : ℝ :=
  2 * Real.arsinh (√(Complex.normSq (p.z - q.z) + (p.t - q.t) ^ 2) / (2 * √(p.t * q.t)))

/-- The hyperbolic volume of the upper half-space model of hyperbolic 3-space: the measure
`dx dy dt / t³` in the coordinates `(x + i y, t)`, the volume of the Riemannian metric
`(dx² + dy² + dt²) / t²`. It is the three-dimensional Hausdorff measure of the hyperbolic distance
(`Hyperbolic.UpperHalfSpace.hyperbolicVolume_eq_euclideanHausdorffMeasure`).

See more: purcell-hyperbolic-knot-theory p.188 ; thurston-gt3m-notes p.175
Convention: the volume element `dx dy dt / t³` is taken as a Borel measure on the upper half-space, the Lebesgue measure of `ℂ × ℝ` with density `1 / t³` there. -/
def hyperbolicVolume : Measure UpperHalfSpace :=
  ((volume : Measure (ℂ × ℝ)).withDensity fun q => ENNReal.ofReal (1 / q.2 ^ 3)).comap
    fun p : UpperHalfSpace => (p.z, p.t)

instance : MeasureSpace UpperHalfSpace :=
  ⟨hyperbolicVolume⟩

end UpperHalfSpace

end Hyperbolic
