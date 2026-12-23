/-
Slopes in `ℚ ∪ {∞}` of integer pairs and of segments between lattice points.
-/
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Instances.Rat

/-!
# Slopes in `ℚ ∪ {∞}`

A slope is a point of `ℚ ∪ {∞}`, modelled by Mathlib's `OnePoint ℚ`.

* `Slope.ofSegment u v` : the slope of the segment joining two lattice points of the plane, the
  vertical increment divided by the horizontal one.  The segment from the origin to `(b, a)` has
  the slope `a / b`: this is how the class `μ ^ a * λ ^ b` of a curve on a torus with meridian
  `μ` and longitude `λ`, at the point `(b, a)` of the lattice of exponents of `(λ, μ)`, gets the
  slope `a / b`, so that the longitude has slope `0` and the meridian has slope `∞`.
* `Slope.ofPair a b` : the quotient `a / b` of two integers in `ℚ ∪ {∞}`, `∞` when `b = 0`, by
  which the slope of a segment is computed.
-/

open scoped OnePoint

namespace Slope

/-- The quotient `a / b ∈ ℚ ∪ {∞}` of a pair of integers `(a, b)`: the rational number `a / b`
when `b ≠ 0`, and `∞` when `b = 0`.  Proportional pairs have the same quotient, so this is the
point `[a : b]` of the projective line over `ℚ`; the pair `(0, 0)` is sent to `∞`.  The first
entry is the numerator, so `(1, 0)` gives `∞` and `(0, 1)` gives `0`. -/
def ofPair (a b : ℤ) : OnePoint ℚ :=
  if b = 0 then ∞ else (((a : ℚ) / (b : ℚ) : ℚ) : OnePoint ℚ)

/-- The slope in `ℚ ∪ {∞}` of the segment joining two points `u` and `v` of the integer lattice:
the vertical increment divided by the horizontal one, and `∞` for a vertical segment.  For `u = v`
there is no segment and the value is `∞`.

See more: standard textbooks
Convention: the first coordinate is horizontal and the second vertical; for `u = v`, where there is no segment and no slope, the value is `∞` -/
def ofSegment (u v : ℤ × ℤ) : OnePoint ℚ :=
  ofPair (v.2 - u.2) (v.1 - u.1)

end Slope
