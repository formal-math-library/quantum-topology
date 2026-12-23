/-
Points at infinity of hyperbolic 3-space as limits: the ideal vertices of a map from the ideal
triangle to the upper half-space.
-/
import Canon.Hyperbolic.Basic
import Canon.Surface.IdealTriangulation
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Ideal vertices of a triangle in hyperbolic 3-space

The sphere at infinity of the upper half-space model of hyperbolic 3-space is the plane `ℂ` of
height zero together with one point `∞`: the points of `OnePoint ℂ`.  The upper half-space and
its sphere at infinity lie in the one-point compactification of `ℂ × ℝ`, and a point of the
upper half-space tends to a point at infinity when it does so there: it tends to the point `b`
of the plane when its coordinates tend to `(b, 0)`, and to `∞` when it leaves every bounded
part of `ℂ × ℝ`.

A map from the ideal triangle of barycentric coordinates to the upper half-space, such as a
parametrisation of an ideal triangle of hyperbolic space, has an ideal vertex at a missing
corner when it tends there to a point at infinity.

## Main definitions

* `Hyperbolic.idealNhds w`: the trace on the upper half-space of the neighbourhoods of the point
  at infinity `w`.
* `Hyperbolic.HasIdealVertex h i w`: the map `h` from the ideal triangle tends to the point at
  infinity `w` at the missing corner `i`.
-/

open Topology

noncomputable section

namespace Hyperbolic

/-- The trace on the upper half-space of the neighbourhoods of the point at infinity `w`, a
point of the plane `ℂ` or the point `∞`: the upper half-space is placed in the one-point
compactification of `ℂ × ℝ` by its coordinates `(z, t)`, a point `b` of the plane at infinity
is the point `(b, 0)` there, and `∞` is the added point.  A point of the upper half-space tends
to `b` when its coordinates tend to `(b, 0)`, and to `∞` when it leaves every compact part of
`ℂ × ℝ`. -/
def idealNhds (w : OnePoint ℂ) : Filter UpperHalfSpace :=
  Filter.comap (fun p : UpperHalfSpace => (((p.z, p.t) : ℂ × ℝ) : OnePoint (ℂ × ℝ)))
    (𝓝 (w.map fun b : ℂ => ((b, 0) : ℂ × ℝ)))

/-- The map `h`, from the ideal triangle of barycentric coordinates to the upper half-space, has
the point at infinity `w` as its *ideal vertex* at the corner `i`: the point `h y` tends to `w`
as `y` tends, in the ideal triangle, to its missing vertex `i`. -/
def HasIdealVertex (h : Surface.idealTriangle → UpperHalfSpace) (i : Fin 3) (w : OnePoint ℂ) :
    Prop :=
  Filter.Tendsto h
    (Filter.comap (Subtype.val : Surface.idealTriangle → Fin 3 → ℝ) (𝓝 (Pi.single i 1)))
    (idealNhds w)

end Hyperbolic
