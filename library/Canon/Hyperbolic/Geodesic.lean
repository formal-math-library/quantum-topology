/-
Complete geodesics and ideal triangles of hyperbolic 3-space.
-/
import Canon.Hyperbolic.UpperHalfSpace

/-!
# Geodesic lines and ideal triangles in the upper half-space

In the upper half-space model the complete geodesics of hyperbolic 3-space are the vertical
half-lines and the open half-circles that meet the boundary plane `ℂ` at a right angle.  An
ideal triangle is a triangle whose three sides are complete geodesics and whose three vertices
are points at infinity; all of them are images of one standard triangle under the
orientation-preserving isometries.

## Main definitions

* `Hyperbolic.IsGeodesicLine L`: the subset `L` of the upper half-space is a complete geodesic.
* `Hyperbolic.standardIdealTriangle`: the ideal triangle with vertices `0`, `1` and `∞` in the
  vertical half-plane over the real axis.
* `Hyperbolic.IsIdealTriangle T`: the subset `T` is a (filled, totally geodesic) ideal triangle.
-/

namespace Hyperbolic

/-- A subset `L` of the upper half-space is a *geodesic line* (a hyperbolic line, that is, a
complete geodesic of hyperbolic 3-space) if it is a vertical half-line `{(b, t) | t > 0}` over a
point `b` of the boundary plane `ℂ`, or a half-circle orthogonal to the boundary plane: for a
centre `c : ℂ`, a direction `u ≠ 0` in `ℂ` and a radius `r ≠ 0`, the set of the points `(z, t)`
with `z` on the real line through `c` in the direction `u` and `|z - c|² + t² = r²`.

See more: thurston-gt3m-notes p.22 ; thurston-gt3m-notes p.49
Convention: a geodesic line is the subset, without parametrisation or orientation. -/
def IsGeodesicLine (L : Set UpperHalfSpace) : Prop :=
  (∃ b : ℂ, L = {p | p.z = b}) ∨
    ∃ (c u : ℂ) (r : ℝ), u ≠ 0 ∧ r ≠ 0 ∧
      L = {p | (∃ s : ℝ, p.z = c + s * u) ∧ Complex.normSq (p.z - c) + p.t * p.t = r * r}

/-- The *standard ideal triangle* of the upper half-space: the part of the vertical half-plane
over the real axis that lies between the vertical half-lines over `0` and `1` and on or outside
the half-circle with diameter `[0, 1]`.  In the coordinates `(x, t)` of that half-plane it is
given by `0 ≤ x ≤ 1` and `x (1 - x) ≤ t²`.  Its three sides are the geodesic lines with end
points `0, ∞`, then `1, ∞`, then `0, 1`, and the sides belong to it. -/
def standardIdealTriangle : Set UpperHalfSpace :=
  {p | p.z.im = 0 ∧ 0 ≤ p.z.re ∧ p.z.re ≤ 1 ∧ p.z.re * (1 - p.z.re) ≤ p.t * p.t}

/-- A subset `T` of the upper half-space is an *ideal triangle* (totally geodesic, filled, with
its three sides and without its three vertices, which are at infinity) if it is the image of the
standard ideal triangle with vertices `0`, `1`, `∞` under the Möbius action of some element of
`SL(2, ℂ)`, that is, under an orientation-preserving isometry of hyperbolic 3-space.

See more: bonahon-liu-quantum-teichmuller-representations p.28 ; purcell-hyperbolic-knot-theory p.48
Convention: the triangle is the filled region with its three sides, as a subset; all ideal triangles are taken to be the isometric images of the one with vertices `0`, `1`, `∞`. -/
def IsIdealTriangle (T : Set UpperHalfSpace) : Prop :=
  ∃ g : Matrix.SpecialLinearGroup (Fin 2) ℂ, T = (fun p => g • p) '' standardIdealTriangle

end Hyperbolic
