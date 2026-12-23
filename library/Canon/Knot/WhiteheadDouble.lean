/-
Whitehead doubles of knots in the 3-sphere.
-/
import Canon.Knot.Framing
import Canon.Manifold3.OrientedSurgery
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Whitehead doubles

The Whitehead double `D_ε(K, t)` of a knot `K` in the oriented 3-sphere is the satellite of `K`
whose pattern is the Whitehead clasp with `t` full twists.  The clasp is a closed curve in the
solid torus `S¹ × D²` that runs around the solid torus and back again, so that its winding number
is `0`, and whose two turning loops hook into each other; the sign `ε` of the two crossings of
the hook is the sign of the clasp.  The pattern is carried into the 3-sphere by a tube around
`K`, an embedding of the solid torus onto a neighbourhood of `K`, that preserves orientation and
is zero-framed.

## Main definitions

* `Knot.whiteheadClasp b`: the untwisted pattern, a curve in the coordinates `ℝ × ℂ` of a solid
  torus; the clasp is positive for `b = true` and negative for `b = false`.
* `Knot.whiteheadPattern t b`: the pattern with `t` full twists, right-handed for `t > 0`.
* `Knot.IsWhiteheadDouble o K t b D`: the knot `D` is the `t`-twisted Whitehead double of the
  knot `K` with clasp sign `b`, for the orientation `o` of the 3-sphere.
-/

open scoped Manifold
open Metric

namespace Knot

/-- The Whitehead clasp, the untwisted Whitehead pattern: a closed curve `s ↦ (θ, w)` in the
coordinates `ℝ × ℂ` of a solid torus `S¹ × D²` (circle coordinate `θ` modulo `2π`, disc coordinate
`w`), with `θ = (3π/2) sin s` and `w = 1/2 + cos s / 4 ± i sin (2s) / 4`, the sign being `+` for
`b = true`.

The curve lies in the open solid torus `|w| < 1`, off the core `w = 0`.  It leaves the disc
`θ = 0` at `w = 3/4`, runs three quarters of the way round, turns back at `θ = 3π/2` and returns
to the disc `θ = 0` at `w = 1/4`; then it does the same in the opposite direction.  So it closes
up in the coordinate `θ` itself: its winding number around the solid torus is `0`.  Over the half
`|θ| < π/2` of the circle it consists of two parallel strands, run through in opposite
directions.  Over the other half its two turning loops overlap; seen along the coordinate `Im w`
they cross twice, each loop passing once over the other: this is the clasp.  For the orientation
of the solid torus given by the coordinates `θ`, `Re w`, `Im w` in this order, both crossings are
positive when `b = true` and negative when `b = false`.  Conjugating `w` exchanges the two
curves. -/
noncomputable def whiteheadClasp (b : Bool) (s : ℝ) : ℝ × ℂ :=
  (3 * Real.pi / 2 * Real.sin s,
    ⟨1 / 2 + Real.cos s / 4, (if b then 1 else -1) * Real.sin (2 * s) / 4⟩)

/-- The `t`-twisted Whitehead pattern: the image of the Whitehead clasp `Knot.whiteheadClasp b`
under the `t`-th power of the twist `(θ, w) ↦ (θ, e^{iθ} w)` of the solid torus, which turns the
meridian disc over `θ` by the angle `θ`.

This twist is a Dehn twist of the solid torus along a meridian disc, with the rotation by one
full turn spread evenly along the circle.  It is right-handed for the orientation of the solid
torus given by the coordinates `θ`, `Re w`, `Im w`: two strands that run in the same direction
along the circle are carried to strands that cross twice, and both crossings are positive.  So
the pattern has `t` right-handed full twists when `t > 0` and `|t|` left-handed ones when
`t < 0`; for `t = 0` it is the clasp. -/
noncomputable def whiteheadPattern (t : ℤ) (b : Bool) (s : ℝ) : ℝ × ℂ :=
  ((whiteheadClasp b s).1,
    Complex.exp (t * (whiteheadClasp b s).1 * Complex.I) * (whiteheadClasp b s).2)

/-- The knot `D` is the `t`-twisted Whitehead double of the knot `K` with clasp sign `b`, in the
3-sphere with the orientation `o`: the knot `D_ε(K, t)` with `ε = +` for `b = true` and `ε = -`
for `b = false`.  This means that for some tube `T` around `K` that is zero-framed and preserves
orientation, `D` is isotopic to the image under `T` of the `t`-twisted Whitehead pattern
`Knot.whiteheadPattern t b`.

The tube is an embedding of the solid torus onto a neighbourhood of `K` that sends the core to
`K`.  It is zero-framed: it sends the longitude `S¹ × {1}` of the solid torus to the preferred
longitude of `K`, the parallel of `K` that is null-homologous in the complement of `K`.  It
preserves orientation, from the solid torus with the coordinates `θ`, `Re w`, `Im w` to the
3-sphere with the orientation `o`, so positive crossings of the pattern are positive crossings
of the double.  The parameter `t` counts full twists of the two parallel strands of the double,
right-handed for `t > 0`; the double is untwisted when `t = 0`.  For the opposite orientation of
the sphere the `t`-twisted double with clasp sign `b` is the `(-t)`-twisted double with the
other clasp sign.

See more: standard textbooks
Convention: the 3-sphere is the unit sphere of `ℝ⁴`, with any orientation `o`; a relation, the double being determined up to isotopy; `true` is the clasp sign `+`; the pattern is an explicit curve in `S¹ × D²`, oriented by the coordinates `θ`, `Re w`, `Im w`, with the Dehn twist spread evenly along the circle. -/
def IsWhiteheadDouble (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (t : ℤ) (b : Bool)
    (D : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) : Prop :=
  ∃ T : Tube K, T.IsZeroFramed ∧ T.PreservesOrientation o ∧
    ∃ D' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      (∀ s, D' 0 s = T 0 (whiteheadPattern t b s)) ∧ D.IsotopicB D'

end Knot
