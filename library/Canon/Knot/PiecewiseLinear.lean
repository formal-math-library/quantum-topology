/-
Piecewise linear knots in the 3-sphere and piecewise linear ambient isotopy.
-/
import Canon.Knot.Polygonal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.UnitInterval

/-!
# Piecewise linear knots in the 3-sphere and their ambient isotopies

The 3-sphere is the unit sphere of `ℝ⁴ = EuclideanSpace ℝ (Fin 4)`.  It is given the piecewise
linear structure of the boundary of the cube `[-1, 1]⁴`, the unit sphere of `Fin 4 → ℝ` for the
maximum norm: the radial projection `Knot.cubeProjection` identifies the two.

* `Knot.cubeProjection`: the radial projection of the 3-sphere onto the boundary of the cube.
* `Knot.IsPiecewiseLinearKnot K`: the projection of the subset `K` of the 3-sphere is a simple
  closed polygon.
* `Knot.IsPiecewiseLinearHomotopy h`: the family `h : S³ × [0, 1] → S³` is continuous and, read on
  the cube, everywhere given by one of finitely many affine maps.
* `Knot.PLAmbientIsotopic K₁ K₂`: a piecewise linear family of homeomorphisms of the 3-sphere moves
  `K₁` onto `K₂`.
-/

open Metric

namespace Knot

/-- The radial projection of the 3-sphere onto the boundary of the cube `[-1, 1]⁴`: the point `x`
of the unit sphere of `ℝ⁴` goes to `x / max (|x 0|, |x 1|, |x 2|, |x 3|)`, a point of `Fin 4 → ℝ`
whose largest coordinate has absolute value `1`.  It is a homeomorphism of the sphere onto the
boundary of the cube, along which the sphere receives its piecewise linear structure. -/
noncomputable def cubeProjection (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : Fin 4 → ℝ :=
  fun i => x.1 i / max (max |x.1 0| |x.1 1|) (max |x.1 2| |x.1 3|)

/-- A subset `K` of the 3-sphere is a *piecewise linear knot* if its radial projection to the
boundary of the cube `[-1, 1]⁴` is a polygonal knot: a simple closed curve made of finitely many
straight segments.

See more: purcell-hyperbolic-knot-theory p.13
Convention: the 3-sphere is the unit sphere of Euclidean 4-space with the piecewise linear structure of the boundary of the cube, carried over by radial projection; a knot is taken as a subset. -/
def IsPiecewiseLinearKnot (K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) : Prop :=
  IsPolygonal (cubeProjection '' K)

/-- A family `h : S³ × [0, 1] → S³` of maps of the 3-sphere is *piecewise linear* if it is
continuous and there are finitely many affine maps `ℝ⁴ × ℝ → ℝ⁴` such that, at every point `x` and
time `t`, the projection to the cube of `h (x, t)` is the value of one of them at the pair of the
projection of `x` and `t`.  For a continuous map this is piecewise linearity on the polyhedron
`∂[-1, 1]⁴ × [0, 1]`. -/
def IsPiecewiseLinearHomotopy
    (h : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × unitInterval →
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : Prop :=
  Continuous h ∧ ∃ A : Finset (((Fin 4 → ℝ) × ℝ) →ᵃ[ℝ] (Fin 4 → ℝ)),
    ∀ p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × unitInterval,
      ∃ a ∈ A, cubeProjection (h p) = a (cubeProjection p.1, (p.2 : ℝ))

/-- Two subsets `K₁`, `K₂` of the 3-sphere (in the source: two knots or links) are *piecewise
linearly ambient isotopic* if there is a piecewise linear homotopy `h : S³ × [0, 1] → S³` such
that every `h (·, t)` is a homeomorphism of the 3-sphere, `h (·, 0)` maps `K₁` onto itself and
`h (·, 1)` maps `K₁` onto `K₂`.

See more: purcell-hyperbolic-knot-theory p.14
Convention: of the two categories that the source allows for the homotopy, the piecewise linear one is taken, for the cube structure of the sphere and the affine structure of the unit interval. -/
def PLAmbientIsotopic (K₁ K₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) : Prop :=
  ∃ h : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × unitInterval →
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
    IsPiecewiseLinearHomotopy h ∧ (∀ t : unitInterval, IsHomeomorph fun x => h (x, t)) ∧
      (fun x => h (x, 0)) '' K₁ = K₁ ∧ (fun x => h (x, 1)) '' K₁ = K₂

end Knot
