/-
Slice knots.
-/
import Canon.Knot.Basic
import Canon.Surface.Basic
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Slice knots

The three-sphere is the boundary of the closed unit ball `B⁴` of `ℝ⁴`.  A knot of the
three-sphere bounds compact connected orientable smooth surfaces that are properly embedded in
the ball, its slice surfaces, and the least genus of such a surface is the slice genus of the
knot.  The knot is slice when its slice genus is zero: it bounds a smooth disc that is properly
embedded in the ball.

## Main definitions

* `Knot.IsSlice.IsSurface K S g`: the subset `S` of `ℝ⁴` is a slice surface of genus `g` of the
  knot `K`.
* `Knot.IsSlice K`: the knot `K` of the three-sphere is slice.
-/

open scoped Manifold ContDiff

namespace Knot

/-- The subset `S` of `ℝ⁴` is a slice surface of genus `g` of the knot `K` of the unit sphere: a
compact connected orientable surface of genus `g` that is smoothly and properly embedded in the
closed unit ball `B⁴` with boundary `K`.  There are three conditions.

* Every point of `S` has a chart of `ℝ⁴` adapted to the ball and to `S`: a diffeomorphism `φ`
  between open subsets of `ℝ⁴` that carries the part of `B⁴` in its domain onto the part of the
  half-space `y₀ ≥ 0` in its range, and the part of `S` in its domain onto the part of the
  half-plane `y₀ ≥ 0`, `y₂ = y₃ = 0` in its range.  So `S` is a smooth surface in the ball that
  meets the sphere exactly in its boundary curve and is nowhere tangent to the sphere.
* The points of `S` on the unit sphere are the points of `K`.
* `S` is a compact connected orientable surface of genus `g` with one boundary circle and no
  puncture. -/
def IsSlice.IsSurface (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (S : Set (EuclideanSpace ℝ (Fin 4))) (g : ℕ) : Prop :=
  (∀ p ∈ S, ∃ φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)),
      p ∈ φ.source ∧ ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
      φ '' (φ.source ∩ Metric.closedBall 0 1) = φ.target ∩ {y | 0 ≤ y 0} ∧
      φ '' (φ.source ∩ S) = φ.target ∩ {y | 0 ≤ y 0 ∧ y 2 = 0 ∧ y 3 = 0}) ∧
  S ∩ Metric.sphere 0 1 = Subtype.val '' K.carrier ∧
  Surface.IsOfType S g 1 0

/-- A knot `K` of the three-sphere, the boundary of the closed unit ball `B⁴` of `ℝ⁴`, is
**slice** when its slice genus is zero.  The slice genus is the least genus of a slice surface
of `K`: a compact connected orientable surface smoothly embedded in `B⁴` whose boundary lies in
the sphere and is `K`.

See more: beke-hayden-tour-dimension-four p.19
See more: livingston-survey-knot-concordance p.4
See more: beke-hayden-tour-dimension-four p.19
See more: livingston-survey-knot-concordance p.4
Convention: smooth category, and embedded is read with adapted charts; the least genus is an infimum of natural numbers, and every knot has slice surfaces, so the value `0` of `sInf` on the empty set does not occur; the surfaces are orientable and carry no chosen orientation. -/
def IsSlice (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) : Prop :=
  sInf {g | ∃ S, IsSlice.IsSurface K S g} = 0

end Knot
