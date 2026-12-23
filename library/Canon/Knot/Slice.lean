/-
Slice surfaces of a knot in the three-sphere and the slice genus.
-/
import Canon.Knot.Basic
import Canon.Surface.Basic
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Slice surfaces and the slice genus

The three-sphere is the unit sphere of `ℝ⁴ = EuclideanSpace ℝ (Fin 4)` and bounds the closed unit
ball `B⁴`.  A knot in the three-sphere bounds surfaces inside the ball; the least genus of such a
surface is the slice genus of the knot.

## Main definitions

* `Knot.IsSliceSurface K S g`: the subset `S` of `ℝ⁴` is a slice surface of genus `g` of the
  knot `K`.
* `Knot.sliceGenus K`: the slice genus of `K`.
-/

open scoped Manifold ContDiff

namespace Knot

/-- The subset `S` of `ℝ⁴` is a slice surface of genus `g` of the knot `K` in the unit sphere.

* Every point of `S` has a chart of `ℝ⁴` adapted to the ball and to `S`: a diffeomorphism `φ`
  between open subsets of `ℝ⁴` that carries the part of the closed unit ball in its domain onto
  the part of the half-space `y₀ ≥ 0` in its range, and the part of `S` in its domain onto the
  part of the half-plane `y₀ ≥ 0`, `y₂ = y₃ = 0` in its range.  So `S` is a smooth surface in
  the ball, it meets the sphere exactly in its boundary curve, and it is nowhere tangent to the
  sphere.
* The points of `S` on the unit sphere are the points of `K`.
* As a topological space, `S` is a compact connected orientable surface of genus `g` with one
  boundary circle. -/
def IsSliceSurface (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (S : Set (EuclideanSpace ℝ (Fin 4))) (g : ℕ) : Prop :=
  (∀ p ∈ S, ∃ φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)),
      p ∈ φ.source ∧ ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
      φ '' (φ.source ∩ Metric.closedBall 0 1) = φ.target ∩ {y | 0 ≤ y 0} ∧
      φ '' (φ.source ∩ S) = φ.target ∩ {y | 0 ≤ y 0 ∧ y 2 = 0 ∧ y 3 = 0}) ∧
  S ∩ Metric.sphere 0 1 = Subtype.val '' K.carrier ∧
  Surface.IsOfType S g 1 0

/-- The slice genus of a knot `K` in the three-sphere: the least genus of a slice surface of `K`,
that is, of a compact connected orientable smooth surface in the closed unit ball of `ℝ⁴` that is
properly embedded and has boundary `K`.

See more: beke-hayden-tour-dimension-four p.19
Convention: the value is `0` if a knot had no slice surface; surfaces are orientable and carry no chosen orientation, as a connected surface with one boundary circle induces both orientations of the knot. -/
noncomputable def sliceGenus
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) : ℕ :=
  sInf {g | ∃ S, IsSliceSurface K S g}

end Knot
