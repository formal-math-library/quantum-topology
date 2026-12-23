/-
The four-ball genus of a knot of the three-sphere.
-/
import Canon.Knot.Slice

/-!
# The four-ball genus

The three-sphere is the boundary of the closed unit ball `B⁴` of `ℝ⁴`.  A knot of the
three-sphere bounds compact connected orientable smooth surfaces that are properly embedded in
the ball.  The least genus of such a surface is called the slice genus or the smooth four-ball
genus of the knot.

## Main definitions

* `Knot.IsSurfaceInBall K S g`: the subset `S` of `ℝ⁴` is a compact connected orientable surface
  of genus `g`, smoothly and properly embedded in the ball, with boundary the knot `K`.
* `Knot.fourBallGenus K`: the smooth four-ball genus of `K`.
-/

open scoped Manifold ContDiff

namespace Knot

/-- The subset `S` of `ℝ⁴` is a compact connected orientable surface of genus `g` that is
smoothly and properly embedded in the closed unit ball `B⁴` with boundary the knot `K` of the
unit sphere.  There are three conditions.

* Every point of `S` has a chart of `ℝ⁴` adapted to the ball and to `S`: a diffeomorphism `φ`
  between open subsets of `ℝ⁴` that carries the part of `B⁴` in its domain onto the part of the
  half-space `y₀ ≥ 0` in its range, and the part of `S` in its domain onto the part of the
  half-plane `y₀ ≥ 0`, `y₂ = y₃ = 0` in its range.
* The points of `S` on the unit sphere are the points of `K`.
* `S` is a compact connected orientable surface of genus `g` with one boundary circle and no
  puncture. -/
def IsSurfaceInBall (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (S : Set (EuclideanSpace ℝ (Fin 4))) (g : ℕ) : Prop :=
  (∀ p ∈ S, ∃ φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)),
      p ∈ φ.source ∧ ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
      φ '' (φ.source ∩ Metric.closedBall 0 1) = φ.target ∩ {y | 0 ≤ y 0} ∧
      φ '' (φ.source ∩ S) = φ.target ∩ {y | 0 ≤ y 0 ∧ y 2 = 0 ∧ y 3 = 0}) ∧
  S ∩ Metric.sphere 0 1 = Subtype.val '' K.carrier ∧
  Surface.IsOfType S g 1 0

/-- The smooth four-ball genus `g*(K)` of a knot `K` of the three-sphere, the boundary of the
closed unit ball `B⁴` of `ℝ⁴`: the least genus `g` of a compact connected oriented surface that
is smoothly and properly embedded in `B⁴` with boundary `K`.  This number is the slice genus of
`K`.

See more: standard textbooks
See more: beke-hayden-tour-dimension-four p.19
Convention: the least genus is an infimum of natural numbers, `0` if a knot had no such surface, a case the source excludes; the surfaces are orientable with no chosen orientation, as a connected surface with one boundary circle induces both orientations of the knot; embedded is read with adapted charts. -/
noncomputable def fourBallGenus
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) : ℕ :=
  sInf {g | ∃ S, IsSurfaceInBall K S g}

end Knot
