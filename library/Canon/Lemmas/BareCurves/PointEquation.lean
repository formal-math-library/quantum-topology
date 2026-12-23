/-
The equation of a holomorphic curve at one point, and charts that lie along the boundary.
-/
import Canon.Geometry.Manifold.RiemannSurface.Bordered

/-!
# The equation at a point

The regularity of holomorphic curves is a local statement.  The theory of strips uses coordinates
`(s, t)` of a half plane `0 ≤ s` whose edge `s = 0` is on the boundary; on a surface the point
`(s, t)` has the complex coordinate `i (s + i t)`.

## Main definitions

* `BareCurves.IsHolomorphicAt v J p`: the map `v` is holomorphic at `p`.
* `BareCurves.edgePoint c`, `BareCurves.edgeDomain c`: a chart of a surface, in the coordinates
  `(s, t)`.
-/

open EuclideanHalfSpace Manifold
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- The map `v` of a surface is smooth at `p` and **holomorphic** there: `dv ∘ i = J p ∘ dv`. -/
def IsHolomorphicAt (v : S → X)
    (J : S → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (p : S) : Prop :=
  ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E) ∞ v p ∧
    mfderiv (𝓡∂ 2) 𝓘(ℝ, E) v p (EuclideanSpace.single 0 (1 : ℝ)) =
      J p (v p) (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) v p (EuclideanSpace.single 1 (1 : ℝ)))

/-- **The point of a surface** with the coordinate `i (s + i t)` in the chart `c`, for `0 ≤ s`. -/
def edgePoint (c : OpenPartialHomeomorph S (EuclideanHalfSpace 2)) (z : ℝ × ℝ) : S :=
  c.symm (ofComplex ⟨-z.2, z.1⟩)

/-- The pairs `(s, t)` with `0 ≤ s` that are coordinates of points in the chart `c`. -/
def edgeDomain (c : OpenPartialHomeomorph S (EuclideanHalfSpace 2)) : Set (ℝ × ℝ) :=
  {z | 0 ≤ z.1 ∧ ofComplex ⟨-z.2, z.1⟩ ∈ c.target}

end BareCurves
