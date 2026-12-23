import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The tangent space of a manifold with corners

A manifold with corners of dimension `n` has charts in the quadrant `ℝⁿ₊ = [0, ∞)ⁿ`.  Its tangent
space at a point `p`, also when `p` lies on the boundary or at a corner, is the tangent space of
`ℝⁿ` at the image of `p` under a chart, carried back to `p` by the differential of the chart.

## Main definition

* `Manifold.CornerTangentSpace n p`: the tangent space at `p` of a space with charts in the
  quadrant of dimension `n`.
-/

/-- The tangent space `T_p M` at a point `p` of a manifold with corners `M` of dimension `n`, that
is, of a space with charts in the quadrant `ℝⁿ₊ = [0, ∞)ⁿ`.  It is the tangent space `ℝⁿ` of `ℝⁿ`
at the image of `p` under the chart at `p`, identified with `T_p M` through the differential of
that chart; so it is a vector space of dimension `n` at every point of `M`, whether `p` is an
interior point, a boundary point or a corner.  This is Mathlib's `TangentSpace` for the model
with corners of the quadrant.

See more: lauda-pfeiffer-open-closed-strings p.17
Convention: `M` is any space with charts in the quadrant; that the charts are compatible is not needed to form the space, and the identification with `ℝⁿ` is that of the chart at `p` which Mathlib prefers. -/
abbrev Manifold.CornerTangentSpace (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanQuadrant n) M] (p : M) : Type :=
  TangentSpace (modelWithCornersEuclideanQuadrant n) p
