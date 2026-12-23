import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real

open Manifold

namespace Aliases.SpaceB

/-- At the corner point `0` of the quadrant `ℝ₊ⁿ`, Mathlib's tangent space for the model with
corners `modelWithCornersEuclideanQuadrant n` has real dimension `n`, the dimension of
`T_0 ℝⁿ = ℝⁿ`.
Catalogue: qt-def-tangent-space. -/
theorem finrank_tangentSpace_quadrant_zero (n : ℕ) :
    Module.finrank ℝ (TangentSpace (modelWithCornersEuclideanQuadrant n)
      (0 : EuclideanQuadrant n)) = n :=
  finrank_euclideanSpace_fin

/-- At every point `p` of the quadrant `ℝ₊ⁿ`, on the boundary or not, Mathlib's tangent space for
the model with corners `modelWithCornersEuclideanQuadrant n` has real dimension `n`.
Catalogue: qt-def-tangent-space. -/
theorem finrank_tangentSpace_quadrant (n : ℕ) (p : EuclideanQuadrant n) :
    Module.finrank ℝ (TangentSpace (modelWithCornersEuclideanQuadrant n) p) = n :=
  finrank_euclideanSpace_fin

/-- The case `n = 2`: at the origin of the quadrant `ℝ₊²`, the tangent space is a
real plane, of dimension `2`, not `0` and not `1`.
Catalogue: qt-def-tangent-space. -/
example :
    Module.finrank ℝ (TangentSpace (modelWithCornersEuclideanQuadrant 2)
      (0 : EuclideanQuadrant 2)) = 2 :=
  finrank_tangentSpace_quadrant_zero 2

end Aliases.SpaceB
