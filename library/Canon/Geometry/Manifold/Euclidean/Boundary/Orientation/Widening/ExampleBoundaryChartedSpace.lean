import Canon.Geometry.Manifold.Euclidean.Boundary.Orientation

namespace Manifold.ExampleBoundaryChartedSpace

open scoped Manifold ContDiff

/-- `∂[0, 1]`, for the charts of Mathlib, consists of the two end points: the non-interior
points of the source. -/
theorem icc_boundary_eq :
    (𝓡∂ 1).boundary (Set.Icc (0 : ℝ) 1) = {⊥, ⊤} :=
  boundary_Icc

end Manifold.ExampleBoundaryChartedSpace
