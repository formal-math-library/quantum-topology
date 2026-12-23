import Canon.Geometry.Manifold.Euclidean.Boundary.Orientation.Chosen


open scoped Manifold ContDiff

namespace Manifold

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]

variable (n M) in
@[instance_reducible] noncomputable def boundaryChartedSpace :
    ChartedSpace (EuclideanSpace ℝ (Fin (n - 1))) ((𝓡∂ n).boundary M) :=
  BoundaryChart.boundaryChartedSpace n M

noncomputable def FormOrientation.boundaryOrientation [T2Space M] [SigmaCompactSpace M]
    (o : FormOrientation (𝓡∂ n) M n) :
    letI := boundaryChartedSpace n M
    haveI : IsManifold (𝓡 (n - 1)) ∞ ((𝓡∂ n).boundary M) := BoundaryChart.isManifold_boundary n M
    FormOrientation (𝓡 (n - 1)) ((𝓡∂ n).boundary M) (n - 1) :=
  InducedOrientation.boundaryOrientation o

noncomputable def toBoundaryHyperplane (m : ℕ) (z : EuclideanSpace ℝ (Fin m)) :
    boundaryHyperplane m :=
  ⟨WithLp.toLp 2 (Fin.cons 0 z), by simp [boundaryHyperplane]⟩

end Manifold
