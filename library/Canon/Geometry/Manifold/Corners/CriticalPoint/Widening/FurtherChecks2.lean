import Canon.Geometry.Manifold.Corners.CriticalPoint

open scoped Manifold ContDiff

local notation "𝓠" m:max => modelWithCornersEuclideanQuadrant m

namespace ChartedSpace.JanichStructure

variable {m n : ℕ} {X Y : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanQuadrant m) X]
  [TopologicalSpace Y] [ChartedSpace (EuclideanQuadrant m) Y]

/-- A space that bears an `⟨n⟩`-manifold structure satisfies Mathlib's
`IsManifold (𝓠 m) ∞ X`; this is not `ManifoldWithCorners`: the field
`ChartedSpace.JanichStructure.isManifold` of the structure, of type `IsManifold (𝓠 m) ∞ X`. -/
theorem isManifold_of_nonempty (h : Nonempty (JanichStructure (m := m) X n)) :
    IsManifold (𝓠 m) ∞ X :=
  h.elim fun S => S.isManifold

end ChartedSpace.JanichStructure
