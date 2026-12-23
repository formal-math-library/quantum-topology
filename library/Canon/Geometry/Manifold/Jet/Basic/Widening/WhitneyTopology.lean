import Canon.Geometry.Manifold.Jet.Basic
import Mathlib.Geometry.Manifold.Instances.Icc

open Set TopologicalSpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace JetBasicWidening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The order `0 < 1` of `ℝ`, which gives `[0, 1]` its structure of a manifold with boundary.

Catalogue: qt-def-whitney-topology. -/
local instance factZeroLtOne : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩

/-- The dropped assumption fails: the interval `[0, 1]` with the model `𝓡∂ 1` is not a manifold
without boundary (its boundary is `{0, 1}`).
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §1.1, pp. 4, 7.
Catalogue: qt-def-whitney-topology. -/
theorem not_boundarylessManifold_Icc : ¬ BoundarylessManifold (𝓡∂ 1) (Icc (0 : ℝ) 1) := by
  intro h
  have h0 := ModelWithCorners.Boundaryless.boundary_eq_empty (I := 𝓡∂ 1) (M := Icc (0 : ℝ) 1)
  rw [boundary_Icc] at h0
  exact (insert_nonempty _ _).ne_empty h0

end JetBasicWidening
