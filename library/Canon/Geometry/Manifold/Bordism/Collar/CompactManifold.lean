import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

open Set Topology Manifold TopologicalSpace
open scoped ContDiff

noncomputable section

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]

def IsCompactManifold : Prop := IsManifold I ∞ M ∧ CompactSpace M ∧ T2Space M

def IsClosedManifold : Prop := IsCompactManifold I M ∧ I.boundary M = ∅
