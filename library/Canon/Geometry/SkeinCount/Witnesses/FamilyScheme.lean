/-
Perturbation schemes made from a family of curves.
-/
import Canon.Geometry.SkeinCount.Witnesses.Arcs
import Canon.Lemmas.SkeinCount.StableMaps

/-!
# The scheme of a family of curves

## Main definition

* `SkeinsOnBranes.CurveFamily.scheme`: the scheme whose maps are selected from a family.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes.CurveFamily

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : RadialBraneFamily σ IM M} {A : B.RelativeClass}

/-- The scheme whose holomorphic maps are those that the parameter selects from the family. -/
@[reducible]
def scheme (D : CurveFamily B A) : PerturbationScheme B.toBraneFamily A where
  Point := D.Point
  curve := D.map
  isCurveAt := D.isCurveAt_map
  existsUnique := D.existsUnique_map
  hasCurveTopology := D.hasCurveTopology_map
  Param := D.Param
  pathConnected := D.pathConnected
  time := D.time
  continuous_time := D.continuous_time
  moduli l := D.point '' D.moduli l
  isCurveAt_time := D.isCurveAt_time_map

end SkeinsOnBranes.CurveFamily
