import Canon.Geometry.Manifold.Bordism.NormalSide.Pointwise
import Canon.Geometry.Manifold.Bordism.NormalSide.Injective

noncomputable section

namespace NormalSide

open Set Topology Filter
open scoped Manifold ContDiff

local notation "𝓑" n:max => ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)

variable {n : ℕ} {M Y : Type*} [TopologicalSpace M]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) M]
  [IsManifold (𝓑 n) ∞ M] [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y]
  [IsManifold (𝓡 n) ∞ Y]

/-- Along a smooth embedding, at every point some positive normal exists, for any
orientations. -/
theorem positiveNormalExists : PositiveNormalExists n M Y :=
  positiveNormalExists_of mfderivInjective

/-- Along a smooth embedding, at a point landing on the boundary some positive normal points
outward or inward, for any orientations. -/
theorem normalExists : NormalExists n M Y :=
  normalExists_of positiveNormalExists

/-- The in-boundary lemma, with only the sixth proposition left open. -/
theorem lemmaIn_of_outLocallyConstant (h6 : OutLocallyConstant n M Y) : LemmaIn n M Y :=
  lemmaIn_of_open mfderivInjective h6

/-- Both characterisations, with only the sixth proposition left open. -/
theorem boundaryIff_of_outLocallyConstant (h6 : OutLocallyConstant n M Y) :
    InBoundaryIff n M Y ∧ OutBoundaryIff n M Y :=
  boundaryIff_of_open mfderivInjective h6

end NormalSide
