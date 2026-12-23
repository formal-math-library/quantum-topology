import Canon.Topology.ManifoldGraph.SingleChartOrientation
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

open Set
open scoped Manifold ContDiff

namespace OpenInterval

/-- The open interval `(a, b)` as an open subset of `ℝ`. Empty if `b ≤ a`.
See more: none (infrastructure; Mathlib's `Set.Ioo` and `isOpen_Ioo`).
Catalogue: infrastructure. -/
def opens (a b : ℝ) : TopologicalSpace.Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩

/-- The open interval `(a, b)`, as the subtype of the set `Set.Ioo a b`, is charted on `ℝ` by
one chart, the inclusion: Mathlib's charted structure of the open subset `opens a b` of `ℝ`.
See more: przytycki-sikora, §2
Catalogue: infrastructure. -/
noncomputable instance chartedSpace (a b : ℝ) : ChartedSpace ℝ (Ioo a b) :=
  (inferInstance : ChartedSpace ℝ (opens a b))

/-- The open interval `(a, b)` is a `Cⁿ` manifold without boundary modelled on `ℝ`, for every
`n` (in particular smooth and analytic): Mathlib's manifold structure of an open subset of `ℝ`.
See more: as for `OpenInterval.chartedSpace`.
Catalogue: infrastructure. -/
instance isManifold (a b : ℝ) (n : WithTop ℕ∞) : IsManifold 𝓘(ℝ, ℝ) n (Ioo a b) :=
  (inferInstance : IsManifold 𝓘(ℝ, ℝ) n (opens a b))

/-- The positive orientation of the real line: the orientation of the basis `{1}`, indexed by
`Fin (finrank ℝ ℝ)` as `ManifoldOrientation` requires.
See more: none (the standard orientation of `ℝ`).
Catalogue: infrastructure. -/
noncomputable def realOrientation : Orientation ℝ ℝ (Fin (Module.finrank ℝ ℝ)) :=
  Orientation.reindex ℝ ℝ (finCongr (Module.finrank_self ℝ)).symm
    (Module.Basis.singleton (Fin 1) ℝ).orientation

/-- The orientation of the open interval `(a, b)` in the direction of increasing parameter: at
every point the positive orientation `realOrientation` of `ℝ`, read in the inclusion chart.
See more: none
Catalogue: infrastructure. -/
noncomputable def orientation (a b : ℝ) : ManifoldOrientation 𝓘(ℝ, ℝ) (Ioo a b) :=
  ManifoldOrientation.ofSingleChart (fun _ _ ↦ rfl) realOrientation

end OpenInterval

/-- An open thickening of a surface is 3-dimensional: if the model space `E` of a surface has
dimension `2`, the model space `E × ℝ` of its open thickening `F × (a, b)` has dimension `3`.
This is the dimension hypothesis of `Canon.Skein.IsOrientedBallChart` for open thickenings (the
closed thickening `F × [a, b]`, modelled on `E × ℝ¹`, has `fact_finrank_thickening` in
`Canon.Topology.Knot.ColoredJones.KauffmanBracket`).
See more: none (infrastructure, linear algebra).
Catalogue: infrastructure. -/
instance fact_finrank_openThickening {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 2)] :
    Fact (Module.finrank ℝ (E × ℝ) = 3) :=
  ⟨by simp only [Module.finrank_prod, Module.finrank_self,
    (Fact.out : Module.finrank ℝ E = 2), Nat.reduceAdd]⟩
