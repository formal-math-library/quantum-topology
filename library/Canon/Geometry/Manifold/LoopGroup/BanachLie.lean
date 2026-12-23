/-
The Banach Lie group of Sobolev loops.
-/
import Canon.Geometry.Manifold.LoopGroup.SobolevLoop
import Canon.Lemmas.Geometry.Manifold.LoopGroup.IntrinsicManifold

/-!
# The Banach Lie group of Sobolev loops

The loops of class `H^s`, `s > 1/2`, in a compact Lie group are a Banach Lie group with model
space the loop algebra.  The smooth structure is the one for which a map into the loops is smooth
exactly when all its composites with smooth functions on the group are
(`LieGroup.SobolevLoop.contMDiff_iff_forall_comp`), which determines it.

## Main results

* the instances `LieGroup` and `IsManifold` of `LieGroup.SobolevLoop`.
* `LieGroup.SobolevLoop.contMDiff_iff_forall_comp`: the universal property.
-/

open SobolevCircle
open scoped Manifold ContDiff

noncomputable section

namespace LieGroup

section Connections

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {s : ℝ}

instance instNormedAddCommGroupLoopAlgebra : NormedAddCommGroup (LoopAlgebra E s) :=
  inferInstance

instance instNormedSpaceLoopAlgebra : NormedSpace ℝ (LoopAlgebra E s) :=
  inferInstance

instance instTopologicalSpaceLoopAlgebra : TopologicalSpace (LoopAlgebra E s) :=
  inferInstance

instance instChartedSpaceLoopAlgebraSelf : ChartedSpace (LoopAlgebra E s) (LoopAlgebra E s) :=
  chartedSpaceSelf _

instance instNormedAddCommGroupLoopConnection : NormedAddCommGroup (LoopConnection E s) :=
  inferInstance

instance instNormedSpaceLoopConnection : NormedSpace ℝ (LoopConnection E s) :=
  inferInstance

instance instTopologicalSpaceLoopConnection : TopologicalSpace (LoopConnection E s) :=
  inferInstance

instance instChartedSpaceLoopConnectionSelf :
    ChartedSpace (LoopConnection E s) (LoopConnection E s) :=
  chartedSpaceSelf _

end Connections

end LieGroup

namespace LieGroup.SobolevLoop

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [CompactSpace G] [T2Space G] {s : ℝ} [hs : Fact (1 / 2 < s)]

instance : TopologicalSpace (SobolevLoop E G s) :=
  exists_banachLieStructure.choose

instance : ChartedSpace (LoopAlgebra E s) (SobolevLoop E G s) :=
  exists_banachLieStructure.choose_spec.choose

instance : IsManifold 𝓘(ℝ, LoopAlgebra E s) ∞ (SobolevLoop E G s) :=
  exists_banachLieStructure.choose_spec.choose_spec.1

instance : LieGroup 𝓘(ℝ, LoopAlgebra E s) ∞ (SobolevLoop E G s) :=
  exists_banachLieStructure.choose_spec.choose_spec.2.1

/-- A map into the loops is smooth exactly when its composites with smooth functions are. -/
theorem contMDiff_iff_forall_comp {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {N : Type}
    [TopologicalSpace N] [ChartedSpace P N] {φ : N → SobolevLoop E G s} :
    ContMDiff 𝓘(ℝ, P) 𝓘(ℝ, LoopAlgebra E s) ∞ φ ↔
      ∀ (n : ℕ) (f : G → Fin n → ℝ) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Fin n → ℝ) ∞ f),
        ContMDiff 𝓘(ℝ, P) 𝓘(ℝ, Vec (Fin n → ℝ) s) ∞ fun p => (φ p).comp f hf :=
  exists_banachLieStructure.choose_spec.choose_spec.2.2 P inferInstance inferInstance N inferInstance
    inferInstance φ

end LieGroup.SobolevLoop
