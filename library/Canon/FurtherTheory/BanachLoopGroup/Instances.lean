/-
The topology and the charts of the loop group.
-/
import Canon.FurtherTheory.BanachLoopGroup

/-!
# The topology and the charts of the loop group

The loops of class `H^s` in a compact Lie group have the topology and the charts of the Banach Lie
group `FurtherTheory.BanachLoopGroup`.
-/

open LieGroup
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] [CompactSpace G]
  [T2Space G] {s : ℝ} [Fact (1 / 2 < s)]

/-- The topology of the Banach Lie group of loops. -/
instance instTopologicalSpaceSobolevLoop : TopologicalSpace (SobolevLoop E G s) :=
  (BanachLoopGroup E G s).topologicalSpace

/-- The charts of the Banach Lie group of loops. -/
instance instChartedSpaceSobolevLoop : ChartedSpace (LoopAlgebra E s) (SobolevLoop E G s) :=
  (BanachLoopGroup E G s).chartedSpace

end FurtherTheory
