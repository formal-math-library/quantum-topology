/-
The loop group as a Banach Lie group.
-/
import Canon.FurtherTheory.BanachLieGroup
import Canon.Geometry.Manifold.LoopGroup.BanachLie

/-!
# The loop group as a Banach Lie group

The loops of class `H^s`, `s > 1/2`, in a compact Lie group `G` are a group under pointwise
multiplication.  This group is a Banach Lie group `LG`, modelled on the space of functions of class
`H^s` with values in the Lie algebra, which is its Lie algebra.

## Main definitions

* `FurtherTheory.BanachLoopGroup`: the Banach Lie group of loops.
-/

open LieGroup
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory

/-- The **Banach Lie group `LG`** of a compact Lie group `G`: the loops of class `H^s` in `G` with
the pointwise product, modelled on the loop algebra.

See more: amm-lie-group-valued p.16
Convention: the loops and their product are those of `SobolevLoop`; the smooth structure, which the page does not spell out, is given by its smooth maps. -/
abbrev BanachLoopGroup (E G : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace G] [ChartedSpace E G] [Group G]
    [LieGroup 𝓘(ℝ, E) ∞ G] [CompactSpace G] [T2Space G] (s : ℝ) [Fact (1 / 2 < s)] :
    BanachLieGroup (LoopAlgebra E s) where
  carrier := SobolevLoop E G s

end FurtherTheory
