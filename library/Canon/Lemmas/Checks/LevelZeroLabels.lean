/-
The labels of sl(N) at level 0.
-/
import Canon.TopologicalTheories.ConformalBlocks.Labels

/-!
# The labels of `sl(N)` at level `0`

A label of level `K` is a dominant weight whose coordinates add up to at most `K`.  So at level
`0` the only label is the trivial one, for every `N`.

## Main results

* `Checks.LevelZeroLabels.eq_one`: at level `0` a label is the trivial label.
* `Checks.LevelZeroLabels.natCard_levelLabel`: at level `0` there is one label.
-/

open FarTopology.ConformalBlocks ModularFunctor

namespace Checks.LevelZeroLabels

variable {N : ℕ} {hN : 2 ≤ N}

/-- At level `0` a label is the trivial label, the weight `0`. -/
theorem eq_one (a : LevelLabel hN 0) : a = LabelSet.one :=
  Subtype.ext (funext fun i => ((Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
    a.nonneg_and_sum_le.1 j).1 (a.nonneg_and_sum_le.2.antisymm
      (Finset.sum_nonneg fun j _ => a.nonneg_and_sum_le.1 j)) i (Finset.mem_univ i)))

/-- At level `0` there is exactly one label. -/
theorem natCard_levelLabel : Nat.card (LevelLabel hN 0) = 1 :=
  Nat.card_eq_one_iff_exists.2 ⟨LabelSet.one, eq_one⟩

end Checks.LevelZeroLabels
