/-
Balanced self plumbings under moves which keep the signed self counts.
-/
import Canon.Lemmas.DiscEmbedding.Grope.FingerCommute.Step.SelfCount
import Canon.Lemmas.DiscEmbedding.Grope.Storey

/-!
# Balanced self plumbings

A single disc has balanced self plumbings exactly when its signed number of self pairs vanishes.

## Main results

* `DiscEmbedding.PlumbedDiscs.isBalancedSelf_iff_selfCount`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding.PlumbedDiscs

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*}

/-- Balanced is self plumbings only with signed counts zero. -/
theorem isBalancedSelf_iff_selfCount (D : PlumbedDiscs J M ι) :
    D.IsBalancedSelf ↔ (∀ pq ∈ D.pairs, pq.1.1 = pq.2.1) ∧ ∀ i, D.selfCount i = 0 := by
  classical
  refine and_congr_right fun hself => forall_congr' fun i => ?_
  have h : ∀ b, {pq ∈ (D.pairs : Set ((ι × ℂ) × (ι × ℂ))) | pq.1.1 = i ∧ D.sign pq = b}.ncard =
      (D.pairs.filter fun pq => pq.1.1 = i ∧ D.sign pq = b).card := fun b => by
    rw [← Set.ncard_coe_finset, Finset.coe_filter]
    rfl
  have hsum : D.selfCount i =
      ((D.pairs.filter fun pq => pq.1.1 = i ∧ D.sign pq = true).card : ℤ) -
        (D.pairs.filter fun pq => pq.1.1 = i ∧ D.sign pq = false).card := by
    rw [Finset.card_filter, Finset.card_filter, Nat.cast_sum, Nat.cast_sum, selfCount,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [← hself z hz]
    cases D.sign z <;> by_cases hi : z.1.1 = i <;> simp [hi]
  rw [h, h, hsum, sub_eq_zero, Nat.cast_inj]

/-- A single disc whose signed count is kept stays balanced. -/
theorem IsBalancedSelf.of_selfCount_eq [Subsingleton ι] {D D' : PlumbedDiscs J M ι}
    (hD : D.IsBalancedSelf) (h : ∀ i, D'.selfCount i = D.selfCount i) : D'.IsBalancedSelf :=
  D'.isBalancedSelf_iff_selfCount.2 ⟨fun _ _ => Subsingleton.elim _ _,
    fun i => (h i).trans ((D.isBalancedSelf_iff_selfCount.1 hD).2 i)⟩

end DiscEmbedding.PlumbedDiscs
