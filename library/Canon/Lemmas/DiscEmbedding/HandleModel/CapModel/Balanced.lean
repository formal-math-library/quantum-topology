/-
The senses of the kinks of a balanced disc.
-/
import Canon.Lemmas.DiscEmbedding.Grope.Storey
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.RowPlumbing

/-!
# The senses of the kinks of a balanced disc

The self pairs of one disc, numbered, with their kinks read with a common reflection: in a
balanced disc as many turn either way.

## Main results

* `DiscEmbedding.PlumbedDiscs.exists_numbering`: the numbering, with senses of sum zero.
-/

open Set
open scoped Manifold

noncomputable section

namespace DiscEmbedding.PlumbedDiscs

open CapModel

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*}

/-- **The numbering of the pairs of a balanced disc**, with senses of sum zero. -/
theorem exists_numbering (D : PlumbedDiscs J M ι) (hD : D.IsBalancedSelf) (i : ι) :
    ∃ (N : ℕ) (q : Fin N ≃ {pq // pq ∈ D.pairs ∧ pq.1.1 = i}),
      ∀ r : Bool, ∑ j, rowSense (D.sign (q j).1) r = 0 := by
  classical
  have : Finite {pq // pq ∈ D.pairs ∧ pq.1.1 = i} :=
    (D.pairs.finite_toSet.subset fun _ hp => hp.1).to_subtype
  have := Fintype.ofFinite {pq // pq ∈ D.pairs ∧ pq.1.1 = i}
  refine ⟨_, (Fintype.equivFin _).symm, fun r => ?_⟩
  rw [Equiv.sum_comp (Fintype.equivFin _).symm fun k : {pq // pq ∈ D.pairs ∧ pq.1.1 = i} =>
      rowSense (D.sign k.1) r,
    ← Finset.sum_subtype (D.pairs.filter fun pq => pq.1.1 = i)
      (fun pq => Finset.mem_filter) fun pq => rowSense (D.sign pq) r]
  have hcard : ∀ b, {pq ∈ (D.pairs : Set ((ι × ℂ) × (ι × ℂ))) | pq.1.1 = i ∧ D.sign pq = b}.ncard =
      ((D.pairs.filter fun pq => pq.1.1 = i).filter fun pq => D.sign pq = b).card := fun b => by
    rw [Finset.filter_filter, ← Set.ncard_coe_finset, Finset.coe_filter]
    rfl
  have h := hD.2 i
  rw [hcard, hcard] at h
  set S := D.pairs.filter fun pq => pq.1.1 = i
  have hval : ∀ pq, rowSense (D.sign pq) r =
      rowSense true r * ((if D.sign pq = true then 1 else 0) - (if D.sign pq = false then 1 else 0)) :=
    fun pq => by cases D.sign pq <;> cases r <;> simp [rowSense]
  rw [Finset.sum_congr rfl fun pq _ => hval pq, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_boole, Finset.sum_boole, h, sub_self, mul_zero]

end DiscEmbedding.PlumbedDiscs
