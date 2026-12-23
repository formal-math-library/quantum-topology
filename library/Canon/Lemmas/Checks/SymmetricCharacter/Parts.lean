/-
The cycle weight of a permutation by the partition of its cycle lengths.
-/
import Canon.Lemmas.Perm.CycleWeight
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Cycle weights and partitions

## Main results

* `Checks.SymmetricCharacter.cycleWeight_eq_prod_parts`: the cycle weight of a permutation is the
  product over the parts of the partition of its cycle lengths.
-/

open Equiv Finset Function InvariantTheory

namespace Checks.SymmetricCharacter

variable {A α : Type*} [CommMonoid A] [Fintype α] [DecidableEq α]

/-- The minimal period of a moved point is the length of its cycle. -/
theorem minimalPeriod_eq_card_support_cycleOf {σ : Perm α} {x : α} (hx : σ x ≠ x) :
    minimalPeriod σ x = (σ.cycleOf x).support.card := by
  have hc := Perm.isCycle_cycleOf σ hx
  rw [← hc.orderOf]
  refine Nat.dvd_antisymm ?_ (orderOf_dvd_of_pow_eq_one ?_)
  · rw [← isPeriodicPt_iff_minimalPeriod_dvd, IsPeriodicPt, IsFixedPt, ← Perm.coe_pow,
      ← Perm.cycleOf_pow_apply_self, pow_orderOf_eq_one, Perm.one_apply]
  · refine hc.pow_eq_one_iff.2 ⟨x, by rwa [Perm.cycleOf_apply_self], ?_⟩
    rw [Perm.cycleOf_pow_apply_self, Perm.coe_pow]
    exact iterate_minimalPeriod

/-- The weight of a permutation as a product over the partition of its cycle lengths. -/
theorem cycleWeight_eq_prod_parts (p : ℕ → A) (σ : Perm α) :
    σ.cycleWeight p = (σ.partition.parts.map p).prod := by
  let C : Cycles σ → Perm α :=
    Quotient.lift σ.cycleOf fun x y h => (show σ.SameCycle x y from h).cycleOf_eq
  have hC (x : α) : C ⟦x⟧ = 1 ↔ σ x = x := Perm.cycleOf_eq_one_iff σ
  rw [Perm.parts_partition, Multiset.map_add, Multiset.prod_add, Multiset.map_replicate,
    Multiset.prod_replicate, Perm.cycleType_def, Multiset.map_map, Perm.cycleWeight, permTrace,
    ← prod_filter_mul_prod_filter_not univ fun q => C q ≠ 1]
  congr 1
  · refine prod_bij (fun q _ => C q) (fun q => ?_) (fun q hq r => ?_) (fun c hc => ?_) fun q => ?_
    · induction q using Quotient.inductionOn with | h x => ?_
      rw [mem_filter_univ, ne_eq, hC]
      exact fun hx => Perm.cycleOf_mem_cycleFactorsFinset_iff.2 (Perm.mem_support.2 hx)
    · induction q using Quotient.inductionOn with | h x => ?_
      induction r using Quotient.inductionOn with | h y => ?_
      rw [mem_filter_univ, ne_eq, hC] at hq ⊢
      exact fun hy h => Quotient.sound
        ((Perm.sameCycle_iff_cycleOf_eq_of_mem_support (Perm.mem_support.2 hq)
          (Perm.mem_support.2 hy)).2 h)
    · obtain ⟨x, hx⟩ := (Perm.mem_cycleFactorsFinset_iff.1 hc).1.nonempty_support
      refine ⟨⟦x⟧, ?_, (Perm.cycle_is_cycleOf hx hc).symm⟩
      rw [mem_filter_univ, ne_eq, hC]
      exact Perm.mem_support.1 (Perm.mem_cycleFactorsFinset_support_le hc hx)
    · induction q using Quotient.inductionOn with | h x => ?_
      rw [mem_filter_univ, ne_eq, hC]
      intro hx
      change cycleTrace _ σ _ x = p (σ.cycleOf x).support.card
      rw [cycleTrace, Perm.orbitProd_ofAdd_one, toAdd_ofAdd,
        minimalPeriod_eq_card_support_cycleOf hx]
  · rw [← card_compl, ← prod_const]
    refine (prod_bij (fun x _ => ⟦x⟧) (fun x hx => ?_) (fun x hx y _ h => ?_) (fun q => ?_)
      fun x hx => ?_).symm
    · rw [mem_compl, Perm.notMem_support] at hx
      rw [mem_filter_univ, not_not, hC, hx]
    · rw [mem_compl, Perm.notMem_support] at hx
      exact (Quotient.exact h : σ.SameCycle x y).eq_of_left hx
    · induction q using Quotient.inductionOn with | h x => ?_
      rw [mem_filter_univ, not_not, hC]
      exact fun hx => ⟨x, by rwa [mem_compl, Perm.notMem_support], rfl⟩
    · rw [mem_compl, Perm.notMem_support] at hx
      change p 1 = cycleTrace _ σ _ x
      rw [cycleTrace, Perm.orbitProd_ofAdd_one, toAdd_ofAdd,
        minimalPeriod_eq_one_iff_isFixedPt.2 hx]

end Checks.SymmetricCharacter
