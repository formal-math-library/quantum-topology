/-
The number `z_μ` of a partition and the centralisers in the symmetric groups.
-/
import Canon.SymmetricFunction.Character
import Mathlib.GroupTheory.Perm.Centralizer

/-!
# The number `z_μ` and centralisers

`SymmetricFunction.cycleTypeCentralizer μ` is the product `∏ j ^ m_j m_j !`.  Here it is shown to
be the number of permutations that commute with a given one of cycle type `μ`, and the quotient of
`n !` by the size of the conjugacy class `C_μ`.

## Main results

* `Checks.CentralizerOrder.natCard_centralizer`
* `Checks.CentralizerOrder.natCard_isConj_mul`
-/

open Equiv Nat SymmetricFunction

namespace Checks.CentralizerOrder

variable {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α) {μ : ℕ →₀ ℕ}

/-- A permutation with `μ m` cycles of length `m + 1`, fixed points being cycles of length one,
commutes with exactly `z_μ` permutations. -/
theorem natCard_centralizer (hμ : ∀ m, μ m = σ.partition.parts.count (m + 1)) :
    Nat.card (Subgroup.centralizer {σ}) = cycleTypeCentralizer μ := by
  have h1 : σ.partition.parts.count 1 = Fintype.card α - σ.cycleType.sum := by
    rw [Perm.parts_partition, Multiset.count_add, Multiset.count_replicate_self,
      Multiset.count_eq_zero.2 fun h => (Perm.one_lt_of_mem_cycleType h).ne rfl, zero_add,
      Perm.sum_cycleType]
  have h2 (k : ℕ) (hk : k ≠ 1) : σ.partition.parts.count k = σ.cycleType.count k := by
    rw [Perm.parts_partition, Multiset.count_add, Multiset.count_replicate, if_neg hk.symm,
      add_zero]
  have hsupp : μ.support.map (addRightEmbedding 1) = σ.partition.parts.toFinset := by
    ext k
    rw [Multiset.mem_toFinset, Finset.mem_map]
    constructor
    · rintro ⟨m, hm, rfl⟩
      rw [Finsupp.mem_support_iff, hμ] at hm
      exact Multiset.count_ne_zero.1 hm
    · intro hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (σ.partition.parts_pos hk)
      exact ⟨m, by rw [Finsupp.mem_support_iff, hμ]; exact Multiset.count_ne_zero.2 hk, rfl⟩
  have hz : cycleTypeCentralizer μ = σ.partition.parts.prod *
      ∏ k ∈ σ.partition.parts.toFinset, (σ.partition.parts.count k)! := by
    rw [Finset.prod_multiset_count, ← Finset.prod_mul_distrib, ← hsupp, Finset.prod_map]
    exact Finset.prod_congr rfl fun m _ => by rw [hμ]; rfl
  have h3 : 1 ∉ σ.cycleType.toFinset := fun h =>
    (Perm.one_lt_of_mem_cycleType (Multiset.mem_toFinset.1 h)).ne rfl
  have h4 : σ.partition.parts.toFinset ⊆ insert 1 σ.cycleType.toFinset := by
    intro k hk
    rw [Finset.mem_insert, Multiset.mem_toFinset, or_iff_not_imp_left]
    intro hk1
    rw [Multiset.mem_toFinset, ← Multiset.count_ne_zero, h2 k hk1] at hk
    exact Multiset.count_ne_zero.1 hk
  rw [hz, Perm.nat_card_centralizer, Finset.prod_subset h4 fun k _ hk => by
      rw [Multiset.count_eq_zero.2 fun h => hk (Multiset.mem_toFinset.2 h), factorial_zero],
    Finset.prod_insert h3, h1, Perm.parts_partition, Multiset.prod_add, Multiset.prod_replicate,
    one_pow, mul_one]
  rw [mul_comm (_ !) σ.cycleType.prod, mul_assoc]
  congr 2
  exact Finset.prod_congr rfl fun k hk => by
    rw [← Perm.parts_partition, h2 k fun h => h3 (h ▸ hk)]

/-- The conjugacy class of such a permutation has `n ! / z_μ` elements. -/
theorem natCard_isConj_mul (hμ : ∀ m, μ m = σ.partition.parts.count (m + 1)) :
    Nat.card {τ : Perm α | IsConj σ τ} * cycleTypeCentralizer μ = (Fintype.card α)! := by
  rw [← natCard_centralizer σ hμ, Perm.nat_card_centralizer, Perm.card_isConj_mul_eq]

end Checks.CentralizerOrder
