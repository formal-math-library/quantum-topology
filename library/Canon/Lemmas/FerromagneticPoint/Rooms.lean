/-
Rooms between told spins.
-/
import Canon.Lemmas.FerromagneticPoint.ToldColumn

/-!
# Rooms between told spins

The told spins cut a network into rooms.  The likelihood is the product of the likelihoods for the
single rooms, and bonds between told spins hardly matter.

## Main results

* `ComparisonTheorems.RandomBond.toldWeight_iUnion`: the likelihoods of all rooms are multiplied.
* `ComparisonTheorems.RandomBond.pow_mul_toldWeight_le`: bonds between told spins.
-/

open Finset
open scoped Classical Function

namespace ComparisonTheorems.RandomBond

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] {ends : E → V × V} {p : E → ℝ}
  {K : Set V} {S : Set E}

/-- **Many rooms.** The likelihoods are multiplied. -/
theorem toldWeight_iUnion {ι : Type*} [Fintype ι] {S : ι → Set E} (hS : Pairwise (Disjoint on S))
    (hK : ∀ i j, i ≠ j → touched ends (S i) ∩ touched ends (S j) ⊆ K)
    (hp : ∀ e, 0 < p e ∧ p e < 1) (c : E → ZMod 2) :
    toldWeight ends (seen p (⋃ i, S i)) K c / toldWeight ends (seen p ∅) K 0 =
      ∏ i, toldWeight ends (seen p (S i)) K c / toldWeight ends (seen p ∅) K 0 := by
  have h₀ : ∀ c, toldWeight ends (seen p ∅) K c = toldWeight ends (seen p ∅) K 0 := fun c =>
    dependsOn_toldWeight ∅ K fun e he => he.elim
  have h₁ : toldWeight ends (seen p ∅) K 0 ≠ 0 := (toldWeight_pos (seen_mem hp ∅) 0).ne'
  have key : ∀ s : Finset ι, toldWeight ends (seen p (⋃ i ∈ s, S i)) K c /
      toldWeight ends (seen p ∅) K 0 =
        ∏ i ∈ s, toldWeight ends (seen p (S i)) K c / toldWeight ends (seen p ∅) K 0 := fun s => by
    induction s using Finset.induction_on with
    | empty => simp [h₀ c, div_self h₁]
    | insert i s hi ih =>
      rw [prod_insert hi, ← ih, set_biUnion_insert, div_mul_div_comm, div_eq_div_iff h₁
        (mul_ne_zero h₁ h₁), ← toldWeight_union (p := p) (Set.disjoint_iUnion₂_right.2
        fun j hj => hS ?_) ?_ c, h₀ c]
      · ring
      · rintro v ⟨hv, e, he, hev⟩
        obtain ⟨j, hj, he⟩ := Set.mem_iUnion₂.1 he
        exact hK i j (by rintro rfl; exact hi hj) ⟨hv, e, he, hev⟩
      · rintro rfl
        exact hi hj
  simpa using key univ

/-- **Bonds between told spins** hardly matter, if only a few of them are turned. -/
theorem pow_mul_toldWeight_le {g : E → ZMod 2} {a : ℝ} {n : ℕ} (ha : 0 < a) (ha' : a ≤ 1)
    (hp : ∀ e ∈ S, a ≤ p e ∧ p e ≤ 1 / 2) (hS : S ⊆ inside ends K) (hn : #{e | e ∈ S ∧ g e ≠ 0} ≤ n)
    (c : E → ZMod 2) :
    a ^ n * toldWeight ends (seen p S) K c ≤ toldWeight ends (seen p S) K (c + g) := by
  -- the spins that are not told do not matter
  have h₁ : ∀ c, toldWeight ends (seen p S) K c =
      #{σ : V → ZMod 2 | ∀ v ∈ K, σ v = 0} * noise (seen p S) c := fun c => by
    rw [toldWeight_eq_sum, ← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun σ hσ => noise_seen_congr fun e he => ?_
    rw [Pi.add_apply, cut_apply, (mem_filter.1 hσ).2 _ (hS he).1, (mem_filter.1 hσ).2 _ (hS he).2,
      add_zero, add_zero]
  have h₂ : 0 < noise (seen p S) c := prod_pos fun e _ => by
    by_cases he : e ∈ S
    · simp only [seen, if_pos he]
      split_ifs <;> linarith [hp e he]
    · simp only [seen, if_neg he]
      norm_num
  rw [h₁, h₁, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ha.le ha' hn) h₂.le).trans ?_
  rw [← prod_const, prod_filter, noise, noise, ← prod_mul_distrib]
  refine prod_le_prod (fun e _ => ?_) fun e _ => ?_ <;> by_cases he : e ∈ S <;>
    simp only [seen, he, if_true, if_false, true_and, false_and]
  · have := hp e he
    split_ifs <;> nlinarith
  · split_ifs <;> norm_num
  · have h₄ := hp e he
    have h₅ : ∀ x y : ZMod 2, y ≠ 0 → (x + y = 0 ↔ x ≠ 0) := by decide
    by_cases hg : g e = 0
    · simp [hg]
    · rw [if_pos hg, Pi.add_apply, if_congr (h₅ _ _ hg) rfl rfl]
      by_cases hc : c e = 0 <;> simp only [hc, ne_eq, not_true_eq_false, not_false_eq_true,
        if_true, if_false] <;> nlinarith
  · split_ifs <;> norm_num

end ComparisonTheorems.RandomBond
