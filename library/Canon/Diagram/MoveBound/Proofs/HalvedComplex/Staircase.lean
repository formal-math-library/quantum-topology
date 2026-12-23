/-
Weights on chains: barycentric coordinates of a subdivision and staircases.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Preorder.Chain
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.Linarith

/-!
# Weights on chains

A non-negative function on a finite type is in exactly one way a sum of non-negative multiples of
the indicators of a chain of sets: the barycentric subdivision.  Two non-negative functions of
equal totals on linearly ordered finite sets are in exactly one way the marginals of a function on
pairs with a chain as support: the staircase triangulation of a product.

## Main results

* `LowDimensionalTopology.exists_chain_weights`, `LowDimensionalTopology.chain_weights_unique`.
* `LowDimensionalTopology.exists_staircase`, `LowDimensionalTopology.staircase_unique`.

This file contains auxiliary lemmas only.
-/

open Finset

namespace LowDimensionalTopology

section Barycentric

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The largest member of a chain with positive weights is the support of the sum. -/
theorem support_eq_of_chain {z : Finset ι → ℝ} {x : ι → ℝ} (h0 : ∀ σ, 0 ≤ z σ)
    (hsum : ∀ i, ∑ σ with i ∈ σ, z σ = x i)
    {s : Finset ι} (hs : z s ≠ 0) (hmax : ∀ σ, z σ ≠ 0 → σ ⊆ s) :
    ({i | x i ≠ 0} : Finset ι) = s := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hsum i]
  refine ⟨fun h => ?_, fun hi => ?_⟩
  · obtain ⟨σ, hσ, hzσ⟩ := exists_ne_zero_of_sum_ne_zero h
    exact hmax σ hzσ (mem_filter.1 hσ).2
  · exact ((h0 s).lt_of_ne' hs |>.trans_le
      (single_le_sum (fun σ _ => h0 σ) (by simp [hi] : s ∈ ({σ | i ∈ σ} : Finset _)))).ne'

/-- Non-negative functions are sums of indicators of chains of sets inside their supports. -/
theorem exists_chain_weights (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ∃ z : Finset ι → ℝ, (∀ σ, 0 ≤ z σ) ∧ IsChain (· ⊆ ·) {σ | z σ ≠ 0} ∧
      (∀ σ, z σ ≠ 0 → σ.Nonempty ∧ σ ⊆ ({i | x i ≠ 0} : Finset ι)) ∧
        ∀ i, ∑ σ with i ∈ σ, z σ = x i := by
  induction hn : ({i | x i ≠ 0} : Finset ι).card using Nat.strong_induction_on generalizing x with
  | _ n ih =>
  subst hn
  rcases ({i | x i ≠ 0} : Finset ι).eq_empty_or_nonempty with he | hne
  · refine ⟨0, fun _ => le_rfl, by simp, fun σ h => absurd rfl h, fun i => ?_⟩
    have hi : x i = 0 := by_contra fun h => by
      have : i ∈ ({i | x i ≠ 0} : Finset ι) := by simp [h]
      simp [he] at this
    simp [hi]
  · set s : Finset ι := {i | x i ≠ 0}
    obtain ⟨i₀, hi₀, hmin⟩ := s.exists_min_image x hne
    have hm : 0 < x i₀ := (hx i₀).lt_of_ne' (mem_filter.1 hi₀).2
    let x' : ι → ℝ := fun i => if i ∈ s then x i - x i₀ else 0
    have hx' : ∀ i, 0 ≤ x' i := fun i => by
      simp only [x']
      split_ifs with hi
      · linarith [hmin i hi]
      · exact le_rfl
    have hsub : ({i | x' i ≠ 0} : Finset ι) ⊆ s.erase i₀ := fun i hi => by
      simp only [x', mem_filter, mem_univ, true_and] at hi
      split_ifs at hi with his
      · exact mem_erase.2 ⟨fun e => hi (by rw [e, sub_self]), his⟩
      · exact absurd rfl hi
    obtain ⟨z, hz0, hzc, hzs, hzsum⟩ :=
      ih _ ((card_le_card hsub).trans_lt (card_erase_lt_of_mem hi₀)) x' hx' rfl
    have hzs0 : z s = 0 := by_contra fun h => notMem_erase i₀ s (hsub ((hzs s h).2 hi₀))
    have hne_sub : ∀ σ, Function.update z s (x i₀) σ ≠ 0 → σ = s ∨ z σ ≠ 0 := fun σ h =>
      or_iff_not_imp_left.2 fun hσ => by rwa [Function.update_of_ne hσ] at h
    have hin : ∀ σ, z σ ≠ 0 → σ ⊆ s := fun σ h =>
      ((hzs σ h).2.trans hsub).trans (erase_subset _ _)
    refine ⟨Function.update z s (x i₀), fun σ => ?_, ?_, fun σ h => ?_, fun i => ?_⟩
    · rcases eq_or_ne σ s with rfl | h
      · simp [hm.le]
      · simp [h, hz0]
    · intro σ hσ τ hτ hne'
      rcases hne_sub σ hσ with rfl | hσ' <;> rcases hne_sub τ hτ with rfl | hτ'
      · exact absurd rfl hne'
      · exact Or.inr (hin τ hτ')
      · exact Or.inl (hin σ hσ')
      · exact hzc hσ' hτ' hne'
    · rcases hne_sub σ h with rfl | hσ
      · exact ⟨hne, subset_rfl⟩
      · exact ⟨(hzs σ hσ).1, hin σ hσ⟩
    · by_cases hi : i ∈ s
      · rw [sum_update_of_mem (by simp [hi]), sdiff_singleton_eq_erase,
          sum_erase _ hzs0, hzsum]
        simp [x', hi]
      · rw [sum_update_of_notMem (by simp [hi]), hzsum]
        have h0 : x i = 0 := by simpa [s] using hi
        simp [x', hi, h0]

/-- The weights of a chain are determined by the sum. -/
theorem chain_weights_unique {z z' : Finset ι → ℝ} (h0 : ∀ σ, 0 ≤ z σ) (h0' : ∀ σ, 0 ≤ z' σ)
    (hc : IsChain (· ⊆ ·) {σ | z σ ≠ 0}) (hc' : IsChain (· ⊆ ·) {σ | z' σ ≠ 0})
    (he : z ∅ = 0) (he' : z' ∅ = 0)
    (hsum : ∀ i, ∑ σ with i ∈ σ, z σ = ∑ σ with i ∈ σ, z' σ) : z = z' := by
  induction hn : ({σ | z σ ≠ 0} : Finset (Finset ι)).card + ({σ | z' σ ≠ 0} : Finset _).card
      using Nat.strong_induction_on generalizing z z' with
  | _ n ih =>
  subst hn
  -- a chain with a positive weight has a largest member, which is the support of the sum
  have top : ∀ {u : Finset ι → ℝ}, IsChain (· ⊆ ·) {σ | u σ ≠ 0} → u ≠ 0 →
      ∃ s, u s ≠ 0 ∧ ∀ σ, u σ ≠ 0 → σ ⊆ s := fun {u} hu hne => by
    obtain ⟨σ₀, hσ₀⟩ := Function.ne_iff.1 hne
    obtain ⟨s, hs, hmax⟩ := ({σ | u σ ≠ 0} : Finset (Finset ι)).exists_max_image Finset.card
      ⟨σ₀, by simpa using hσ₀⟩
    refine ⟨s, (mem_filter.1 hs).2, fun σ hσ => ?_⟩
    rcases hu.total hσ (mem_filter.1 hs).2 with h | h
    · exact h
    · exact (eq_of_subset_of_card_le h (hmax σ (by simpa using hσ))).ge
  have zero : ∀ {u v : Finset ι → ℝ}, (∀ σ, 0 ≤ u σ) → IsChain (· ⊆ ·) {σ | u σ ≠ 0} → u ∅ = 0 →
      (∀ i, ∑ σ with i ∈ σ, u σ = ∑ σ with i ∈ σ, v σ) → v = 0 → u = 0 :=
    fun {u v} hu huc hue hs hv => by
      by_contra hne
      obtain ⟨s, hus, hmax⟩ := top huc hne
      obtain ⟨i, hi⟩ : s.Nonempty := nonempty_iff_ne_empty.2 fun e => hus (e ▸ hue)
      have := (support_eq_of_chain hu (fun i => rfl) hus hmax).symm ▸ hi
      simp [hs, hv] at this
  by_cases hz : z = 0
  · rw [hz, zero h0' hc' he' (fun i => (hsum i).symm) hz]
  by_cases hz' : z' = 0
  · exact absurd (zero h0 hc he hsum hz') hz
  obtain ⟨s, hs, hmax⟩ := top hc hz
  obtain ⟨s', hs', hmax'⟩ := top hc' hz'
  obtain rfl : s = s' := (support_eq_of_chain h0 hsum hs hmax).symm.trans
    (support_eq_of_chain h0' (fun i => rfl) hs' hmax')
  -- a vertex of the top that is in no smaller member reads its weight
  have read : ∀ {u : Finset ι → ℝ}, IsChain (· ⊆ ·) {σ | u σ ≠ 0} → (∀ σ, 0 ≤ u σ) → u ∅ = 0 →
      u s ≠ 0 → (∀ σ, u σ ≠ 0 → σ ⊆ s) →
      (∀ i ∈ s, u s ≤ ∑ σ with i ∈ σ, u σ) ∧ ∃ i ∈ s, ∑ σ with i ∈ σ, u σ = u s :=
    fun {u} huc hu hue hus humax => by
      refine ⟨fun i hi => single_le_sum (fun σ _ => hu σ) (by simp [hi]), ?_⟩
      set C : Finset (Finset ι) := {σ | u σ ≠ 0 ∧ σ ≠ s}
      obtain ⟨i, hi, hiC⟩ : ∃ i ∈ s, ∀ σ ∈ C, i ∉ σ := by
        rcases C.eq_empty_or_nonempty with hC | hC
        · obtain ⟨i, hi⟩ : s.Nonempty := nonempty_iff_ne_empty.2 fun e => hus (e ▸ hue)
          exact ⟨i, hi, by simp [hC]⟩
        · obtain ⟨t, ht, htmax⟩ := C.exists_max_image Finset.card hC
          simp only [C, mem_filter, mem_univ, true_and] at ht
          obtain ⟨i, hi, hit⟩ := not_subset.1
            (fun h => ht.2 ((humax t ht.1).antisymm h) : ¬ s ⊆ t)
          refine ⟨i, hi, fun σ hσ hiσ => hit ?_⟩
          have hσ' := (mem_filter.1 hσ).2
          rcases huc.total hσ'.1 ht.1 with h | h
          · exact h hiσ
          · exact (eq_of_subset_of_card_le h (htmax σ hσ)).ge hiσ
      refine ⟨i, hi, sum_eq_single s (fun σ hσ hne => ?_) (by simp [hi])⟩
      by_contra h
      exact hiC σ (by simp [C, h, hne]) (mem_filter.1 hσ).2
  obtain ⟨hle, i, hi, hieq⟩ := read hc h0 he hs hmax
  obtain ⟨hle', i', hi', hieq'⟩ := read hc' h0' he' hs' hmax'
  have hval : z s = z' s := le_antisymm
    ((hle i' hi').trans_eq ((hsum i').trans hieq'))
    ((hle' i hi).trans_eq ((hsum i).symm.trans hieq))
  have hset : ∀ u : Finset ι → ℝ,
      {σ | Function.update u s 0 σ ≠ 0} = {σ : Finset ι | u σ ≠ 0} \ {s} := fun u => by
    ext σ
    by_cases h : σ = s <;> simp [h]
  have hcard : ∀ u : Finset ι → ℝ, u s ≠ 0 →
      ({σ | Function.update u s 0 σ ≠ 0} : Finset (Finset ι)).card <
        ({σ | u σ ≠ 0} : Finset _).card := fun u hu => by
    refine card_lt_card ⟨fun σ hσ => ?_, fun h => ?_⟩
    · simp only [mem_filter, mem_univ, true_and] at hσ ⊢
      by_cases e : σ = s
      · rwa [e]
      · rwa [Function.update_of_ne e] at hσ
    · simpa using h (show s ∈ ({σ | u σ ≠ 0} : Finset _) by simpa using hu)
  have key := ih _ (add_lt_add (hcard z hs) (hcard z' hs')) (z := Function.update z s 0)
    (z' := Function.update z' s 0)
    (fun σ => by by_cases h : σ = s <;> simp [h, h0 σ])
    (fun σ => by by_cases h : σ = s <;> simp [h, h0' σ])
    (by rw [hset]; exact hc.mono Set.sdiff_subset) (by rw [hset]; exact hc'.mono Set.sdiff_subset)
    (by by_cases h : (∅ : Finset ι) = s <;> simp [h, he])
    (by by_cases h : (∅ : Finset ι) = s <;> simp [h, he'])
    (fun i => by
      by_cases hi : i ∈ s
      · have := hsum i
        rw [← add_sum_erase _ _ (show s ∈ ({σ | i ∈ σ} : Finset _) by simp [hi]),
          ← add_sum_erase ({σ | i ∈ σ} : Finset _) z' (show s ∈ _ by simp [hi]), hval] at this
        rw [sum_update_of_mem (by simp [hi]), sum_update_of_mem (by simp [hi]),
          sdiff_singleton_eq_erase, add_left_cancel this]
      · rw [sum_update_of_notMem (by simp [hi]), sum_update_of_notMem (by simp [hi]), hsum]) rfl
  funext σ
  by_cases h : σ = s
  · exact h ▸ hval
  · simpa [h] using congrFun key σ

end Barycentric

section Staircase

variable {α β : Type*} [Fintype α] [Fintype β] [PartialOrder α] [PartialOrder β]

/-- The least pair of a chain of pairs holds the least elements of the positive marginals. -/
theorem exists_least_pair {γ : α × β → ℝ} (h : γ ≠ 0)
    (hc : IsChain (· ≤ ·) {p | γ p ≠ 0}) : ∃ p, γ p ≠ 0 ∧ ∀ q, γ q ≠ 0 → p ≤ q := by
  classical
  obtain ⟨q₀, hq₀⟩ := Function.ne_iff.1 h
  obtain ⟨p, hp, hmin⟩ := ({p | γ p ≠ 0} : Finset (α × β)).exists_minimal
    ⟨q₀, by simpa using hq₀⟩
  refine ⟨p, (mem_filter.1 hp).2, fun q hq => ?_⟩
  rcases hc.total (mem_filter.1 hp).2 hq with h' | h'
  · exact h'
  · exact hmin (by simpa using hq) h'

/-- Two functions with linearly ordered supports and equal totals are the marginals of a function
with a chain of pairs as support. -/
theorem exists_staircase (f : α → ℝ) (g : β → ℝ) (hf : ∀ a, 0 ≤ f a) (hg : ∀ b, 0 ≤ g b)
    (hfc : IsChain (· ≤ ·) {a | f a ≠ 0}) (hgc : IsChain (· ≤ ·) {b | g b ≠ 0})
    (hsum : ∑ a, f a = ∑ b, g b) :
    ∃ γ : α × β → ℝ, (∀ p, 0 ≤ γ p) ∧ IsChain (· ≤ ·) {p | γ p ≠ 0} ∧
      (∀ p, γ p ≠ 0 → f p.1 ≠ 0 ∧ g p.2 ≠ 0) ∧
      (∀ a, ∑ b, γ (a, b) = f a) ∧ ∀ b, ∑ a, γ (a, b) = g b := by
  classical
  induction hn : ({a | f a ≠ 0} : Finset α).card + ({b | g b ≠ 0} : Finset β).card
      using Nat.strong_induction_on generalizing f g with
  | _ n ih =>
  subst hn
  by_cases hf0 : f = 0
  · have hg0 : ∀ b, g b = 0 := fun b =>
      (sum_eq_zero_iff_of_nonneg fun b _ => hg b).1 (by rw [← hsum, hf0]; simp) b (mem_univ b)
    exact ⟨0, fun _ => le_rfl, by simp, fun p h => absurd rfl h, by simp [hf0], by simp [hg0]⟩
  obtain ⟨a₁, ha₁⟩ := Function.ne_iff.1 hf0
  obtain ⟨b₁, hb₁⟩ : ∃ b, g b ≠ 0 := by
    by_contra hg0
    push Not at hg0
    refine ha₁ ?_
    exact (sum_eq_zero_iff_of_nonneg fun a _ => hf a).1 (by rw [hsum]; simp [hg0]) a₁ (mem_univ _)
  obtain ⟨a₀, ha₀, hamin⟩ := ({a | f a ≠ 0} : Finset α).exists_minimal ⟨a₁, by simpa using ha₁⟩
  obtain ⟨b₀, hb₀, hbmin⟩ := ({b | g b ≠ 0} : Finset β).exists_minimal ⟨b₁, by simpa using hb₁⟩
  simp only [mem_filter, mem_univ, true_and] at ha₀ hb₀ hamin hbmin
  have hale : ∀ a, f a ≠ 0 → a₀ ≤ a := fun a ha => (hfc.total ha₀ ha).elim id (hamin ha)
  have hble : ∀ b, g b ≠ 0 → b₀ ≤ b := fun b hb => (hgc.total hb₀ hb).elim id (hbmin hb)
  set m := min (f a₀) (g b₀)
  have hm : 0 < m := lt_min ((hf a₀).lt_of_ne' ha₀) ((hg b₀).lt_of_ne' hb₀)
  let f' := Function.update f a₀ (f a₀ - m)
  let g' := Function.update g b₀ (g b₀ - m)
  have hf' : ∀ a, f' a ≠ 0 → f a ≠ 0 := fun a h => by
    by_cases e : a = a₀
    · exact e ▸ ha₀
    · simpa [f', e] using h
  have hg' : ∀ b, g' b ≠ 0 → g b ≠ 0 := fun b h => by
    by_cases e : b = b₀
    · exact e ▸ hb₀
    · simpa [g', e] using h
  have hlt : ({a | f' a ≠ 0} : Finset α).card + ({b | g' b ≠ 0} : Finset β).card <
      ({a | f a ≠ 0} : Finset α).card + ({b | g b ≠ 0} : Finset β).card := by
    have s₁ : ({a | f' a ≠ 0} : Finset α) ⊆ ({a | f a ≠ 0} : Finset α) := fun a ha => by
      simpa using hf' a (by simpa using ha)
    have s₂ : ({b | g' b ≠ 0} : Finset β) ⊆ ({b | g b ≠ 0} : Finset β) := fun b hb => by
      simpa using hg' b (by simpa using hb)
    rcases min_choice (f a₀) (g b₀) with e | e
    · exact add_lt_add_of_lt_of_le (card_lt_card ⟨s₁, fun h => by
        simpa [f', m, e] using h (show a₀ ∈ _ by simpa using ha₀)⟩) (card_le_card s₂)
    · exact add_lt_add_of_le_of_lt (card_le_card s₁) (card_lt_card ⟨s₂, fun h => by
        simpa [g', m, e] using h (show b₀ ∈ _ by simpa using hb₀)⟩)
  obtain ⟨γ, hγ0, hγc, hγs, hγa, hγb⟩ := ih _ hlt f' g'
    (fun a => by
      by_cases e : a = a₀
      · simp [f', e, m]
      · simp [f', e, hf a])
    (fun b => by
      by_cases e : b = b₀
      · simp [g', e, m]
      · simp [g', e, hg b])
    (hfc.mono fun a h => hf' a h) (hgc.mono fun b h => hg' b h)
    (by rw [sum_update_of_mem (mem_univ _), sum_update_of_mem (mem_univ _),
          sdiff_singleton_eq_erase, sdiff_singleton_eq_erase]
        linarith [add_sum_erase univ f (mem_univ a₀), add_sum_erase univ g (mem_univ b₀)]) rfl
  refine ⟨γ + Pi.single (a₀, b₀) m, fun p => add_nonneg (hγ0 p) ?_, ?_, fun p hp => ?_,
    fun a => ?_, fun b => ?_⟩
  · by_cases e : p = (a₀, b₀) <;> simp [e, hm.le]
  · refine (hγc.insert (a := (a₀, b₀)) fun p hp _ => Or.inl ⟨hale _ (hf' _ (hγs p hp).1),
      hble _ (hg' _ (hγs p hp).2)⟩).mono fun p hp => ?_
    by_cases e : p = (a₀, b₀)
    · exact Or.inl e
    · exact Or.inr (by simpa [e] using hp)
  · by_cases e : p = (a₀, b₀)
    · simp [e, ha₀, hb₀]
    · have := hγs p (by simpa [e] using hp)
      exact ⟨hf' _ this.1, hg' _ this.2⟩
  · simp only [Pi.add_apply, sum_add_distrib, hγa]
    by_cases e : a = a₀ <;> simp [f', e, Pi.single_apply]
  · simp only [Pi.add_apply, sum_add_distrib, hγb]
    by_cases e : b = b₀ <;> simp [g', e, Pi.single_apply]

/-- A function with a chain of pairs as support is determined by its marginals. -/
theorem staircase_unique {γ γ' : α × β → ℝ} (h0 : ∀ p, 0 ≤ γ p) (h0' : ∀ p, 0 ≤ γ' p)
    (hc : IsChain (· ≤ ·) {p | γ p ≠ 0}) (hc' : IsChain (· ≤ ·) {p | γ' p ≠ 0})
    (ha : ∀ a, ∑ b, γ (a, b) = ∑ b, γ' (a, b)) (hb : ∀ b, ∑ a, γ (a, b) = ∑ a, γ' (a, b)) :
    γ = γ' := by
  classical
  induction hn : ({p | γ p ≠ 0} : Finset (α × β)).card + ({p | γ' p ≠ 0} : Finset _).card
      using Nat.strong_induction_on generalizing γ γ' with
  | _ n ih =>
  subst hn
  have zero : ∀ {u v : α × β → ℝ}, (∀ p, 0 ≤ u p) → (∀ a, ∑ b, u (a, b) = ∑ b, v (a, b)) →
      v = 0 → u = 0 := fun {u v} hu huv hv => funext fun p =>
    (sum_eq_zero_iff_of_nonneg fun b _ => hu (p.1, b)).1 (by simp [huv, hv]) p.2 (mem_univ _)
  by_cases hz : γ = 0
  · rw [hz, zero h0' (fun a => (ha a).symm) hz]
  by_cases hz' : γ' = 0
  · exact absurd (zero h0 ha hz') hz
  obtain ⟨p, hp, hpmin⟩ := exists_least_pair hz hc
  obtain ⟨q, hq, hqmin⟩ := exists_least_pair hz' hc'
  -- the least pairs agree
  have first : ∀ {u v : α × β → ℝ} {x y : α × β}, (∀ r, 0 ≤ u r) →
      (∀ a, ∑ b, u (a, b) = ∑ b, v (a, b)) → (∀ b, ∑ a, u (a, b) = ∑ a, v (a, b)) →
      u x ≠ 0 → (∀ r, v r ≠ 0 → y ≤ r) → y ≤ x := fun {u v x y} hu h₁ h₂ hx hy => by
    have hpos := (hu x).lt_of_ne' hx
    constructor
    · obtain ⟨b, -, hb'⟩ := exists_ne_zero_of_sum_ne_zero ((hpos.trans_le (single_le_sum
        (f := fun b => u (x.1, b)) (fun b _ => hu _) (mem_univ x.2))).trans_eq (h₁ x.1)).ne'
      exact (hy _ hb').1
    · obtain ⟨a, -, ha'⟩ := exists_ne_zero_of_sum_ne_zero ((hpos.trans_le (single_le_sum
        (f := fun a => u (a, x.2)) (fun a _ => hu _) (mem_univ x.1))).trans_eq (h₂ x.2)).ne'
      exact (hy _ ha').2
  obtain rfl : p = q := le_antisymm (first h0' (fun a => (ha a).symm) (fun b => (hb b).symm) hq
    hpmin) (first h0 ha hb hp hqmin)
  -- the value there is the smaller of the two marginals
  have val : ∀ {u : α × β → ℝ}, IsChain (· ≤ ·) {r | u r ≠ 0} → (∀ r, 0 ≤ u r) →
      (∀ r, u r ≠ 0 → p ≤ r) →
      u p = min (∑ b, u (p.1, b)) (∑ a, u (a, p.2)) := fun {u} huc hu humin => by
    refine le_antisymm (le_min (single_le_sum (f := fun b => u (p.1, b)) (fun b _ => hu _)
      (mem_univ p.2)) (single_le_sum (f := fun a => u (a, p.2)) (fun a _ => hu _)
        (mem_univ p.1))) ?_
    by_contra h
    rw [not_le, lt_min_iff] at h
    obtain ⟨b, hb, hbne⟩ := exists_ne_zero_of_sum_ne_zero
      (show ∑ b ∈ univ.erase p.2, u (p.1, b) ≠ 0 by
        rw [sum_erase_eq_sub (mem_univ _)]
        linarith [h.1])
    obtain ⟨a, ha, hane⟩ := exists_ne_zero_of_sum_ne_zero
      (show ∑ a ∈ univ.erase p.1, u (a, p.2) ≠ 0 by
        rw [sum_erase_eq_sub (mem_univ _)]
        linarith [h.2])
    rcases huc.total hbne hane with hle | hle
    · exact (mem_erase.1 hb).1 (le_antisymm hle.2 (humin _ hbne).2)
    · exact (mem_erase.1 ha).1 (le_antisymm hle.1 (humin _ hane).1)
  have hval : γ p = γ' p := by
    rw [val hc h0 hpmin, val hc' h0' hqmin, ha, hb]
  have hcard : ∀ u : α × β → ℝ, u p ≠ 0 →
      ({r | Function.update u p 0 r ≠ 0} : Finset (α × β)).card <
        ({r | u r ≠ 0} : Finset _).card := fun u hu => by
    refine card_lt_card ⟨fun r hr => ?_, fun h => ?_⟩
    · simp only [mem_filter, mem_univ, true_and] at hr ⊢
      by_cases e : r = p
      · rwa [e]
      · rwa [Function.update_of_ne e] at hr
    · simpa using h (show p ∈ ({r | u r ≠ 0} : Finset _) by simpa using hu)
  have hmono : ∀ u : α × β → ℝ, IsChain (· ≤ ·) {r | u r ≠ 0} →
      IsChain (· ≤ ·) {r | Function.update u p 0 r ≠ 0} := fun u hu => hu.mono fun r hr => by
    simp only [Set.mem_ofPred_eq] at hr ⊢
    by_cases e : r = p
    · simp [e] at hr
    · rwa [Function.update_of_ne e] at hr
  have hupd : ∀ (u : α × β → ℝ),
      (∀ a, ∑ b, Function.update u p 0 (a, b) =
        (∑ b, u (a, b)) - if a = p.1 then u p else 0) ∧
      ∀ b, ∑ a, Function.update u p 0 (a, b) = (∑ a, u (a, b)) - if b = p.2 then u p else 0 :=
    fun u => by
      have hu : Function.update u p 0 = u - Pi.single p (u p) := funext fun r => by
        by_cases e : r = p <;> simp [e]
      rw [hu]
      constructor
      · intro a
        by_cases e : a = p.1 <;> simp [e, Pi.single_apply, Prod.ext_iff]
      · intro b
        by_cases e : b = p.2 <;> simp [e, Pi.single_apply, Prod.ext_iff]
  have key := ih _ (add_lt_add (hcard γ hp) (hcard γ' hq))
    (γ := Function.update γ p 0) (γ' := Function.update γ' p 0)
    (fun r => by by_cases e : r = p <;> simp [e, h0 r])
    (fun r => by by_cases e : r = p <;> simp [e, h0' r]) (hmono γ hc) (hmono γ' hc')
    (fun a => by rw [(hupd γ).1, (hupd γ').1, ha, hval])
    (fun b => by rw [(hupd γ).2, (hupd γ').2, hb, hval]) rfl
  funext r
  by_cases e : r = p
  · exact e ▸ hval
  · simpa [e] using congrFun key r

end Staircase

end LowDimensionalTopology
