import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Module.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.Permutation
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Logic.Equiv.Fintype

/-!
# Averages over the orderings of a list split in two

An ordering of a list without repetition gives an ordering of the elements in a set and one of the
elements outside it. Every pair of orderings arises equally often, so the average over the
orderings of a function of this pair is its average over the pairs.

## Main results

* `List.average_permutations_split`: this equality.
-/

open Finset

namespace List

variable {α : Type*}

/-- A rearrangement of a list without repetition is given by a permutation of the type. -/
theorem exists_perm_map_eq [Fintype α] [DecidableEq α] {a b : List α} (ha : a.Nodup)
    (h : a.Perm b) : ∃ σ : Equiv.Perm α, a.map σ = b := by
  classical
  refine ⟨Equiv.extendSubtype (((ha.getEquiv a).symm.trans (finCongr h.length_eq)).trans
    ((h.nodup_iff.mp ha).getEquiv b)), List.ext_getElem (by simp [h.length_eq]) fun i hi hi' => ?_⟩
  rw [List.getElem_map, Equiv.extendSubtype_apply_of_mem _ _ (List.getElem_mem _)]
  have e : (ha.getEquiv a).symm ⟨a[i]'(by simpa using hi), List.getElem_mem _⟩ =
      ⟨i, by simpa using hi⟩ := by
    rw [Equiv.symm_apply_eq]
    rfl
  simp [e]

variable (P Q : α → Prop) [DecidablePred P] [DecidablePred Q]

/-- The members of a list in a set, as a list in the subtype. -/
def toSubtype (l : List α) : List {a // P a} :=
  l.filterMap fun a => if h : P a then some ⟨a, h⟩ else none

omit [DecidablePred Q] in
/-- A permutation that restricts to `σ` on a set acts by `σ` on the members in this set. -/
theorem toSubtype_map {τ : Equiv.Perm α} {σ : Equiv.Perm {a // P a}}
    (hτ : ∀ a, P (τ a) ↔ P a) (hσ : ∀ (a : α) (h : P a), τ a = σ ⟨a, h⟩) (l : List α) :
    toSubtype P (l.map τ) = (toSubtype P l).map σ := by
  rw [toSubtype, toSubtype, filterMap_map, map_filterMap]
  refine filterMap_congr fun a _ => ?_
  by_cases h : P a
  · rw [Function.comp, dif_pos ((hτ a).mpr h), dif_pos h, Option.map_some]
    exact congrArg some (Subtype.ext (hσ a h))
  · rw [Function.comp, dif_neg fun h' => h ((hτ a).mp h'), dif_neg h, Option.map_none]

omit [DecidablePred Q] in
/-- A list without repetition stays so in the subtype. -/
theorem nodup_toSubtype {l : List α} (hl : l.Nodup) : (toSubtype P l).Nodup :=
  hl.filterMap fun a a' b hb hb' => by
    by_cases ha : P a <;> by_cases ha' : P a' <;> simp_all
    exact (congrArg Subtype.val hb).trans (congrArg Subtype.val hb').symm

omit [DecidablePred P] [DecidablePred Q] in
/-- A sum of a function of the image of a map with fibres of a common size. -/
theorem sum_comp_eq_nsmul {ι γ N : Type*} [DecidableEq γ] [AddCommMonoid N] {s : Finset ι}
    {t : Finset γ} {f : ι → γ} (hf : ∀ i ∈ s, f i ∈ t) {C : ℕ}
    (hC : ∀ x ∈ t, (s.filter fun i => f i = x).card = C) (g : γ → N) :
    ∑ i ∈ s, g (f i) = C • ∑ x ∈ t, g x := by
  rw [Finset.smul_sum, ← Finset.sum_fiberwise_of_maps_to hf]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [← hC x hx, ← Finset.sum_const]
  exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]

variable {K M : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]

/-- The average over the orderings of a list of a function of the two induced orderings is its
average over the pairs of orderings. -/
theorem average_permutations_split [Fintype α] [DecidableEq α] (hPQ : ∀ a, Q a ↔ ¬ P a)
    {l : List α} (hl : l.Nodup) (g : List {a // P a} → List {a // Q a} → M) :
    (l.length.factorial : K)⁻¹ •
        (l.permutations.map fun p => g (toSubtype P p) (toSubtype Q p)).sum =
      (((toSubtype P l).length.factorial : K)⁻¹ * ((toSubtype Q l).length.factorial : K)⁻¹) •
        ((toSubtype P l).permutations.map fun a =>
          ((toSubtype Q l).permutations.map fun b => g a b).sum).sum := by
  classical
  have hlP := nodup_toSubtype P hl
  have hlQ := nodup_toSubtype Q hl
  let A : Finset (List α) := l.permutations.toFinset
  let T : Finset (List {a // P a} × List {a // Q a}) :=
    (toSubtype P l).permutations.toFinset ×ˢ (toSubtype Q l).permutations.toFinset
  have hmaps : ∀ p ∈ A, (toSubtype P p, toSubtype Q p) ∈ T := fun p hp => by
    rw [mem_toFinset, mem_permutations] at hp
    exact Finset.mem_product.mpr ⟨mem_toFinset.mpr (mem_permutations.mpr (hp.filterMap _)),
      mem_toFinset.mpr (mem_permutations.mpr (hp.filterMap _))⟩
  let F : List {a // P a} × List {a // Q a} → ℕ :=
    fun t => (A.filter fun p => (toSubtype P p, toSubtype Q p) = t).card
  have hle : ∀ t ∈ T, ∀ u ∈ T, F t ≤ F u := by
    rintro ⟨a, b⟩ ht ⟨a', b'⟩ hu
    simp only [T, Finset.mem_product, mem_toFinset, mem_permutations] at ht hu
    obtain ⟨σ, hσ⟩ := exists_perm_map_eq (ht.1.nodup_iff.mpr hlP) (ht.1.trans hu.1.symm)
    obtain ⟨ρ, hρ⟩ := exists_perm_map_eq (ht.2.nodup_iff.mpr hlQ) (ht.2.trans hu.2.symm)
    let τ : Equiv.Perm α :=
      Equiv.Perm.subtypeCongr σ ((Equiv.subtypeEquivRight hPQ).permCongr ρ)
    have hτP : ∀ (x : α) (h : P x), τ x = σ ⟨x, h⟩ := fun x h =>
      Equiv.Perm.subtypeCongr.left_apply _ _ h
    have hτQ : ∀ (x : α) (h : Q x), τ x = ρ ⟨x, h⟩ := fun x h => by
      rw [Equiv.Perm.subtypeCongr.right_apply _ _ ((hPQ x).mp h), Equiv.permCongr_apply]
      rfl
    have hiff : ∀ x, P (τ x) ↔ P x := fun x => by
      by_cases h : P x
      · simp only [h, iff_true, hτP x h]
        exact (σ ⟨x, h⟩).2
      · simp only [h, iff_false, hτQ x ((hPQ x).mpr h)]
        exact (hPQ _).mp (ρ ⟨x, (hPQ x).mpr h⟩).2
    refine Finset.card_le_card_of_injOn (fun p => p.map τ) (fun p hp => ?_)
      fun p _ q _ h => (List.map_injective_iff.mpr τ.injective) h
    simp only [A, coe_filter, Set.mem_ofPred_eq, mem_toFinset, mem_permutations,
      Prod.mk.injEq, Finset.coe_filter] at hp ⊢
    obtain ⟨hp, rfl, rfl⟩ := hp
    refine ⟨?_, (toSubtype_map P hiff hτP p).trans hσ,
      (toSubtype_map Q (fun x => by rw [hPQ, hPQ, hiff]) hτQ p).trans hρ⟩
    refine (hp.map τ).trans (List.perm_of_nodup_nodup_toFinset_eq (hl.map τ.injective) hl ?_)
    have hsub : ∀ x ∈ l, τ x ∈ l := fun x hx => by
      by_cases h : P x
      · have hm : σ ⟨x, h⟩ ∈ toSubtype P l := by
          refine hu.1.mem_iff.mp (hσ ▸ List.mem_map_of_mem ?_)
          exact ht.1.mem_iff.mpr (List.mem_filterMap.mpr ⟨x, hx, dif_pos h⟩)
        rw [hτP x h]
        obtain ⟨y, hy, hy'⟩ := List.mem_filterMap.mp hm
        split_ifs at hy' with hP
        rw [← Option.some.inj hy']
        exact hy
      · have hm : ρ ⟨x, (hPQ x).mpr h⟩ ∈ toSubtype Q l := by
          refine hu.2.mem_iff.mp (hρ ▸ List.mem_map_of_mem ?_)
          exact ht.2.mem_iff.mpr (List.mem_filterMap.mpr ⟨x, hx, dif_pos ((hPQ x).mpr h)⟩)
        rw [hτQ x ((hPQ x).mpr h)]
        obtain ⟨y, hy, hy'⟩ := List.mem_filterMap.mp hm
        split_ifs at hy' with hQ
        rw [← Option.some.inj hy']
        exact hy
    refine Finset.eq_of_subset_of_card_le (fun y hy => ?_) ?_
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (mem_toFinset.mp hy)
      exact mem_toFinset.mpr (hsub x hx)
    · rw [List.toFinset_card_of_nodup (hl.map τ.injective), List.length_map,
        List.toFinset_card_of_nodup hl]
  have h0 : (toSubtype P l, toSubtype Q l) ∈ T :=
    hmaps l (mem_toFinset.mpr (mem_permutations.mpr (List.Perm.refl l)))
  obtain ⟨C, hC⟩ : ∃ C, ∀ t ∈ T, F t = C :=
    ⟨F (toSubtype P l, toSubtype Q l), fun t ht =>
      le_antisymm (hle t ht _ h0) (hle _ h0 t ht)⟩
  have hcard : l.length.factorial =
      C * ((toSubtype P l).length.factorial * (toSubtype Q l).length.factorial) := by
    have h1 := sum_comp_eq_nsmul hmaps hC fun _ => (1 : ℕ)
    simp only [Finset.sum_const, smul_eq_mul, mul_one, A, T, Finset.card_product] at h1
    rwa [List.toFinset_card_of_nodup (List.nodup_permutations _ hl),
      List.toFinset_card_of_nodup (List.nodup_permutations _ hlP),
      List.toFinset_card_of_nodup (List.nodup_permutations _ hlQ), List.length_permutations,
      List.length_permutations, List.length_permutations] at h1
  have hM := sum_comp_eq_nsmul hmaps hC fun t => g t.1 t.2
  simp only [A, T, Finset.sum_product] at hM
  rw [List.sum_toFinset _ (List.nodup_permutations _ hl),
    List.sum_toFinset _ (List.nodup_permutations _ hlP)] at hM
  simp only [List.sum_toFinset _ (List.nodup_permutations _ hlQ)] at hM
  have hC0 : (C : K) ≠ 0 := by
    intro h
    have h' : C = 0 := by exact_mod_cast h
    rw [h', zero_mul] at hcard
    exact Nat.factorial_ne_zero _ hcard
  rw [hM, ← Nat.cast_smul_eq_nsmul K, smul_smul, hcard, Nat.cast_mul, Nat.cast_mul, mul_inv,
    mul_inv, mul_comm (C : K)⁻¹, mul_assoc, inv_mul_cancel₀ hC0, mul_one]

end List
