/-
Cyclic permutations of finite sets as lists without repetitions.
-/
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Rotate
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.List

/-!
# Cyclic lists

A permutation that is a cycle on a finite set lists its elements from any given one, and two lists
of the same elements give the same cycle exactly when one is a rotation of the other.

## Main results

* `Checks.CyclicList.exists_cons_formPerm_eq`: a cycle as a list with a given first element.
* `Checks.CyclicList.isRotated_of_formPerm_eq`: lists with the same cycle are rotations.
* `Checks.CyclicList.eq_of_isRotated_cons`: a rotation that keeps the first element is trivial.
* `Checks.CyclicList.formPerm_append_left`, `Checks.CyclicList.formPerm_append_right`: the cycle of
  two lists put one after the other.
* `Checks.CyclicList.existsUnique_pow_eq`: the elements of a set of three are numbered by a cycle.
-/

namespace Checks.CyclicList

open Equiv.Perm

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- A permutation that is a cycle on a finite set is given by a list of the set that begins with any
chosen element. -/
theorem exists_cons_formPerm_eq {σ : Equiv.Perm α} {s : Set α} (hs : s.Finite)
    (hσ : σ.IsCycleOn s) {a : α} (ha : a ∈ s) :
    ∃ l : List α, (a :: l).Nodup ∧ (∀ x, x ∈ a :: l ↔ x ∈ s) ∧
      ∀ x ∈ s, (a :: l).formPerm x = σ x := by
  lift s to Finset α using hs
  have hpos : 0 < s.card := Finset.card_pos.2 ⟨a, ha⟩
  obtain ⟨n, hn⟩ : ∃ n, s.card = n + 1 := ⟨s.card - 1, by omega⟩
  let L := (List.range s.card).map fun k => (σ ^ k) a
  have hL : L = a :: (L.tail) := by
    simp only [L, hn, List.range_succ_eq_map, List.map_cons, pow_zero, List.tail_cons]
    rfl
  have hnd : L.Nodup := by
    refine List.Nodup.map_on (fun i hi j hj h => ?_) List.nodup_range
    rw [List.mem_range] at hi hj
    exact Nat.ModEq.eq_of_lt_of_lt ((hσ.pow_apply_eq_pow_apply ha).1 h) hi hj
  have hmem : ∀ x, x ∈ L ↔ x ∈ s := by
    intro x
    simp only [L, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨k, -, rfl⟩
      exact Finset.mem_coe.1 (hσ.1.mapsTo.perm_pow k ha)
    · exact fun hx => hσ.exists_pow_eq ha hx
  refine ⟨L.tail, hL ▸ hnd, fun x => by rw [← hL]; exact hmem x, fun x hx => ?_⟩
  rw [← hL]
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ((hmem x).2 hx)
  rw [List.formPerm_apply_getElem L hnd k hk]
  simp only [L, List.getElem_map, List.getElem_range, List.length_map, List.length_range]
  rw [← Equiv.Perm.mul_apply, ← pow_succ']
  exact (hσ.pow_apply_eq_pow_apply ha).2 (Nat.mod_modEq _ _)

/-- Two lists without repetitions of the same elements that give the same cycle are rotations of
each other. -/
theorem isRotated_of_formPerm_eq {l l' : List α} (hl : l.Nodup) (hl' : l'.Nodup)
    (hmem : ∀ x, x ∈ l ↔ x ∈ l') (h : ∀ x ∈ l, l.formPerm x = l'.formPerm x) : l ~r l' := by
  have he : l.formPerm = l'.formPerm := by
    ext x
    by_cases hx : x ∈ l
    · exact h x hx
    · rw [List.formPerm_apply_of_notMem hx,
        List.formPerm_apply_of_notMem fun hx' => hx ((hmem x).2 hx')]
  rcases (List.formPerm_eq_formPerm_iff hl hl').1 he with h | ⟨h1, h2⟩
  · exact h
  · match l, l', hmem with
    | [], [], _ => exact List.IsRotated.refl _
    | [], b :: _, hm => exact absurd ((hm b).2 List.mem_cons_self) (List.not_mem_nil)
    | a :: _, [], hm => exact absurd ((hm a).1 List.mem_cons_self) (List.not_mem_nil)
    | [a], [b], hm =>
      rw [List.mem_singleton.1 ((hm a).1 (List.mem_singleton_self a))]

omit [DecidableEq α] in
/-- A list without repetitions is determined by its rotations and its first element. -/
theorem eq_of_isRotated_cons {a : α} {l l' : List α} (hl : (a :: l).Nodup)
    (h : (a :: l) ~r (a :: l')) : l = l' := by
  obtain ⟨n, hn⟩ := h
  have h0 : (a :: l)[n % (a :: l).length]'(Nat.mod_lt _ (by simp)) = (a :: l)[0] := by
    have := congrArg (fun m => m[0]?) hn
    simp only [List.getElem?_rotate (l := a :: l) (n := n) (m := 0) (by simp), zero_add] at this
    rw [List.getElem?_eq_getElem (Nat.mod_lt _ (by simp))] at this
    simpa using this
  have h1 : n % (a :: l).length = 0 := (List.Nodup.getElem_inj_iff hl).1 h0
  rw [← List.rotate_mod, h1, List.rotate_zero] at hn
  exact (List.cons.inj hn).2

/-- The cycle of the image of a list under an injective map. -/
theorem formPerm_map_apply {f : α → β} (hf : Function.Injective f) {l : List α} (hl : l.Nodup)
    {x : α} (hx : x ∈ l) : (l.map f).formPerm (f x) = f (l.formPerm x) := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
  have hk' : k < (l.map f).length := by rwa [List.length_map]
  have h := List.formPerm_apply_getElem (l.map f) (hl.map hf) k hk'
  rw [List.getElem_map, List.getElem_map] at h
  rw [h, List.formPerm_apply_getElem l hl k hk]
  simp only [List.length_map]

/-- The next entry, after an entry of the first of two lists put one after the other. -/
theorem formPerm_append_left {e : α} {a b : List α} (h : (e :: a ++ b).Nodup) {x : α}
    (hx : x ∈ e :: a) : (e :: a ++ b).formPerm x =
      if (e :: a).formPerm x = e then (e :: b).formPerm e else (e :: a).formPerm x := by
  obtain ⟨ha, hb, hab⟩ := List.nodup_append.1 h
  have hb : (e :: b).Nodup := List.nodup_cons.2 ⟨fun he => hab e List.mem_cons_self e he rfl, hb⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hi' : i < (e :: a ++ b).length := by rw [List.length_append]; omega
  have h1 := List.formPerm_apply_getElem _ h i hi'
  rw [List.getElem_append_left hi] at h1
  rw [h1, List.formPerm_apply_getElem _ ha i hi]
  by_cases hlt : i + 1 < (e :: a).length
  · have hlt' : i + 1 < (e :: a ++ b).length := by rw [List.length_append]; omega
    simp only [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt', List.getElem_append_left hlt]
    refine (if_neg fun he => ?_).symm
    exact absurd ((List.Nodup.getElem_inj_iff ha (hi := hlt) (j := 0) (hj := by simp)).1 he)
      (Nat.succ_ne_zero i)
  · have hi1 : i + 1 = (e :: a).length := by omega
    simp only [hi1, Nat.mod_self, List.getElem_cons_zero, if_true]
    have h0 := List.formPerm_apply_getElem _ hb 0 (by simp)
    rw [List.getElem_cons_zero] at h0
    rw [h0]
    rcases b with - | ⟨c, b⟩
    · simp
    · have hlt' : (e :: a).length < (e :: a ++ c :: b).length := by
        rw [List.length_append, List.length_cons (a := c)]; omega
      simp only [Nat.mod_eq_of_lt hlt']
      rw [List.getElem_append_right le_rfl]
      simp

/-- The next entry, after an entry of the second of two lists put one after the other. -/
theorem formPerm_append_right {e : α} {a b : List α} (h : (e :: a ++ b).Nodup) {x : α}
    (hx : x ∈ b) : (e :: a ++ b).formPerm x = (e :: b).formPerm x := by
  obtain ⟨ha, hb, hab⟩ := List.nodup_append.1 h
  have hb : (e :: b).Nodup := List.nodup_cons.2 ⟨fun he => hab e List.mem_cons_self e he rfl, hb⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hi' : (e :: a).length + i < (e :: a ++ b).length := by rw [List.length_append]; omega
  have h1 := List.formPerm_apply_getElem _ h ((e :: a).length + i) hi'
  have h2 := List.formPerm_apply_getElem _ hb (i + 1) (by simpa using hi)
  rw [List.getElem_append_right (Nat.le_add_right _ _)] at h1
  simp only [Nat.add_sub_cancel_left, List.getElem_cons_succ] at h1 h2
  rw [h1, h2]
  by_cases hlt : i + 1 < b.length
  · have e1 : (i + 1 + 1) % (e :: b).length = i + 1 + 1 := Nat.mod_eq_of_lt (by simpa using hlt)
    have e2 : ((e :: a).length + i + 1) % (e :: a ++ b).length = (e :: a).length + (i + 1) :=
      Nat.mod_eq_of_lt (by rw [List.length_append]; omega)
    simp only [e1, e2, List.getElem_cons_succ]
    rw [List.getElem_append_right (Nat.le_add_right _ _)]
    simp only [Nat.add_sub_cancel_left]
  · have hi1 : i + 1 = b.length := by omega
    have e1 : (i + 1 + 1) % (e :: b).length = 0 := by rw [hi1]; simp
    have e2 : ((e :: a).length + i + 1) % (e :: a ++ b).length = 0 := by
      rw [add_assoc, hi1, List.length_append, Nat.mod_self]
    simp only [e1, e2]
    rfl

omit [DecidableEq α] in
/-- A cycle on a set of three elements numbers them from any given one. -/
theorem existsUnique_pow_eq {σ : Equiv.Perm α} {s : Set α} (hσ : σ.IsCycleOn s) (h3 : s.ncard = 3)
    {a b : α} (ha : a ∈ s) (hb : b ∈ s) : ∃! i : Fin 3, (σ ^ (i : ℕ)) a = b := by
  lift s to Finset α using Set.finite_of_ncard_ne_zero (h3.trans_ne (by decide))
  rw [Set.ncard_coe_finset] at h3
  obtain ⟨k, hk, rfl⟩ := hσ.exists_pow_eq ha hb
  rw [h3] at hk
  refine ⟨⟨k, hk⟩, rfl, fun j hj => Fin.ext ?_⟩
  have := (hσ.pow_apply_eq_pow_apply ha).1 hj
  rw [h3] at this
  exact Nat.ModEq.eq_of_lt_of_lt this j.2 hk

omit [DecidableEq α] in
/-- A cycle on a set of three elements has the third power `1` there. -/
theorem pow_three_apply {σ : Equiv.Perm α} {s : Set α} (hσ : σ.IsCycleOn s) (h3 : s.ncard = 3)
    {a : α} (ha : a ∈ s) : (σ ^ 3) a = a := by
  lift s to Finset α using Set.finite_of_ncard_ne_zero (h3.trans_ne (by decide))
  rw [Set.ncard_coe_finset] at h3
  rw [← h3]
  exact hσ.pow_card_apply ha

end Checks.CyclicList
