/-
The slots of a surface made of discs and annuli.
-/
import Canon.Lemmas.ChainFactorization.Cellular.FormPerm
import Canon.Lemmas.ChainFactorization.Cellular.Nodal

/-!
# Slots, corners and boundary steps of a surface list

In a surface the cyclic orders of the components and the edges are products of disjoint cycles,
so the next slot, the opposite slot and the branes can be read off item by item.

* `ChainFactorization.CellList.next_eq`, `opposite_eq`: both permutations as products of cycles
  of words.
* `ChainFactorization.CellList.IsNodal.eq_of_mem_ends`: an end lies in one item only.
* `ChainFactorization.CellList.IsNodal.opposite_edge`, `opposite_eq_self`: the opposite slot.
* `ChainFactorization.CellList.IsNodal.faceStep_mem_of_labelAfter_eq_none`: the corners on
  closed incoming circles are stable under the boundary step.
* `ChainFactorization.CellList.IsNodal.of_perm`: a surface stays one when its items are reordered.
-/

universe u

namespace ChainFactorization

variable {L : Type u} {W CI OI OO : Type}

namespace CellItem

/-- The exchange of the ends of an item is the cyclic permutation of its ends. -/
theorem flip_eq_formPerm (x : CellItem L W CI OI OO) : x.flip = x.ends.formPerm := by
  cases x <;> simp [flip, ends]

/-- Renaming slots keeps the degree of an item. -/
@[simp]
theorem degree_mapSlots (d : ℤ) (x : CellItem L W CI OI OO) (f : ℕ → ℕ) :
    (x.mapSlots f).degree d = x.degree d := by
  cases x <;> simp [degree, cellDim, detCount, mapSlots]

end CellItem

namespace CellList

open CellItem

variable {α β : OpenClosedBoundary L} {l : CellList α β}

/-- The next slot is the product of the cycles of the words. -/
theorem next_eq (l : CellList α β) :
    l.next = ((l.map fun x => x.word.map Prod.fst).map List.formPerm).prod := by
  simp [next, nextSlot, Function.comp_def]

/-- The opposite slot is the product of the cycles of the ends. -/
theorem opposite_eq (l : CellList α β) :
    l.opposite = ((l.map CellItem.ends).map List.formPerm).prod := by
  rw [opposite, oppositeEnd, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun x _ => flip_eq_formPerm x)

/-- The slots, word by word. -/
theorem slots_eq_flatten (l : CellList α β) :
    l.slots = (l.map fun x => x.word.map Prod.fst).flatten := by
  rw [slots, ← List.flatMap_def, List.map_flatMap]

/-- A corner that is not a slot carries no brane. -/
theorem labelAfter_eq_none_of_notMem {a : ℕ} (h : a ∉ l.slots) : l.labelAfter a = none := by
  have : (l.flatMap CellItem.word).lookup a = none := by
    rw [List.lookup_eq_none_iff]
    intro p hp
    simp only [bne_iff_ne, ne_eq]
    exact fun he => h (List.mem_map.2 ⟨p, hp, he.symm⟩)
  simp [labelAfter, this]

/-- The brane before the next slot is the brane after the slot. -/
theorem labelBefore_next (a : ℕ) : l.labelBefore (l.next a) = l.labelAfter a := by
  simp [labelBefore]

/-- A slot with an incoming closed boundary is one of the closed incoming slots. -/
theorem mem_closedInSlots {a : ℕ} : a ∈ l.closedInSlots ↔ ∃ c, CellItem.closedIn c a ∈ l := by
  simp only [closedInSlots, List.mem_map, List.mem_filterMap]
  constructor
  · rintro ⟨⟨c, b⟩, ⟨x, hx, hxc⟩, rfl⟩
    cases x <;> simp [CellItem.closedInIndex] at hxc
    obtain ⟨rfl, rfl⟩ := hxc
    exact ⟨_, hx⟩
  · rintro ⟨c, hc⟩
    exact ⟨(c, a), ⟨_, hc, rfl⟩, rfl⟩

namespace IsNodal

variable (hl : l.IsNodal)
include hl

/-- No two ends sit at the same slot. -/
theorem nodup_ends : (l.map CellItem.ends).flatten.Nodup := by
  rw [← List.flatMap_def]
  exact hl.ends_perm.nodup_iff.2 hl.nodup_slots

/-- Every slot is the end of an item. -/
theorem exists_end {a : ℕ} (ha : a ∈ l.slots) : ∃ x ∈ l, a ∈ x.ends :=
  List.mem_flatMap.1 (hl.ends_perm.mem_iff.2 ha)

/-- An end is a slot. -/
theorem end_mem_slots {x} (hx : x ∈ l) {a : ℕ} (ha : a ∈ x.ends) : a ∈ l.slots :=
  hl.ends_perm.mem_iff.1 (List.mem_flatMap.2 ⟨x, hx, ha⟩)

/-- Two items that meet at an end are equal. -/
theorem eq_of_mem_ends {x y} (hx : x ∈ l) (hy : y ∈ l) {a : ℕ} (hxa : a ∈ x.ends)
    (hya : a ∈ y.ends) : x = y := by
  by_contra hne
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hx
  have hn := hl.nodup_ends
  simp only [List.map_append, List.map_cons, List.flatten_append, List.flatten_cons] at hn
  have hxy := (List.nodup_append.1 (List.nodup_append.1 hn).2.1).2.2
  rcases List.mem_append.1 hy with h | h
  · exact (List.nodup_append.1 hn).2.2 a (List.mem_flatten.2 ⟨_, List.mem_map_of_mem h, hya⟩) a
      (List.mem_append_left _ hxa) rfl
  · rcases List.mem_cons.1 h with h | h
    · exact hne h.symm
    · exact hxy a hxa a (List.mem_flatten.2 ⟨_, List.mem_map_of_mem h, hya⟩) rfl

/-- The two ends of an edge are opposite. -/
theorem opposite_edge {a b : ℕ} (h : CellItem.edge a b ∈ l) :
    l.opposite a = b ∧ l.opposite b = a := by
  have hw : [a, b] ∈ l.map CellItem.ends := List.mem_map.2 ⟨_, h, rfl⟩
  rw [opposite_eq, prod_formPerm_apply_of_mem hl.nodup_ends hw List.mem_cons_self,
    prod_formPerm_apply_of_mem hl.nodup_ends hw (List.mem_cons_of_mem a List.mem_cons_self)]
  simp

/-- A slot that is the only end of its item, a boundary, is its own opposite. -/
theorem opposite_eq_self {x} (hx : x ∈ l) {a : ℕ} (ha : x.ends = [a]) : l.opposite a = a := by
  rw [opposite_eq, prod_formPerm_apply_of_mem hl.nodup_ends (List.mem_map.2 ⟨x, hx, ha⟩)
    List.mem_cons_self, List.formPerm_singleton, Equiv.Perm.one_apply]

/-- The next slot of a slot is a slot. -/
theorem next_mem_slots {a : ℕ} (ha : a ∈ l.slots) : l.next a ∈ l.slots := by
  rw [slots_eq_flatten] at ha ⊢
  obtain ⟨w, hw, hxw⟩ := List.mem_flatten.1 ha
  have hn := hl.nodup_slots
  rw [slots_eq_flatten] at hn
  exact List.mem_flatten.2 ⟨w, hw, next_eq l ▸ prod_formPerm_apply_mem hn hw hxw⟩

/-- After a corner without brane the boundary runs through an edge or sits at an incoming closed
boundary, and then reaches a corner without brane again. -/
theorem faceStep_mem_of_labelAfter_eq_none {a : ℕ} (ha : a ∈ l.slots)
    (hn : l.labelAfter a = none) :
    (l.faceStep a ∈ l.slots ∧ l.labelAfter (l.faceStep a) = none) ∧
      ∀ o, CellItem.openOut o (l.next a) ∉ l := by
  have hb : l.labelBefore (l.next a) = none := (labelBefore_next a).trans hn
  have hns := hl.next_mem_slots ha
  refine ⟨?_, fun o ho => by simp [(hl.openOut_labels o _ ho).1] at hb⟩
  rw [faceStep, Equiv.Perm.mul_apply]
  obtain ⟨x, hx, hax⟩ := hl.exists_end hns
  cases x with
  | edge p q =>
    obtain ⟨hpq, hqp⟩ := hl.opposite_edge hx
    obtain ⟨h₁, h₂⟩ := hl.edge_labels p q hx
    rcases List.mem_pair.1 hax with h | h <;> rw [h] at hb ⊢
    · rw [hpq]
      exact ⟨hl.end_mem_slots hx (by simp [CellItem.ends]), h₂.trans hb⟩
    · rw [hqp]
      exact ⟨hl.end_mem_slots hx (by simp [CellItem.ends]), h₁.trans hb⟩
  | closedIn c p =>
    obtain rfl := List.mem_singleton.1 hax
    rw [hl.opposite_eq_self hx rfl]
    exact ⟨hns, (hl.closedIn_labels c _ hx).2⟩
  | openIn o p =>
    obtain rfl := List.mem_singleton.1 hax
    simp [(hl.openIn_labels o _ hx).1] at hb
  | openOut o p =>
    obtain rfl := List.mem_singleton.1 hax
    simp [(hl.openOut_labels o _ hx).1] at hb
  | freeDisc l => simp [CellItem.ends] at hax
  | disc w => simp [CellItem.ends] at hax
  | annulus c w => simp [CellItem.ends] at hax

/-- Without incoming closed boundaries every corner carries a brane. -/
theorem labelAfter_ne_none (hα : α.numClosed = 0) {a : ℕ} (ha : a ∈ l.slots) :
    l.labelAfter a ≠ none := by
  intro hn
  obtain ⟨b, hb, -⟩ := hl.closed_face a ha hn
  obtain ⟨c, -⟩ := mem_closedInSlots.1 hb
  exact (Fin.cast hα c).elim0

end IsNodal

/-- Lookup does not depend on the order when the keys are distinct. -/
theorem lookup_eq_of_perm {A B : Type*} [BEq A] [LawfulBEq A] {l l' : List (A × B)}
    (h : l.Perm l') (hn : (l.map Prod.fst).Nodup) (a : A) : l.lookup a = l'.lookup a := by
  induction h with
  | nil => rfl
  | cons x _ ih =>
    obtain ⟨k, v⟩ := x
    simp only [List.map_cons, List.nodup_cons] at hn
    simp [List.lookup_cons, ih hn.2]
  | swap x y l =>
    obtain ⟨k, v⟩ := x
    obtain ⟨k', v'⟩ := y
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hn
    rcases eq_or_ne a k with rfl | hx
    · simp [List.lookup_cons, beq_false_of_ne (Ne.symm hn.1.1)]
    · simp [List.lookup_cons, beq_false_of_ne hx]
  | trans h₁ _ ih₁ ih₂ => exact (ih₁ hn).trans (ih₂ ((h₁.map _).nodup_iff.1 hn))

/-- Reordering the items of a surface gives a surface. -/
theorem IsNodal.of_perm {l' : CellList α β} (hl : l.IsNodal) (p : l.Perm l') : l'.IsNodal := by
  have hw := p.flatMap_right CellItem.word
  have hs : l.slots.Perm l'.slots := hw.map _
  have hnext : l'.next = l.next := by
    rw [next_eq, next_eq]
    refine prod_formPerm_perm (p.symm.map _) ?_
    rw [← slots_eq_flatten]
    exact hs.nodup_iff.1 hl.nodup_slots
  have hopp : l'.opposite = l.opposite := by
    rw [opposite_eq, opposite_eq]
    refine prod_formPerm_perm (p.symm.map _) ?_
    exact (p.map _).flatten.nodup_iff.1 hl.nodup_ends
  have hlab : ∀ a, l'.labelAfter a = l.labelAfter a := fun a => by
    rw [labelAfter, labelAfter, lookup_eq_of_perm hw hl.nodup_slots a]
  have hbef : ∀ a, l'.labelBefore a = l.labelBefore a := fun a => by
    rw [labelBefore, labelBefore, hlab, hnext]
  have hface : l'.faceStep = l.faceStep := by rw [faceStep, faceStep, hopp, hnext]
  have hcl : ∀ a, a ∈ l'.closedInSlots ↔ a ∈ l.closedInSlots := fun a =>
    ((p.filterMap _).map _).symm.mem_iff
  exact ⟨hs.nodup_iff.1 hl.nodup_slots, ((p.flatMap_right _).symm.trans hl.ends_perm).trans hs,
    (p.filterMap _).symm.trans hl.annulus_perm, ((p.filterMap _).map _).symm.trans hl.closedIn_perm,
    ((p.filterMap _).map _).symm.trans hl.openIn_perm,
    ((p.filterMap _).map _).symm.trans hl.openOut_perm, fun w h => hl.disc_ne_nil w (p.mem_iff.2 h),
    fun c w h => hl.annulus_ne_nil c w (p.mem_iff.2 h), fun a b h => by
      simpa only [hlab, hbef] using hl.edge_labels a b (p.mem_iff.2 h), fun o a h => by
      simpa only [hlab, hbef] using hl.openIn_labels o a (p.mem_iff.2 h), fun o a h => by
      simpa only [hlab, hbef] using hl.openOut_labels o a (p.mem_iff.2 h), fun c a h => by
      simpa only [hlab, hbef] using hl.closedIn_labels c a (p.mem_iff.2 h), fun a ha hn => by
      obtain ⟨b, hb, hab⟩ := hl.closed_face a (hs.mem_iff.2 ha) ((hlab a).symm.trans hn)
      exact ⟨b, (hcl b).2 hb, hface ▸ hab⟩, fun a ha b hb hab =>
      hl.closed_face_unique a ((hcl a).1 ha) b ((hcl b).1 hb) (hface ▸ hab)⟩

end CellList

end ChainFactorization
