/-
Surfaces given by lists of items with any boundary indices.
-/
import Canon.Lemmas.ChainFactorization.Cellular.SurfaceSlots

/-!
# Well formed lists of items

While cells are being glued, their items carry the boundaries of several objects.  A list of items
is *well formed* when it obeys the conditions of a surface that do not mention the objects: each
slot has one end, branes agree along edges, open boundaries lie between branes, and each closed
incoming boundary is alone on a boundary circle without branes.

* `ChainFactorization.CellItem.IsWellFormed`: the conditions.
* `ChainFactorization.CellItem.IsWellFormed.perm`: they do not depend on the order of the items.
* `ChainFactorization.formPerm_eq_of_infix`: the next letter in a cyclic word is the following one.
-/

universe u

namespace ChainFactorization

open List

/-- In a word without repetition the next letter in cyclic order is the one that follows in the
doubled word. -/
theorem formPerm_eq_of_infix {α : Type*} [DecidableEq α] {w : List α} (h : w.Nodup) {x y : α}
    (hi : [x, y] <:+: w ++ w) : w.formPerm x = y := by
  obtain ⟨u, v, huv⟩ := hi
  have hlen := congrArg List.length huv
  simp only [List.length_append, List.length_cons, List.length_nil] at hlen
  have hx : (w ++ w)[u.length]'(by simp; omega) = x := by
    simp only [← huv]
    simp
  have hy : (w ++ w)[u.length + 1]'(by simp; omega) = y := by
    simp only [← huv]
    simp
  have hn : 0 < w.length := by omega
  have key : ∀ i (hi : i < (w ++ w).length),
      (w ++ w)[i] = w[i % w.length]'(Nat.mod_lt _ hn) := by
    intro i hi
    simp only [List.length_append] at hi
    by_cases hiw : i < w.length
    · rw [List.getElem_append_left hiw]
      simp [Nat.mod_eq_of_lt hiw]
    · rw [List.getElem_append_right (by omega)]
      congr 1
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [← hx, ← hy, key, key, List.formPerm_apply_getElem _ h]
  simp only [Nat.mod_add_mod]

/-- Every letter of a word is followed in the doubled word by the next one in cyclic order. -/
theorem infix_formPerm {α : Type*} [DecidableEq α] {w : List α} (h : w.Nodup) {x : α}
    (hx : x ∈ w) : [x, w.formPerm x] <:+: w ++ w := by
  obtain ⟨u, v, rfl⟩ := List.append_of_mem hx
  have step : ∀ y, [x, y] <:+: (u ++ x :: v) ++ (u ++ x :: v) →
      [x, (u ++ x :: v).formPerm x] <:+: (u ++ x :: v) ++ (u ++ x :: v) := fun y hy => by
    rwa [formPerm_eq_of_infix h hy]
  cases v with
  | cons y v => exact step y ⟨u, v ++ (u ++ x :: y :: v), by simp⟩
  | nil =>
    cases u with
    | nil => exact step x ⟨[], [], by simp⟩
    | cons y u => exact step y ⟨y :: u, u ++ [x], by simp⟩

namespace CellItem

variable {L : Type u} {W CI OI OO : Type} (g : List (CellItem L W CI OI OO))

/-- All slots of a list of items. -/
def itemSlots : List ℕ := (g.flatMap word).map Prod.fst

/-- The brane of the corner after a slot. -/
def braneAfter (a : ℕ) : Option L := ((g.flatMap word).lookup a).join

/-- The brane of the corner before a slot. -/
def braneBefore (a : ℕ) : Option L := braneAfter g ((nextSlot g).symm a)

/-- The step along a boundary circle from one corner to the following one. -/
def boundaryStep : Equiv.Perm ℕ := oppositeEnd g * nextSlot g

theorem boundaryStep_apply (a : ℕ) : boundaryStep g a = oppositeEnd g (nextSlot g a) := rfl

theorem braneBefore_nextSlot (a : ℕ) : braneBefore g (nextSlot g a) = braneAfter g a := by
  simp [braneBefore]

/-- The conditions on a list of items to be part of a surface that do not mention the objects. -/
structure IsWellFormed : Prop where
  nodup_slots : (itemSlots g).Nodup
  ends_perm : (g.flatMap ends).Perm (itemSlots g)
  disc_ne_nil : ∀ w, CellItem.disc w ∈ g → w ≠ []
  annulus_ne_nil : ∀ c w, CellItem.annulus c w ∈ g → w ≠ []
  edge_labels : ∀ a b, CellItem.edge a b ∈ g →
    braneAfter g a = braneBefore g b ∧ braneAfter g b = braneBefore g a
  openIn_labels : ∀ o a, CellItem.openIn o a ∈ g →
    braneBefore g a ≠ none ∧ braneAfter g a ≠ none
  openOut_labels : ∀ o a, CellItem.openOut o a ∈ g →
    braneBefore g a ≠ none ∧ braneAfter g a ≠ none
  closedIn_labels : ∀ c a, CellItem.closedIn c a ∈ g →
    braneBefore g a = none ∧ braneAfter g a = none
  closed_face : ∀ a ∈ itemSlots g, braneAfter g a = none →
    ∃ c b, CellItem.closedIn c b ∈ g ∧ (boundaryStep g).SameCycle a b
  closed_face_unique : ∀ c a, CellItem.closedIn c a ∈ g → ∀ c' b, CellItem.closedIn c' b ∈ g →
    (boundaryStep g).SameCycle a b → a = b

variable {g}

/-- The slots, word by word. -/
theorem itemSlots_eq_flatten : itemSlots g = (g.map fun x => x.word.map Prod.fst).flatten := by
  rw [itemSlots, ← List.flatMap_def, List.map_flatMap]

/-- The next slot as a product of cycles of words. -/
theorem nextSlot_eq :
    nextSlot g = ((g.map fun x => x.word.map Prod.fst).map List.formPerm).prod := by
  simp [nextSlot, Function.comp_def]

/-- The opposite slot as a product of cycles of ends. -/
theorem oppositeEnd_eq : oppositeEnd g = ((g.map ends).map List.formPerm).prod := by
  rw [oppositeEnd, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun x _ => flip_eq_formPerm x)

theorem mem_itemSlots {a : ℕ} :
    a ∈ itemSlots g ↔ ∃ x ∈ g, a ∈ x.word.map Prod.fst := by
  simp only [itemSlots_eq_flatten, List.mem_flatten, List.mem_map]
  exact ⟨fun ⟨w, ⟨x, hx, hw⟩, ha⟩ => ⟨x, hx, by simpa [← hw] using ha⟩,
    fun ⟨x, hx, ha⟩ => ⟨_, ⟨x, hx, rfl⟩, by simpa using ha⟩⟩

/-- Next to a slot of no component stands itself. -/
theorem nextSlot_of_notMem {a : ℕ} (h : a ∉ itemSlots g) : nextSlot g a = a := by
  rw [nextSlot_eq]
  exact prod_formPerm_apply_of_notMem (by rwa [← itemSlots_eq_flatten])

/-- The next slot is the next one in the word of the component. -/
theorem nextSlot_of_mem (hn : (itemSlots g).Nodup) {x : CellItem L W CI OI OO} (hx : x ∈ g)
    {a : ℕ} (ha : a ∈ x.word.map Prod.fst) :
    nextSlot g a = (x.word.map Prod.fst).formPerm a := by
  rw [nextSlot_eq]
  exact prod_formPerm_apply_of_mem (by rwa [← itemSlots_eq_flatten])
    (List.mem_map.2 ⟨x, hx, rfl⟩) ha

/-- The words of a list without repeated slots have none. -/
theorem nodup_word (hn : (itemSlots g).Nodup) {x : CellItem L W CI OI OO} (hx : x ∈ g) :
    (x.word.map Prod.fst).Nodup := by
  rw [itemSlots_eq_flatten] at hn
  exact (List.nodup_flatten.1 hn).1 _ (List.mem_map.2 ⟨x, hx, rfl⟩)

/-- The brane after a slot is the one written with it. -/
theorem braneAfter_of_mem (hn : (itemSlots g).Nodup) {x : CellItem L W CI OI OO} (hx : x ∈ g)
    {z : ℕ × Option L} (hz : z ∈ x.word) : braneAfter g z.1 = z.2 := by
  obtain ⟨a, l⟩ := z
  have hm : (a, l) ∈ g.flatMap word := List.mem_flatMap.2 ⟨x, hx, hz⟩
  have h : (g.flatMap word).lookup a = some l := by
    unfold itemSlots at hn
    generalize g.flatMap word = ws at hn hm
    induction ws with
    | nil => cases hm
    | cons q ws ih =>
      obtain ⟨b, m⟩ := q
      rw [List.map_cons, List.nodup_cons] at hn
      rcases List.mem_cons.1 hm with he | hm'
      · cases he
        simp
      · have hne : a ≠ b := fun he => hn.1 (List.mem_map.2 ⟨(a, l), hm', he⟩)
        simp [List.lookup_cons, beq_eq_false_iff_ne.2 hne, ih hn.2 hm']
  simp [braneAfter, h]

namespace IsWellFormed

variable (hg : IsWellFormed g)
include hg

theorem nodup_ends : (g.map ends).flatten.Nodup := by
  rw [← List.flatMap_def]
  exact hg.ends_perm.nodup_iff.2 hg.nodup_slots

theorem exists_end {a : ℕ} (ha : a ∈ itemSlots g) : ∃ x ∈ g, a ∈ x.ends :=
  List.mem_flatMap.1 (hg.ends_perm.mem_iff.2 ha)

theorem end_mem_slots {x} (hx : x ∈ g) {a : ℕ} (ha : a ∈ x.ends) : a ∈ itemSlots g :=
  hg.ends_perm.mem_iff.1 (List.mem_flatMap.2 ⟨x, hx, ha⟩)

/-- A slot has only one end. -/
theorem end_unique {x y : CellItem L W CI OI OO} (hx : x ∈ g) (hy : y ∈ g) {a : ℕ}
    (hax : a ∈ x.ends) (hay : a ∈ y.ends) : x.ends = y.ends := by
  have h := (List.nodup_flatten.1 hg.nodup_ends).2
  by_contra hne
  have hd : Std.Symm (List.Disjoint : List ℕ → List ℕ → Prop) := ⟨fun _ _ => List.Disjoint.symm⟩
  exact h.forall (List.mem_map_of_mem hx) (List.mem_map_of_mem hy) hne hax hay

theorem oppositeEnd_edge {a b : ℕ} (h : CellItem.edge a b ∈ g) :
    oppositeEnd g a = b ∧ oppositeEnd g b = a := by
  have hw : [a, b] ∈ g.map ends := List.mem_map.2 ⟨_, h, rfl⟩
  rw [oppositeEnd_eq, prod_formPerm_apply_of_mem hg.nodup_ends hw List.mem_cons_self,
    prod_formPerm_apply_of_mem hg.nodup_ends hw (List.mem_cons_of_mem a List.mem_cons_self)]
  simp

theorem oppositeEnd_eq_self {x} (hx : x ∈ g) {a : ℕ} (ha : x.ends = [a]) :
    oppositeEnd g a = a := by
  rw [oppositeEnd_eq, prod_formPerm_apply_of_mem hg.nodup_ends (List.mem_map.2 ⟨x, hx, ha⟩)
    List.mem_cons_self, List.formPerm_singleton, Equiv.Perm.one_apply]

theorem oppositeEnd_of_notMem {a : ℕ} (h : a ∉ itemSlots g) : oppositeEnd g a = a := by
  rw [oppositeEnd_eq]
  exact prod_formPerm_apply_of_notMem fun hm =>
    h (hg.ends_perm.mem_iff.1 (by rwa [List.flatMap_def]))

/-- The boundary step fixes what is not a slot. -/
theorem boundaryStep_of_notMem {a : ℕ} (h : a ∉ itemSlots g) : boundaryStep g a = a := by
  rw [boundaryStep_apply, nextSlot_of_notMem h, hg.oppositeEnd_of_notMem h]

/-- The boundary step takes slots to slots. -/
theorem boundaryStep_mem {a : ℕ} (h : a ∈ itemSlots g) : boundaryStep g a ∈ itemSlots g := by
  by_contra hc
  exact hc (by rwa [(boundaryStep g).injective (hg.boundaryStep_of_notMem hc)])

/-- A boundary step from a corner without brane either crosses an edge or stops at a closed
incoming boundary, and ends at a corner without brane. -/
theorem step_of_none {a : ℕ} (ha : a ∈ itemSlots g) (hn : braneAfter g a = none) :
    braneAfter g (boundaryStep g a) = none ∧
      ((∃ p q, CellItem.edge p q ∈ g ∧ (nextSlot g a = p ∨ nextSlot g a = q)) ∨
        ∃ c, CellItem.closedIn c (nextSlot g a) ∈ g) := by
  have hb : braneBefore g (nextSlot g a) = none := (braneBefore_nextSlot g a).trans hn
  have hns : nextSlot g a ∈ itemSlots g := by
    by_contra hc
    exact hc (by rwa [(nextSlot g).injective (nextSlot_of_notMem hc)])
  rw [boundaryStep_apply]
  obtain ⟨x, hx, hax⟩ := hg.exists_end hns
  cases x with
  | edge p q =>
    obtain ⟨hpq, hqp⟩ := hg.oppositeEnd_edge hx
    obtain ⟨h₁, h₂⟩ := hg.edge_labels p q hx
    rcases List.mem_pair.1 hax with h | h
    · refine ⟨?_, Or.inl ⟨p, q, hx, Or.inl h⟩⟩
      rw [h] at hb
      rw [h, hpq, h₂, hb]
    · refine ⟨?_, Or.inl ⟨p, q, hx, Or.inr h⟩⟩
      rw [h] at hb
      rw [h, hqp, h₁, hb]
  | closedIn c p =>
    obtain rfl := List.mem_singleton.1 hax
    rw [hg.oppositeEnd_eq_self hx rfl]
    exact ⟨(hg.closedIn_labels c _ hx).2, Or.inr ⟨c, hx⟩⟩
  | openIn o p =>
    obtain rfl := List.mem_singleton.1 hax
    exact absurd hb (hg.openIn_labels o _ hx).1
  | openOut o p =>
    obtain rfl := List.mem_singleton.1 hax
    exact absurd hb (hg.openOut_labels o _ hx).1
  | freeDisc l => simp [ends] at hax
  | disc w => simp [ends] at hax
  | annulus c w => simp [ends] at hax

end IsWellFormed

/-- Well formed lists may be reordered, keeping next slots, opposite slots and branes. -/
theorem IsWellFormed.perm_data {g g' : List (CellItem L W CI OI OO)} (h : g.Perm g')
    (hg : IsWellFormed g) : nextSlot g' = nextSlot g ∧ oppositeEnd g' = oppositeEnd g ∧
      braneAfter g' = braneAfter g := by
  have hp : (itemSlots g).Perm (itemSlots g') := (h.flatMap_right _).map _
  refine ⟨?_, ?_, funext fun a => ?_⟩
  · rw [nextSlot_eq, nextSlot_eq]
    exact (prod_formPerm_perm (h.map _) (by rw [← itemSlots_eq_flatten]; exact hg.nodup_slots)).symm
  · rw [oppositeEnd_eq, oppositeEnd_eq]
    exact (prod_formPerm_perm (h.map _) hg.nodup_ends).symm
  · by_cases ha : a ∈ itemSlots g
    · obtain ⟨x, hx, hax⟩ := mem_itemSlots.1 ha
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hax
      rw [braneAfter_of_mem hg.nodup_slots hx hz,
        braneAfter_of_mem (hp.nodup_iff.1 hg.nodup_slots) (h.mem_iff.1 hx) hz]
    · have hnone : ∀ g₁ : List (CellItem L W CI OI OO), a ∉ itemSlots g₁ →
          braneAfter g₁ a = none := fun g₁ hn => by
        have : (g₁.flatMap word).lookup a = none := List.lookup_eq_none_iff.2 fun p hp => by
          simp only [bne_iff_ne, ne_eq]
          exact fun he => hn (List.mem_map.2 ⟨p, hp, he.symm⟩)
        simp [braneAfter, this]
      rw [hnone g ha, hnone g' fun hc => ha (hp.mem_iff.2 hc)]

/-- Well formed lists may be reordered. -/
theorem IsWellFormed.perm {g g' : List (CellItem L W CI OI OO)} (h : g.Perm g')
    (hg : IsWellFormed g) : IsWellFormed g' := by
  obtain ⟨hn, ho, hb⟩ := hg.perm_data h
  have hs : boundaryStep g' = boundaryStep g := by rw [boundaryStep, boundaryStep, hn, ho]
  have hbb : braneBefore g' = braneBefore g := funext fun a => by
    rw [braneBefore, braneBefore, hn, hb]
  have hp : (itemSlots g).Perm (itemSlots g') := (h.flatMap_right _).map _
  constructor
  · exact hp.nodup_iff.1 hg.nodup_slots
  · exact ((h.flatMap_right _).symm.trans hg.ends_perm).trans hp
  · exact fun w hw => hg.disc_ne_nil w (h.mem_iff.2 hw)
  · exact fun c w hw => hg.annulus_ne_nil c w (h.mem_iff.2 hw)
  · rw [hb, hbb]; exact fun a b hm => hg.edge_labels a b (h.mem_iff.2 hm)
  · rw [hb, hbb]; exact fun o a hm => hg.openIn_labels o a (h.mem_iff.2 hm)
  · rw [hb, hbb]; exact fun o a hm => hg.openOut_labels o a (h.mem_iff.2 hm)
  · rw [hb, hbb]; exact fun c a hm => hg.closedIn_labels c a (h.mem_iff.2 hm)
  · rw [hb, hs]
    intro a ha hna
    obtain ⟨c, b, hm, hc⟩ := hg.closed_face a (hp.mem_iff.2 ha) hna
    exact ⟨c, b, h.mem_iff.1 hm, hc⟩
  · rw [hs]
    exact fun c a hm c' b hm' => hg.closed_face_unique c a (h.mem_iff.2 hm) c' b (h.mem_iff.2 hm')

end CellItem

end ChainFactorization
