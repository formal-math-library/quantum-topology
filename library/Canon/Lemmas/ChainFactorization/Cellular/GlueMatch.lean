/-
A joined pair of surfaces inside a larger list.
-/
import Canon.Lemmas.ChainFactorization.Cellular.ClosedGlueSurface
import Canon.Lemmas.ChainFactorization.Cellular.GlueStates

/-!
# A joined pair inside a larger list

When all items of a well formed pair of cells, open boundaries joined, occur in a well formed
larger list, the circles of the pair and the room along them are those of the larger list.  So
gluing the closed boundaries of two surfaces matches gluing their circles in the larger list.

* `ChainFactorization.PairEmbedding.cornersOf_item`: the corners of a circle.
* `ChainFactorization.PairEmbedding.IsMatch.of_joinOpen`: the start of the matching.
* `ChainFactorization.PairEmbedding.IsMatch.forall₂_glueTerms`: the terms of the composite.
-/

universe u

namespace ChainFactorization

open CellItem CellList

variable {L : Type u} {W CI OI OO : Type}

/-- The same room before and after joining. -/
theorem hasRoom_joinOpen {α β γ : OpenClosedBoundary L} (g : List (PairItem α β γ)) (x : ℕ) :
    hasRoom (joinOpen g) x = hasRoom g x := by
  rw [hasRoom, hasRoom, joinOpen, List.any_filterMap]
  refine List.any_congr rfl fun y => ?_
  rcases y with l | w | ⟨c, w⟩ | ⟨a, b⟩ | ⟨c, a⟩ | ⟨o | o, a⟩ | ⟨o | o, a⟩
  case openOut.inr =>
    cases hl : (g.filterMap CellItem.openInIndex).lookup (Sum.inr o) <;>
      simp [hl, CellItem.isStable]
  all_goals simp [CellItem.isStable]

namespace PairEmbedding

variable {α β γ : OpenClosedBoundary L} {E : PairEmbedding α β γ W CI OI OO}
  {g : List (PairItem α β γ)} {G : List (CellItem L W CI OI OO)}
  (hg : IsWellFormed g) (hG : IsWellFormed G)
  (hsub : ∀ x ∈ g, ∀ y, E.item x = some y → y ∈ G)
include hg hG hsub

/-- The steps along circles are those of the pair, renamed. -/
theorem boundaryStep_item {a : ℕ} (ha : a ∈ itemSlots g) (hn : braneAfter g a = none) :
    boundaryStep G (E.slot a) = E.slot (boundaryStep g a) := by
  obtain ⟨x, hx, hax⟩ := mem_itemSlots.1 ha
  obtain ⟨y, hy, hyw⟩ := exists_embed_of_word (φ := E.slot) (fW := E.annulus) (fCI := E.closed)
    (fIn := E.openIn) (fOut := E.openOut) (x := x) (fun e => by simp [e] at hax)
  have hw : y.word.map Prod.fst = (x.word.map Prod.fst).map E.slot := by
    simp [hyw, Function.comp_def]
  have hnext : nextSlot G (E.slot a) = E.slot (nextSlot g a) := by
    rw [nextSlot_of_mem hG.nodup_slots (hsub x hx y hy) (by rw [hw]; exact List.mem_map_of_mem hax),
      hw, formPerm_map_apply E.slot_injective, nextSlot_of_mem hg.nodup_slots hx hax]
  have hend : ∀ {u : PairItem α β γ} {v : CellItem L W CI OI OO}, u ∈ g → E.item u = some v →
      v.ends = u.ends.map E.slot → nextSlot g a ∈ u.ends →
      oppositeEnd G (E.slot (nextSlot g a)) = E.slot (oppositeEnd g (nextSlot g a)) := by
    intro u v hu hv hve he
    rw [oppositeEnd_of_mem_ends hG.nodup_ends (hsub u hu v hv)
        (by rw [hve]; exact List.mem_map_of_mem he), hve, formPerm_map_apply E.slot_injective,
      oppositeEnd_of_mem_ends hg.nodup_ends hu he]
  rw [boundaryStep_apply, boundaryStep_apply, hnext]
  rcases (hg.step_of_none ha hn).2 with ⟨p, q, hpq, hs⟩ | ⟨c, hc⟩
  · exact hend hpq (v := .edge (E.slot p) (E.slot q)) rfl rfl (by simpa [CellItem.ends] using hs)
  · exact hend hc (v := .closedIn (E.closed c) (E.slot (nextSlot g a))) rfl rfl List.mem_cons_self

/-- **The corners of a circle of the pair**, renamed. -/
theorem cornersOf_item {s : ℕ} (hs : s ∈ itemSlots g) (hn : braneAfter g s = none) {C : List ℕ}
    (hC : IsCircleList (boundaryStep g) s C) :
    cornersOf G (E.slot s) = C.map E.slot := by
  have hP : ∀ x ∈ C, x ∈ itemSlots g ∧ braneAfter g x = none :=
    hC.forall_mem ⟨hs, hn⟩ fun x hx => ⟨hg.boundaryStep_mem hx.1, (hg.step_of_none hx.1 hx.2).1⟩
  have hsG : E.slot s ∈ itemSlots G := by
    obtain ⟨x, hx, hsx⟩ := mem_itemSlots.1 hs
    obtain ⟨y, hy, hyw⟩ := exists_embed_of_word (φ := E.slot) (fW := E.annulus) (fCI := E.closed)
      (fIn := E.openIn) (fOut := E.openOut) (x := x) (fun e => by simp [e] at hsx)
    refine mem_itemSlots.2 ⟨y, hsub x hx y hy, ?_⟩
    rw [show y.word.map Prod.fst = (x.word.map Prod.fst).map E.slot by
      simp [hyw, Function.comp_def]]
    exact List.mem_map_of_mem hsx
  obtain ⟨C', rfl⟩ := hC.head
  refine (isCircleList_cornersOf hG hsG).eq
    ⟨⟨C'.map E.slot, rfl⟩, hC.nodup.map E.slot_injective, fun x hx => ?_⟩
  obtain ⟨x, hx', rfl⟩ := List.mem_map.1 hx
  rw [boundaryStep_item hg hG hsub (hP x hx').1 (hP x hx').2, hC.step x hx',
    formPerm_map_apply E.slot_injective]

/-- Room at a slot of the pair. -/
theorem hasRoom_item {x : ℕ} (hx : x ∈ itemSlots g) : hasRoom G (E.slot x) = hasRoom g x := by
  obtain ⟨u, hu, hxu⟩ := mem_itemSlots.1 hx
  obtain ⟨v, hv, hvw⟩ := exists_embed_of_word (φ := E.slot) (fW := E.annulus) (fCI := E.closed)
    (fIn := E.openIn) (fOut := E.openOut) (x := u) (fun e => by simp [e] at hxu)
  have hxv : E.slot x ∈ v.word.map Prod.fst := by
    rw [show v.word.map Prod.fst = (u.word.map Prod.fst).map E.slot by
      simp [hvw, Function.comp_def]]
    exact List.mem_map_of_mem hxu
  rw [hasRoom_of_mem hG.nodup_slots (hsub u hu v hv) hxv, hasRoom_of_mem hg.nodup_slots hu hxu]
  cases u <;> simp [CellItem.word] at hxu <;> simp [CellItem.embed] at hv <;> subst hv <;>
    simp [CellItem.isStable]

end PairEmbedding

namespace PairEmbedding

variable {α β γ : OpenClosedBoundary L} {E : PairEmbedding α β γ W CI OI OO}
  [DecidableEq W] [DecidableEq CI] {l : CellList α β} {r : CellList β γ}
  (hl : l.IsNodal) (hr : r.IsNodal) {D : List (W × CI)}
  {front back G : List (CellItem L W CI OI OO)}

include hl hr in
/-- A circle of two surfaces inside a larger list has the slot, the corners and the room of the
pair. -/
theorem exists_circle_data (hsub : ∀ x ∈ joinOpen (pairList l r), ∀ y, E.item x = some y → y ∈ G)
    {c : Fin β.numClosed} (ht : HasCircle (E.tag c) G) :
    ∃ s, ((pairList l r).filterMap CellItem.closedInIndex).lookup (.inr c) = some s ∧
      slotAt G (E.tag c).2 = E.slot s ∧
      cornersOf G (E.slot s) = (circleCorners (pairList l r) s).map E.slot ∧
      ∀ x ∈ circleCorners (pairList l r) s, hasRoom G (E.slot x) =
        (pairList l r).any fun y => y.isStable && y.word.any fun z => z.1 = x := by
  have hst := isGlueState_joinOpen hl hr
  obtain ⟨z, hz, hzc⟩ := List.mem_map.1
    (hst.closedIn_perm.mem_iff.2 (List.mem_append_right _
      (List.mem_map_of_mem (List.mem_finRange c))))
  obtain ⟨c', s⟩ := z
  obtain ⟨u, hu, huc⟩ := List.mem_filterMap.1 hz
  obtain rfl : u = CellItem.closedIn c' s := by
    cases u <;> simp [CellItem.closedInIndex] at huc
    obtain ⟨rfl, rfl⟩ := huc
    rfl
  simp only at hzc
  subst hzc
  have hlk := lookup_of_mem_closedIn hr (hst.closedIn_mem c s hu)
  have hslot : s ∈ itemSlots (joinOpen (pairList l r)) :=
    hst.wellFormed.end_mem_slots hu List.mem_cons_self
  have hbr := (hst.wellFormed.closedIn_labels _ s hu).2
  have hcirc := hst.circle c (List.mem_finRange c) s hlk
  refine ⟨s, hlk, ?_, cornersOf_item hst.wellFormed ht.wellFormed hsub hslot hbr hcirc,
    fun x hx => ?_⟩
  · have hm := hsub _ hu (.closedIn (E.closed (.inr c)) (E.slot s)) rfl
    rcases ht.cases_mem hm with e | e | e
    · cases e
    · exact (CellItem.closedIn.inj e).2.symm
    · simp [offCircle, tag, CellItem.annulusIndex, CellItem.closedInIndex] at e
  · rw [hasRoom_item hst.wellFormed ht.wellFormed hsub
      (hcirc.forall_mem (P := (· ∈ itemSlots (joinOpen (pairList l r)))) hslot
        (fun x hx => hst.wellFormed.boundaryStep_mem hx) x hx), hasRoom_joinOpen]
    rfl

include hl hr in
/-- The corners of a circle of two surfaces are renamed slots of the second. -/
theorem exists_of_mem_corners (hsub : ∀ x ∈ joinOpen (pairList l r), ∀ y, E.item x = some y → y ∈ G)
    {c : Fin β.numClosed} (ht : HasCircle (E.tag c) G) {x : ℕ}
    (hx : x ∈ cornersOf G (slotAt G (E.tag c).2)) : ∃ b, x = E.slot (2 * b + 1) := by
  obtain ⟨s, hlk, hs, hC, -⟩ := exists_circle_data hl hr hsub ht
  rw [hs, hC] at hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  obtain ⟨b, hb⟩ := odd_of_mem_circleCorners hlk hy
  exact ⟨b, by rw [hb]⟩

include hl hr in
/-- **The start of gluing a pair inside a larger list.** -/
theorem IsMatch.of_joinOpen (hstack : IsStack ((List.finRange β.numClosed).map E.tag) [] G)
    {p : CellItem L W CI OI OO → Bool}
    (hp : ∀ y f, p (y.modifyWord f) = p y)
    (hkeep : G.filter p = front ++ (joinOpen (pairList l r)).filterMap E.item ++ back)
    (hthin : ∀ y ∈ G, p y = false → IsThin D G y)
    (hout : ∀ y ∈ front ++ back, ∀ c : Fin β.numClosed, offCircle (E.tag c) y = true ∧
      ∀ z ∈ y.word, z.1 ∉ cornersOf G (slotAt G (E.tag c).2))
    (hkept : ∀ y ∈ joinOpen (pairList l r), ∀ o b, y = CellItem.openOut o b →
      (E.openOut o).isSome)
    (hdist : ∀ t ∈ D, ∀ c : Fin β.numClosed, t.1 ≠ (E.tag c).1 ∧ t.2 ≠ (E.tag c).2) :
    E.IsMatch (pairList l r) (List.finRange β.numClosed) D front back (joinOpen (pairList l r))
      G := by
  have hsub : ∀ x ∈ joinOpen (pairList l r), ∀ y, E.item x = some y → y ∈ G := fun x hx y hy => by
    refine (List.mem_filter.1 (?_ : y ∈ G.filter p)).1
    rw [hkeep]
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_filterMap.2 ⟨x, hx, hy⟩))
  exact ⟨hstack, ⟨p, hp, hkeep, hthin⟩, fun y hy c _ => hout y hy c, hkept,
    fun c hc => exists_circle_data hl hr hsub
      (hstack.circle _ (List.mem_append_left _ (List.mem_map_of_mem hc))),
    fun t ht c _ => hdist t ht c⟩

include hl hr in
/-- **The terms of a composite match gluing the circles.** -/
theorem IsMatch.forall₂_glueTerms
    (h : E.IsMatch (pairList l r) (List.finRange β.numClosed) D front back
      (joinOpen (pairList l r)) G) (d : ℤ) :
    List.Forall₂ (fun (t : ℤ × CellList α γ) G' => ∃ g : List (PairItem α β γ),
        t.2 = g.filterMap lowerItem ∧ IsGlueState l r [] g ∧
        E.IsMatch (pairList l r) [] (((List.finRange β.numClosed).map E.tag).reverse ++ D)
          front back g G' ∧
        g.filterMap CellItem.openInIndex =
          (joinOpen (pairList l r)).filterMap CellItem.openInIndex ∧
        (t.1 : ZMod 2) = markerParity (itemLetters d G) + markerParity (itemLetters d G') +
          (β.numClosed : ℕ))
      (glueTerms d l r) (glueCircles ((List.finRange β.numClosed).map E.tag) G) := by
  have hstate := IsGlueState.foldl hr (d := d) (k := itemsDegree d (joinOpen (pairList l r)))
    (List.finRange β.numClosed) [((0 : ℤ), joinOpen (pairList l r))] (List.nodup_finRange _)
    fun t ht => by
      obtain rfl := List.mem_singleton.1 ht
      exact ⟨isGlueState_joinOpen hl hr, rfl⟩
  rw [glueTerms, List.forall₂_map_left_iff]
  refine List.Forall₂.imp (fun t G' hR => ?_)
    ((List.forall₂_and_left _ _).2 ⟨fun t ht => (hstate t ht).1, h.foldl d 0⟩)
  obtain ⟨hs, hM, hop, he⟩ := hR
  refine ⟨t.2, rfl, hs, hM, hop, ?_⟩
  rw [he, List.length_finRange, Int.cast_zero, zero_add]

end PairEmbedding

end ChainFactorization
