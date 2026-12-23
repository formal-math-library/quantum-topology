/-
Both composites of three cells as gluings of circles of one list.
-/
import Canon.Lemmas.ChainFactorization.Cellular.TripleGlue

/-!
# Composites of three cells as glued circles

Let the circles of three surfaces form a stack.  The terms of composing the first two and then the
third are the lists got by gluing the circles at `β` and then those at `γ`; the other bracketing
gives those of the opposite order with the slots renamed.  Both exponents are the change of the
parity of the markers plus the number of circles.

* `ChainFactorization.CellList.forall₂_glueTerms_left`: gluing the first two cells first.
* `ChainFactorization.CellList.forall₂_glueTerms_right`: gluing the last two cells first.
-/

universe u

namespace ChainFactorization

open CellItem CellList

variable {L : Type u} {W CI OI OO : Type} [DecidableEq W] [DecidableEq CI]

/-- Related lists are related entry by entry, as entries of their lists. -/
theorem forall₂_mem {A B : Type*} {R : A → B → Prop} {l : List A} {l' : List B}
    (h : List.Forall₂ R l l') : List.Forall₂ (fun a b => R a b ∧ b ∈ l') l l' := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hab _ ih =>
    exact List.Forall₂.cons ⟨hab, List.mem_cons_self⟩
      (ih.imp fun _ _ h => ⟨h.1, List.mem_cons_of_mem _ h.2⟩)

namespace IsStack

variable {ts ts' us us' : List (W × CI)} {G G' : List (CellItem L W CI OI OO)}

/-- The first family alone. -/
theorem inner (h : IsStack ts us G) : IsStack ts [] G :=
  ⟨fun t ht => h.circle t (List.mem_append_left _ (by simpa using ht)),
    by simpa using (List.pairwise_append.1 h.distinct).1, h.off_inner, fun u hu => by simp at hu⟩

/-- The second family alone. -/
theorem outer (h : IsStack ts us G) : IsStack us [] G :=
  ⟨fun t ht => h.circle t (List.mem_append_right _ (by simpa using ht)),
    by simpa using (List.pairwise_append.1 h.distinct).2.1,
    fun t ht u hu => h.off_outer t ht u (List.mem_append_right _ hu), fun u hu => by simp at hu⟩

/-- Gluing some circles of the first family keeps the stack. -/
theorem glueCircles_inner (h : IsStack (ts ++ ts') us G) (hG : G' ∈ glueCircles ts G) :
    IsStack ts' us G' := by
  induction ts generalizing G with
  | nil =>
    obtain rfl := List.mem_singleton.1 hG
    exact h
  | cons t ts ih =>
    rw [glueCircles_cons] at hG
    obtain ⟨H, hH, hG⟩ := List.mem_flatMap.1 hG
    exact ih (h.glue_inner hH) hG

/-- Gluing some circles of the second family keeps the stack. -/
theorem glueCircles_outer (h : IsStack ts (us ++ us') G) (hG : G' ∈ glueCircles us G) :
    IsStack ts us' G' := by
  induction us generalizing G with
  | nil =>
    obtain rfl := List.mem_singleton.1 hG
    exact h
  | cons u us ih =>
    rw [glueCircles_cons] at hG
    obtain ⟨H, hH, hG⟩ := List.mem_flatMap.1 hG
    exact ih (h.glue_outer hH) hG

end IsStack

namespace CellList

variable {α β γ δ : OpenClosedBoundary L} {l : CellList α β} {r : CellList β γ} {s : CellList γ δ}

/-- The circles at `β`. -/
def circlesLeft (α β γ δ : OpenClosedBoundary L) :
    List (((Fin δ.numClosed ⊕ Fin β.numClosed) ⊕ Fin γ.numClosed) ×
      ((Fin α.numClosed ⊕ Fin β.numClosed) ⊕ Fin γ.numClosed)) :=
  (List.finRange β.numClosed).map (circleLeft α δ)

/-- The circles at `γ`. -/
def circlesRight (α β γ δ : OpenClosedBoundary L) :
    List (((Fin δ.numClosed ⊕ Fin β.numClosed) ⊕ Fin γ.numClosed) ×
      ((Fin α.numClosed ⊕ Fin β.numClosed) ⊕ Fin γ.numClosed)) :=
  (List.finRange γ.numClosed).map (circleRight α β δ)

/-- Outgoing boundaries left by joining are kept when those of the composite are. -/
theorem kept_joinOpen {W CI OI OO : Type} {E : PairEmbedding α β γ W CI OI OO} (hr : r.IsNodal)
    (hE : ∀ o, (E.openOut (.inl o)).isSome) :
    ∀ y ∈ joinOpen (pairList l r), ∀ o b, y = CellItem.openOut o b → (E.openOut o).isSome := by
  intro y hy o b e
  subst e
  rcases o with o | o
  · exact hE o
  · rcases mem_joinOpen hy with ⟨-, -, h⟩ | ⟨_, _, _, e, -⟩
    · have h' := h o b rfl
      rw [lookup_openInIndex_pairList, Option.map_eq_none_iff] at h'
      have := hr.isSome_inSlot o
      simp [h'] at this
    · simp at e

/-- Thin annuli of glued circles are forgotten. -/
theorem filterMap_lowerTriple_filter {p : TripleItem α β γ δ → Bool}
    {D : List (((Fin δ.numClosed ⊕ Fin β.numClosed) ⊕ Fin γ.numClosed) ×
      ((Fin α.numClosed ⊕ Fin β.numClosed) ⊕ Fin γ.numClosed))}
    {F : List (TripleItem α β γ δ)} (hthin : ∀ y ∈ F, p y = false → PairEmbedding.IsThin D F y)
    (hD : ∀ t ∈ D, t ∈ circlesLeft α β γ δ ∨ t ∈ circlesRight α β γ δ) :
    F.filterMap lowerTriple = (F.filter p).filterMap lowerTriple := by
  rw [List.filterMap_filter]
  refine List.filterMap_congr fun y hy => ?_
  cases hp : p y with
  | true => rfl
  | false =>
    obtain ⟨t, ht, -, -, rfl | rfl⟩ := hthin y hy hp <;>
      rcases hD t ht with h | h <;> obtain ⟨c, -, rfl⟩ := List.mem_map.1 h <;> rfl

variable (hl : l.IsNodal) (hr : r.IsNodal) (hs : s.IsNodal)
  (h : IsStack (circlesLeft α β γ δ) (circlesRight α β γ δ) (tripleList l r s)) (d : ℤ)
include hl hr hs h

/-- **Gluing the first two cells first.** -/
theorem forall₂_glueTerms_left :
    List.Forall₂ (fun (t : ℤ × CellList α δ) F => t.2 = F.filterMap lowerTriple ∧
        (t.1 : ZMod 2) = markerParity (itemLetters d (tripleList l r s)) +
          markerParity (itemLetters d F) + ((β.numClosed + γ.numClosed : ℕ) : ZMod 2))
      ((glueTerms d l r).flatMap fun t => (glueTerms d t.2 s).map fun u => (t.1 + u.1, u.2))
      (glueCircles (circlesLeft α β γ δ ++ circlesRight α β γ δ) (tripleList l r s)) := by
  rw [glueCircles_append]
  have hsub : ∀ x ∈ joinOpen (pairList l r), ∀ y, (embedPairLeft α s).item x = some y →
      y ∈ tripleList l r s := fun x hx y hy =>
    List.mem_append_right _ (List.mem_filterMap.2 ⟨x, hx, hy⟩)
  have hout : ∀ y ∈ (pairList ([] : CellList α γ) s).filterMap (embedComposite α β s).item ++ [],
      ∀ c : Fin β.numClosed, offCircle ((embedPairLeft α s).tag c) y = true ∧
        ∀ z ∈ y.word, z.1 ∉ cornersOf (tripleList l r s)
          (slotAt (tripleList l r s) ((embedPairLeft α s).tag c).2) := by
    intro y hy c
    rw [List.append_nil, pairList, List.map_nil, List.append_nil, List.filterMap_map] at hy
    obtain ⟨x, -, hxy⟩ := List.mem_filterMap.1 hy
    have ht : HasCircle ((embedPairLeft α s).tag c) (tripleList l r s) :=
      h.circle _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange c)))
    refine ⟨?_, fun z hz hm => ?_⟩
    · cases x <;> simp [PairEmbedding.item, CellItem.embed, mapSlots, mapIndex,
        embedComposite] at hxy <;> subst hxy <;>
        simp [offCircle, PairEmbedding.tag, embedPairLeft, CellItem.annulusIndex,
          CellItem.closedInIndex]
    · obtain ⟨b, hb⟩ := PairEmbedding.exists_of_mem_corners hl hr hsub ht hm
      cases x <;> simp [PairEmbedding.item, CellItem.embed, mapSlots, mapIndex,
        embedComposite] at hxy <;> subst hxy <;> simp [CellItem.word] at hz
      all_goals
        obtain ⟨a, _, _, rfl⟩ := hz
        simp [embedPairLeft] at hb
        omega
  have M1 := PairEmbedding.IsMatch.of_joinOpen (E := embedPairLeft α s) hl hr (D := [])
    h.inner (p := fun _ => true) (fun _ _ => rfl)
    (front := (pairList ([] : CellList α γ) s).filterMap (embedComposite α β s).item) (back := [])
    (by rw [List.filter_eq_self.2 fun _ _ => rfl, List.append_nil]; rfl)
    (fun _ _ e => by simp at e) hout
    (kept_joinOpen hr fun o => by simpa [embedPairLeft] using hs.isSome_inSlot o)
    (fun _ ht => by simp at ht)
  refine forall₂_flatMap (forall₂_mem (M1.forall₂_glueTerms hl hr d)) fun t G₁ hR => ?_
  obtain ⟨⟨g, hg, hst, hM, -, he⟩, hG₁⟩ := hR
  have ht : CellList.IsNodal t.2 := hg ▸ (hst.isNodal (d := d)).1
  obtain ⟨p, hp, hkeep, hthin⟩ := hM.keep
  have hstack : IsStack (circlesRight α β γ δ) [] G₁ :=
    (IsStack.glueCircles_inner (ts' := []) (by rw [List.append_nil]; exact h) hG₁).outer
  have M2 := PairEmbedding.IsMatch.of_joinOpen (E := embedComposite α β s) ht hs
    (D := (circlesLeft α β γ δ).reverse ++ []) hstack hp (front := []) (back := [])
    (by
      rw [hkeep, PairEmbedding.filterMap_joinOpen _ _ _ (fun _ => rfl) (fun _ => rfl), hg,
        filterMap_composite_left hst.isLowered]
      simp)
    hthin (fun _ hy => by simp at hy)
    (kept_joinOpen hs fun o => rfl)
    (fun u hu c => by
      rw [List.append_nil, List.mem_reverse] at hu
      obtain ⟨c', -, rfl⟩ := List.mem_map.1 hu
      simp [circleLeft, PairEmbedding.tag, embedComposite])
  rw [List.forall₂_map_left_iff]
  refine (M2.forall₂_glueTerms ht hs d).imp fun u F hR' => ?_
  obtain ⟨g', hg', hst', hM', -, he'⟩ := hR'
  obtain ⟨p', -, hkeep', hthin'⟩ := hM'.keep
  refine ⟨?_, ?_⟩
  · rw [filterMap_lowerTriple_filter hthin' (fun x hx => ?_), hkeep']
    · simp only [List.nil_append, List.append_nil, filterMap_lower_left hst'.isLowered]
      exact hg'
    · rcases List.mem_append.1 hx with hx | hx
      · exact .inr (List.mem_reverse.1 hx)
      · exact .inl (List.mem_reverse.1 (by simpa using hx))
  · rw [Int.cast_add, he, he']
    push_cast
    linear_combination (norm := (ring_nf; simp [show (2 : ZMod 2) = 0 from rfl]))

/-- **Gluing the last two cells first.** -/
theorem forall₂_glueTerms_right :
    List.Forall₂ (fun (t : ℤ × CellList α δ) F =>
        t.2.map (CellItem.mapSlots regroupTriple) = F.filterMap lowerTriple ∧
        (t.1 : ZMod 2) = markerParity (itemLetters d (tripleList l r s)) +
          markerParity (itemLetters d F) + ((β.numClosed + γ.numClosed : ℕ) : ZMod 2))
      ((glueTerms d r s).flatMap fun t => (glueTerms d l t.2).map fun u => (t.1 + u.1, u.2))
      (glueCircles (circlesRight α β γ δ ++ circlesLeft α β γ δ) (tripleList l r s)) := by
  rw [glueCircles_append]
  have hjoin := (embedPairRight α s).filterMap_joinOpen r s (fun _ => rfl) fun o => by
    simp [embedPairRight, (regroupTriple_apply _).2.2]
  have hsub : ∀ x ∈ joinOpen (pairList r s), ∀ y, (embedPairRight α s).item x = some y →
      y ∈ tripleList l r s := fun x hx y hy => by
    rw [tripleList_eq_pairRight, ← hjoin]
    exact List.mem_append_left _ (List.mem_filterMap.2 ⟨x, hx, hy⟩)
  have hout : ∀ y ∈ ([] : List (TripleItem α β γ δ)) ++ tripleBack l r,
      ∀ c : Fin γ.numClosed, offCircle ((embedPairRight α s).tag c) y = true ∧
        ∀ z ∈ y.word, z.1 ∉ cornersOf (tripleList l r s)
          (slotAt (tripleList l r s) ((embedPairRight α s).tag c).2) := by
    intro y hy c
    rw [List.nil_append, tripleBack, pairList, List.map_nil, List.nil_append,
      List.filterMap_map] at hy
    obtain ⟨x, -, hxy⟩ := List.mem_filterMap.1 hy
    have ht : HasCircle ((embedPairRight α s).tag c) (tripleList l r s) :=
      h.circle _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange c)))
    refine ⟨?_, fun z hz hm => ?_⟩
    · rcases x with l' | w | ⟨c', w⟩ | ⟨a, b⟩ | ⟨c', a⟩ | ⟨o, a⟩ | ⟨o, a⟩
      case openOut =>
        cases e : inSlot r o <;> simp [PairEmbedding.item, CellItem.embed, mapSlots, mapIndex,
          embedCompositeRight, e] at hxy
        subst hxy
        simp [offCircle, CellItem.annulusIndex, CellItem.closedInIndex]
      all_goals
        simp [PairEmbedding.item, CellItem.embed, mapSlots, mapIndex,
          embedCompositeRight] at hxy
        subst hxy
        simp [offCircle, PairEmbedding.tag, embedPairRight, CellItem.annulusIndex,
          CellItem.closedInIndex]
    · obtain ⟨b, hb⟩ := PairEmbedding.exists_of_mem_corners hr hs hsub ht hm
      have hb' : z.1 = 2 * b + 1 := by simpa [embedPairRight, (regroupTriple_apply b).2.2] using hb
      have hw := word_embed (φ := (embedCompositeRight α γ δ r).slot)
        (fW := (embedCompositeRight α γ δ r).annulus)
        (fCI := (embedCompositeRight α γ δ r).closed) (fIn := (embedCompositeRight α γ δ r).openIn)
        (fOut := (embedCompositeRight α γ δ r).openOut)
        ((x.mapSlots (2 * ·)).mapIndex Sum.inr Sum.inl Sum.inl Sum.inr : PairItem α β δ)
      rw [show CellItem.embed _ _ _ _ _ ((x.mapSlots (2 * ·)).mapIndex Sum.inr Sum.inl Sum.inl
        Sum.inr : PairItem α β δ) = some y from hxy, Option.elim_some,
        word_mapSlots_mapIndex, List.map_map] at hw
      rw [hw] at hz
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hz
      simp [embedCompositeRight, (regroupTriple_apply _).1] at hb'
      omega
  have M1 := PairEmbedding.IsMatch.of_joinOpen (E := embedPairRight α s) hr hs (D := [])
    h.outer (p := fun _ => true) (fun _ _ => rfl) (front := []) (back := tripleBack l r)
    (by rw [List.filter_eq_self.2 fun _ _ => rfl, List.nil_append, hjoin, tripleList_eq_pairRight])
    (fun _ _ e => by simp at e) hout
    (kept_joinOpen hs fun o => rfl)
    (fun _ ht => by simp at ht)
  refine forall₂_flatMap (forall₂_mem (M1.forall₂_glueTerms hr hs d)) fun t G₁ hR => ?_
  obtain ⟨⟨g, hg, hst, hM, hop, he⟩, hG₁⟩ := hR
  have ht : CellList.IsNodal t.2 := hg ▸ (hst.isNodal (d := d)).1
  obtain ⟨p, hp, hkeep, hthin⟩ := hM.keep
  have hstack : IsStack (circlesLeft α β γ δ) [] G₁ :=
    IsStack.glueCircles_outer (us' := []) (by rw [List.append_nil]; exact h) hG₁
  have M2 := PairEmbedding.IsMatch.of_joinOpen (E := embedCompositeRight α γ δ r) hl ht
    (D := (circlesRight α β γ δ).reverse ++ []) hstack hp (front := []) (back := [])
    (by
      rw [hkeep, PairEmbedding.filterMap_joinOpen _ _ _ (fun _ => rfl) (fun o => ?_), hg,
        filterMap_composite_right (s := s) hst.isLowered]
      · simp
      · rw [hg, inSlot_lowered hop]
        simp [embedCompositeRight, Function.comp_def])
    hthin (fun _ hy => by simp at hy)
    (kept_joinOpen ht fun o => rfl)
    (fun u hu c => by
      rw [List.append_nil, List.mem_reverse] at hu
      obtain ⟨c', -, rfl⟩ := List.mem_map.1 hu
      simp [circleRight, PairEmbedding.tag, embedCompositeRight])
  rw [List.forall₂_map_left_iff]
  refine (M2.forall₂_glueTerms hl ht d).imp fun u F hR' => ?_
  obtain ⟨g', hg', hst', hM', -, he'⟩ := hR'
  obtain ⟨p', -, hkeep', hthin'⟩ := hM'.keep
  refine ⟨?_, ?_⟩
  · rw [filterMap_lowerTriple_filter hthin' (fun x hx => ?_), hkeep']
    · simp only [List.nil_append, List.append_nil, filterMap_lower_right hst'.isLowered]
      rw [hg']
    · rcases List.mem_append.1 hx with hx | hx
      · exact .inl (List.mem_reverse.1 hx)
      · exact .inr (List.mem_reverse.1 (by simpa using hx))
  · rw [Int.cast_add, he, he']
    push_cast
    linear_combination (norm := (ring_nf; simp [show (2 : ZMod 2) = 0 from rfl]))

end CellList

end ChainFactorization
