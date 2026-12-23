/-
The branes on the free boundary of a surface made of discs and annuli.
-/
import Canon.Lemmas.ChainFactorization.Cellular.Boundary.Surface

/-!
# The branes of a surface

Equal cells have the same branes, and so do the faces of a cell.

## Main definitions

* `ChainFactorization.CellItem.branes`: the branes on the free boundary of an item.
* `ChainFactorization.itemBranes`: those of a list of items.

## Main results

* `ChainFactorization.CellList.itemBranes_relation`: related cells have the same branes.
* `ChainFactorization.CellList.itemBranes_boundaryTerms`: the faces of a cell.
-/

universe u

namespace ChainFactorization

open CellItem List

variable {L : Type u} {W CI OI OO W' CI' OI' OO' : Type}

/-- The branes of a word. -/
def wordBranes (w : List (ℕ × Option L)) : Set L := {v | some v ∈ w.map Prod.snd}

section Words

variable {w w' : List (ℕ × Option L)} {v : L}

theorem mem_wordBranes : v ∈ wordBranes w ↔ some v ∈ w.map Prod.snd := .rfl

@[simp]
theorem wordBranes_nil : wordBranes ([] : List (ℕ × Option L)) = ∅ := by
  ext
  simp [mem_wordBranes]

@[simp]
theorem wordBranes_append : wordBranes (w ++ w') = wordBranes w ∪ wordBranes w' := by
  ext
  simp only [mem_wordBranes, map_append, mem_append, Set.mem_union]

@[simp]
theorem wordBranes_map (f : ℕ → ℕ) : wordBranes (w.map (Prod.map f id)) = wordBranes w := by
  ext
  simp [mem_wordBranes]

theorem wordBranes_perm (h : w.Perm w') : wordBranes w = wordBranes w' := by
  ext
  exact (h.map _).mem_iff

/-- The last brane of a word is one of its branes. -/
theorem wordBranes_lastBrane (a : ℕ) : wordBranes [(a, lastBrane w)] ⊆ wordBranes w := by
  intro v h
  rw [mem_wordBranes, map_singleton, mem_singleton, lastBrane, eq_comm,
    Option.bind_eq_some_iff] at h
  obtain ⟨x, hx, h⟩ := h
  exact mem_map.2 ⟨x, mem_of_getLast? hx, h⟩

end Words

/-- The branes on the free boundary of an item. -/
def CellItem.branes : CellItem L W CI OI OO → Set L
  | freeDisc v => {v}
  | x => wordBranes x.word

namespace CellItem

@[simp]
theorem branes_freeDisc (v : L) : (freeDisc v : CellItem L W CI OI OO).branes = {v} := rfl

@[simp]
theorem branes_disc (w : List (ℕ × Option L)) :
    (disc w : CellItem L W CI OI OO).branes = wordBranes w := rfl

@[simp]
theorem branes_annulus (c : W) (w : List (ℕ × Option L)) :
    (annulus c w : CellItem L W CI OI OO).branes = wordBranes w := rfl

@[simp]
theorem branes_edge (a b : ℕ) : (edge a b : CellItem L W CI OI OO).branes = ∅ := wordBranes_nil

@[simp]
theorem branes_closedIn (c : CI) (a : ℕ) : (closedIn c a : CellItem L W CI OI OO).branes = ∅ :=
  wordBranes_nil

@[simp]
theorem branes_openIn (o : OI) (a : ℕ) : (openIn o a : CellItem L W CI OI OO).branes = ∅ :=
  wordBranes_nil

@[simp]
theorem branes_openOut (o : OO) (a : ℕ) : (openOut o a : CellItem L W CI OI OO).branes = ∅ :=
  wordBranes_nil

end CellItem

/-- The branes on the free boundary of a list of items. -/
def itemBranes (G : List (CellItem L W CI OI OO)) : Set L := ⋃ x ∈ G, x.branes

variable {G G' : List (CellItem L W CI OI OO)} {x : CellItem L W CI OI OO} {v : L}

theorem mem_itemBranes : v ∈ itemBranes G ↔ ∃ x ∈ G, v ∈ x.branes := by
  simp [itemBranes]

@[simp]
theorem itemBranes_nil : itemBranes ([] : List (CellItem L W CI OI OO)) = ∅ := by
  simp [itemBranes]

@[simp]
theorem itemBranes_cons : itemBranes (x :: G) = x.branes ∪ itemBranes G := by
  simp [itemBranes]

@[simp]
theorem itemBranes_append : itemBranes (G ++ G') = itemBranes G ∪ itemBranes G' := by
  ext v
  simp [mem_itemBranes, or_and_right, exists_or]

theorem itemBranes_perm (h : G.Perm G') : itemBranes G = itemBranes G' := by
  ext v
  simp only [mem_itemBranes, h.mem_iff]

/-- Maps of items that keep their branes. -/
theorem itemBranes_map {f : CellItem L W CI OI OO → CellItem L W' CI' OI' OO'}
    (h : ∀ x ∈ G, (f x).branes = x.branes) : itemBranes (G.map f) = itemBranes G := by
  ext v
  simp only [mem_itemBranes, mem_map, exists_exists_and_eq_and]
  exact exists_congr fun x => and_congr_right fun hx => by rw [h x hx]

theorem CellItem.mem_branes_of_mem_word {a : ℕ} (h : (a, some v) ∈ x.word) : v ∈ x.branes := by
  cases x with
  | freeDisc => simp [word] at h
  | _ => exact mem_map_of_mem (f := Prod.snd) h

@[simp]
theorem CellItem.branes_mapSlots (f : ℕ → ℕ) : (x.mapSlots f).branes = x.branes := by
  cases x <;> simp [branes, mapSlots, word]

@[simp]
theorem CellItem.branes_mapEnds (f : ℕ → ℕ) : (x.mapEnds f).branes = x.branes := by
  cases x <;> rfl

@[simp]
theorem CellItem.branes_mapIndex (fW : W → W') (fCI : CI → CI') (fOI : OI → OI')
    (fOO : OO → OO') : (x.mapIndex fW fCI fOI fOO).branes = x.branes := by
  cases x <;> rfl

namespace CellList

variable {α β : OpenClosedBoundary L} {l l' : CellList α β} {d : ℤ}

/-- The brane after a slot of an item is a brane of the item. -/
theorem mem_branes_of_labelAfter (hl : l.slots.Nodup) {x} (hx : x ∈ l) {a : ℕ}
    (ha : a ∈ x.word.map Prod.fst) (h : l.labelAfter a = some v) : v ∈ x.branes := by
  obtain ⟨⟨a, w⟩, hw, rfl⟩ := mem_map.1 ha
  obtain rfl : w = some v := (labelAfter_eq hl hx hw).symm.trans h
  exact mem_branes_of_mem_word hw

/-- The branes of a disc with two slots that meets an edge occur at its other end. -/
theorem itemBranes_bivalent {pre post : CellList α β} {a b y : ℕ} {la lb : Option L}
    (hl : (pre ++ disc [(a, la), (b, lb)] :: edge y a :: post).IsNodal) (hy : y ≠ b) :
    wordBranes [(a, la), (b, lb)] ⊆ itemBranes (pre ++ post) := by
  set l := pre ++ disc [(a, la), (b, lb)] :: edge y a :: post
  have hD : disc [(a, la), (b, lb)] ∈ l := by simp [l]
  have hE : edge y a ∈ l := by simp [l]
  have hs := hl.nodup_slots
  have hya : y ≠ a := by
    simpa [ends] using (nodup_flatten.1 hl.nodup_ends).1 _ (mem_map_of_mem hE)
  obtain ⟨h₁, h₂⟩ := hl.edge_labels y a hE
  have hb : l.next b = a := by
    rw [next_apply_of_mem_word hs hD (by simp [word])]
    simp [word]
  rw [labelAfter_eq hs hD (v := la) (by simp [word])] at h₂
  have h₃ : l.labelAfter y = lb := h₁.trans <| (congrArg _ hb.symm).trans <|
    (labelBefore_next b).trans (labelAfter_eq hs hD (v := lb) (by simp [word]))
  obtain ⟨x, hx, hyx⟩ := mem_itemSlots.1
    (next_symm_mem_of_nodup (hl.end_mem_slots hE (a := y) (by simp [ends])))
  have hyx' : y ∈ x.word.map Prod.fst := by
    have := next_apply_of_mem_word hs hx hyx
    rw [Equiv.apply_symm_apply] at this
    exact this ▸ formPerm_apply_mem_of_mem hyx
  have hx' : x ≠ disc [(a, la), (b, lb)] := fun e => by simp [e, word, hy, hya] at hyx'
  have hx'' : x ≠ edge y a := fun e => by simp [e, word] at hyx
  refine fun v hv => mem_itemBranes.2 ⟨x, by simpa [l, hx', hx''] using hx, ?_⟩
  simp only [mem_wordBranes, map_cons, map_nil, mem_cons, not_mem_nil, or_false] at hv
  obtain h | h := hv
  · exact mem_branes_of_labelAfter hs hx hyx (h₂.symm.trans h.symm)
  · exact mem_branes_of_labelAfter hs hx hyx' (h₃.trans h.symm)

/-- **Related cells** have the same branes. -/
theorem itemBranes_relation (hl : l.IsNodal) {c : ℤ} (h : CellRelation d l c l') (hc : c ≠ 0) :
    itemBranes l' = itemBranes l := by
  cases h with
  | rename => exact itemBranes_map fun x _ => branes_mapSlots _
  | exchange pre post x y => exact itemBranes_perm ((Perm.swap _ _ _).append_left _)
  | rotate pre post h t =>
    simp only [itemBranes_append, itemBranes_cons, branes_disc,
      wordBranes_perm (perm_append_singleton h t)]
  | reverse pre post a b => simp
  | absorbBivalent pre post a b y la lb hy =>
    rw [itemBranes_map fun x _ => branes_mapEnds _, ← Set.union_eq_self_of_subset_right
      (itemBranes_bivalent hl hy)]
    simp only [itemBranes_append, itemBranes_cons, branes_disc, branes_edge, Set.empty_union]
    rw [Set.union_assoc, Set.union_comm (itemBranes post)]
  | absorbUnit pre post a b la lb q r ha hr =>
    subst ha hr
    ext v
    simp [mem_wordBranes]
    tauto
  | absorbUnitPair pre post a b v lb hb =>
    subst hb
    ext w
    simp [mem_wordBranes]
    tauto
  | unitAtDisc => exact absurd rfl hc
  | unitAtAnnulus => exact absurd rfl hc

/-- **The faces of a cell** have its branes. -/
theorem itemBranes_boundaryTerms {t : ℤ × CellList α β} (ht : t ∈ l.boundaryTerms d) :
    itemBranes t.2 = itemBranes l := by
  obtain ⟨pre, x, post, hg, u, hu, e⟩ := exists_of_mem_splitList ht
  rw [← itemBranes_map (f := mapSlots (· + 2)) (G := l) fun x _ => branes_mapSlots _, hg, e]
  suffices itemBranes u.2 = x.branes by simp [this]
  obtain ⟨mk, w, v, V, U, hk, hV, rfl, hw, hv, e'⟩ := exists_of_mem_splitTerms hu
  have hmk (z : List (ℕ × Option L)) : (mk z).branes = wordBranes z := by
    rcases hk with ⟨h, -⟩ | ⟨c, h⟩ <;> rw [h] <;> rfl
  simp only [e', itemBranes_cons, itemBranes_nil, hmk, wordBranes_perm hv.perm,
    wordBranes_perm hw.perm, branes_disc, branes_edge, wordBranes_append, Set.union_empty]
  have h₁ := wordBranes_lastBrane (w := V) 0
  have h₂ := wordBranes_lastBrane (w := V ++ U) 1
  rw [wordBranes_append] at h₂
  refine Set.Subset.antisymm ?_ ?_
  · exact Set.union_subset (Set.union_subset Set.subset_union_right
      (h₁.trans Set.subset_union_left)) (Set.union_subset Set.subset_union_left h₂)
  · exact Set.union_subset (Set.subset_union_left.trans Set.subset_union_right)
      (Set.subset_union_left.trans Set.subset_union_left)

end CellList

end ChainFactorization
