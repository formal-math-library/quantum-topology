/-
The two bracketings of three cells inside their one list.
-/
import Canon.Lemmas.ChainFactorization.Cellular.GlueMatch
import Canon.Lemmas.ChainFactorization.Cellular.TripleList

/-!
# Bracketing three cells

The last two cells, and the first one with a composite of the last two, sit in the list of three
cells as well, the slots renamed by a bijection.  Each bracketing reads the list in two stages.

* `ChainFactorization.CellList.regroupTriple`: the renaming of slots.
* `ChainFactorization.CellList.tripleList_eq_pairRight`: the list from the last two cells.
* `ChainFactorization.CellList.filterMap_composite_left`, `filterMap_composite_right`: the list
  after the first stage.
-/

universe u

namespace ChainFactorization

open CellItem CellList

namespace PairEmbedding

variable {L : Type u} {W CI OI OO : Type} {α β γ : OpenClosedBoundary L}
  (E : PairEmbedding α β γ W CI OI OO)

/-- An embedding that sends a glued outgoing boundary to the edge from the matching slot does not
see the joining. -/
theorem filterMap_joinOpen (l : CellList α β) (r : CellList β γ)
    (hI : ∀ o, E.openIn (.inr o) = none)
    (hO : ∀ o, E.openOut (.inr o) = (inSlot r o).map fun a => .inr (E.slot (2 * a + 1))) :
    (joinOpen (pairList l r)).filterMap E.item = (pairList l r).filterMap E.item := by
  rw [joinOpen, List.filterMap_filterMap]
  refine List.filterMap_congr fun x _ => ?_
  rcases x with l' | w | ⟨c, w⟩ | ⟨a, b⟩ | ⟨c, a⟩ | ⟨o | o, a⟩ | ⟨o | o, a⟩
  case openIn.inr => simp [item, CellItem.embed, hI]
  case openOut.inr =>
    simp only [lookup_openInIndex_pairList l r o]
    cases h : inSlot r o <;> simp [item, CellItem.embed, hO, h]
  all_goals rfl

end PairEmbedding

namespace CellList

variable {L : Type u} {α β γ δ : OpenClosedBoundary L}

/-- The slots of gluing the last two cells first, as slots of the other bracketing: multiples of
four for the first cell, twice an odd number for the second, odd ones for the third. -/
def regroupTriple : Equiv.Perm ℕ where
  toFun m := if m % 2 = 0 then 2 * m else if m / 2 % 2 = 0 then 2 * (m / 2) + 2 else m / 2
  invFun k := if k % 4 = 0 then k / 2 else if k % 4 = 2 then k - 1 else 2 * k + 1
  left_inv m := by dsimp only; split_ifs <;> omega
  right_inv k := by dsimp only; split_ifs <;> omega

theorem regroupTriple_apply (a : ℕ) :
    regroupTriple (2 * a) = 2 * (2 * a) ∧
      regroupTriple (2 * (2 * a) + 1) = 2 * (2 * a + 1) ∧
      regroupTriple (2 * (2 * a + 1) + 1) = 2 * a + 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [regroupTriple, Equiv.coe_fn_mk] <;> split_ifs <;> omega

variable (α) in
/-- The last two cells in the list of three. -/
def embedPairRight (s : CellList γ δ) :
    PairEmbedding β γ δ ((Fin δ.numClosed ⊕ Fin β.numClosed) ⊕ Fin γ.numClosed)
      ((Fin α.numClosed ⊕ Fin β.numClosed) ⊕ Fin γ.numClosed)
      ((Fin α.numOpen ⊕ Fin β.numOpen) ⊕ Fin γ.numOpen)
      ((Fin δ.numOpen ⊕ Fin β.numOpen) ⊕ Fin γ.numOpen) where
  slot n := regroupTriple (2 * n + 1)
  annulus := Sum.map Sum.inl id
  closed := Sum.map Sum.inr id
  openIn _ := none
  openOut := Sum.elim (fun o => some (.inl (.inl (.inl o)))) fun o =>
    (inSlot s o).map fun a => .inr (2 * a + 1)
  slot_injective a b h := by simpa using h
  annulus_injective := Sum.inl_injective.sumMap Function.injective_id
  closed_injective := Sum.inr_injective.sumMap Function.injective_id

variable (α γ δ) in
/-- The first cell and a composite of the last two in the list of three. -/
def embedCompositeRight (r : CellList β γ) :
    PairEmbedding α β δ ((Fin δ.numClosed ⊕ Fin β.numClosed) ⊕ Fin γ.numClosed)
      ((Fin α.numClosed ⊕ Fin β.numClosed) ⊕ Fin γ.numClosed)
      ((Fin α.numOpen ⊕ Fin β.numOpen) ⊕ Fin γ.numOpen)
      ((Fin δ.numOpen ⊕ Fin β.numOpen) ⊕ Fin γ.numOpen) where
  slot := regroupTriple
  annulus := Sum.inl
  closed := Sum.inl
  openIn := Sum.elim (fun o => some (.inl (.inl o))) fun _ => none
  openOut := Sum.elim (fun o => some (.inl (.inl (.inl o)))) fun o =>
    (inSlot r o).map fun a => .inr (regroupTriple (2 * (2 * a) + 1))
  slot_injective := regroupTriple.injective
  annulus_injective := Sum.inl_injective
  closed_injective := Sum.inl_injective

/-- The first cell in the list of three. -/
def tripleBack (l : CellList α β) (r : CellList β γ) : List (TripleItem α β γ δ) :=
  (pairList l ([] : CellList β δ)).filterMap (embedCompositeRight α γ δ r).item

variable {l : CellList α β} {r : CellList β γ} {s : CellList γ δ}

/-- Nothing is left to glue in the pair `(l, r)`. -/
def IsLowered (g : List (PairItem α β γ)) : Prop :=
  ∀ x ∈ g, (∀ c w, x ≠ .annulus (.inr c) w) ∧ (∀ c a, x ≠ .closedIn (.inr c) a) ∧
    (∀ o a, x ≠ .openIn (.inr o) a) ∧ ∀ o a, x ≠ .openOut (.inr o) a

/-- A state with nothing left to glue has no glued boundary. -/
theorem IsGlueState.isLowered {g : List (PairItem α β γ)} (h : IsGlueState l r [] g) :
    IsLowered g := fun x hx => by
  refine ⟨fun c w e => ?_, fun c a e => ?_, fun o a e => ?_, fun o a e => ?_⟩ <;> subst e
  · have := h.annulus_perm.mem_iff.1 (List.mem_filterMap.2 ⟨_, hx, rfl⟩)
    simp at this
  · have := h.closedIn_perm.mem_iff.1
      (List.mem_map_of_mem (List.mem_filterMap.2 ⟨_, hx, rfl⟩ : (Sum.inr c, a) ∈ _))
    simp at this
  · have := h.openIn_perm.mem_iff.1
      (List.mem_map_of_mem (List.mem_filterMap.2 ⟨_, hx, rfl⟩ : (Sum.inr o, a) ∈ _))
    simp at this
  · have := h.openOut_perm.mem_iff.1
      (List.mem_map_of_mem (List.mem_filterMap.2 ⟨_, hx, rfl⟩ : (Sum.inr o, a) ∈ _))
    simp at this

/-- **The list of three cells, seen from the last two.** -/
theorem tripleList_eq_pairRight :
    tripleList l r s = (pairList r s).filterMap (embedPairRight α s).item ++ tripleBack l r := by
  rw [tripleList, tripleBack, joinOpen, List.filterMap_filterMap]
  have key := lookup_openInIndex_pairList l r
  generalize (pairList l r).filterMap CellItem.openInIndex = T at key ⊢
  simp only [pairList, List.filterMap_append, List.map_nil, List.append_nil,
    List.nil_append, List.append_assoc, List.filterMap_map]
  refine congrArg₂ (· ++ ·) ?_ (congrArg₂ (· ++ ·) ?_ ?_) <;>
    refine List.filterMap_congr fun x _ => ?_
  · cases x <;> simp [PairEmbedding.item, CellItem.embed, mapSlots, mapIndex, embedComposite,
      embedPairRight, Function.comp_def, (regroupTriple_apply _).2.2]
  · cases x <;> simp [PairEmbedding.item, CellItem.embed, mapSlots, mapIndex, embedPairLeft,
      embedPairRight, Function.comp_def, (regroupTriple_apply _).2.1]
  · cases x with
    | openOut o b =>
      simp only [Function.comp_apply, mapSlots, mapIndex, key o]
      cases h : inSlot r o <;>
        simp [PairEmbedding.item, CellItem.embed, embedPairLeft, embedCompositeRight, h,
          (regroupTriple_apply _).1, (regroupTriple_apply _).2.1]
    | _ =>
      simp [PairEmbedding.item, CellItem.embed, mapSlots, mapIndex, embedPairLeft,
        embedCompositeRight, Function.comp_def, (regroupTriple_apply _).1]

/-- **The list between the stages of gluing from the left.** -/
theorem filterMap_composite_left {g : List (PairItem α β γ)} (hg : IsLowered g) :
    (pairList (g.filterMap lowerItem) s).filterMap (embedComposite α β s).item =
      (pairList ([] : CellList α γ) s).filterMap (embedComposite α β s).item ++
        g.filterMap (embedPairLeft α s).item := by
  simp only [pairList, List.filterMap_append, List.map_nil, List.append_nil,
    List.filterMap_map, List.filterMap_filterMap]
  refine congrArg (_ ++ ·) (List.filterMap_congr fun x hx => ?_)
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hg x hx
  rcases x with l' | w | ⟨c | c, w⟩ | ⟨a, b⟩ | ⟨c | c, a⟩ | ⟨o | o, a⟩ | ⟨o | o, a⟩
  case annulus.inr => exact absurd rfl (h₁ c w)
  case closedIn.inr => exact absurd rfl (h₂ c a)
  case openIn.inr => exact absurd rfl (h₃ o a)
  case openOut.inr => exact absurd rfl (h₄ o a)
  all_goals simp [lowerItem, PairEmbedding.item, CellItem.embed, mapSlots, mapIndex,
    embedComposite, embedPairLeft, Function.comp_def]

/-- **The list between the stages of gluing from the right.** -/
theorem filterMap_composite_right {g : List (PairItem β γ δ)} (hg : IsLowered g) :
    (pairList l (g.filterMap lowerItem)).filterMap (embedCompositeRight α γ δ r).item =
      g.filterMap (embedPairRight α s).item ++ tripleBack l r := by
  rw [tripleBack]
  simp only [pairList, List.filterMap_append, List.map_nil, List.nil_append,
    List.filterMap_map, List.filterMap_filterMap]
  refine congrArg (· ++ _) (List.filterMap_congr fun x hx => ?_)
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hg x hx
  rcases x with l' | w | ⟨c | c, w⟩ | ⟨a, b⟩ | ⟨c | c, a⟩ | ⟨o | o, a⟩ | ⟨o | o, a⟩
  case annulus.inr => exact absurd rfl (h₁ c w)
  case closedIn.inr => exact absurd rfl (h₂ c a)
  case openIn.inr => exact absurd rfl (h₃ o a)
  case openOut.inr => exact absurd rfl (h₄ o a)
  all_goals simp [lowerItem, PairEmbedding.item, CellItem.embed, mapSlots, mapIndex,
    embedCompositeRight, embedPairRight, Function.comp_def]

/-- The incoming slots of a lowered state are those of the pair, the second kind left out. -/
theorem inSlot_lowered {g : List (PairItem β γ δ)}
    (h : g.filterMap CellItem.openInIndex =
      (joinOpen (pairList r s)).filterMap CellItem.openInIndex) (o : Fin β.numOpen) :
    inSlot (g.filterMap lowerItem : CellList β δ) o = (inSlot r o).map (2 * ·) := by
  have key : ∀ g : List (PairItem β γ δ),
      (g.filterMap lowerItem : CellList β δ).filterMap CellItem.openInIndex =
        (g.filterMap CellItem.openInIndex).filterMap fun p => p.1.getLeft?.map fun o => (o, p.2) :=
      fun g => by
    rw [List.filterMap_filterMap, List.filterMap_filterMap]
    refine List.filterMap_congr fun x _ => ?_
    rcases x with l' | w | ⟨c | c, w⟩ | ⟨a, b⟩ | ⟨c | c, a⟩ | ⟨o | o, a⟩ | ⟨o | o, a⟩ <;> rfl
  have hj : ((joinOpen (pairList r s)).filterMap lowerItem : CellList β δ).filterMap
      CellItem.openInIndex = (r.filterMap CellItem.openInIndex).map (Prod.map id (2 * ·)) := by
    rw [joinOpen]
    generalize (pairList r s).filterMap CellItem.openInIndex = T
    simp only [pairList, List.filterMap_filterMap, List.filterMap_append, List.filterMap_map,
      List.map_filterMap]
    rw [List.filterMap_eq_nil_iff.2 fun x _ => by cases x <;> rfl, List.nil_append]
    refine List.filterMap_congr fun x _ => ?_
    cases x with
    | openOut o b =>
      simp only [Function.comp_apply, mapSlots, mapIndex]
      cases T.lookup (Sum.inr o) <;> rfl
    | _ => rfl
  have e : (g.filterMap lowerItem : CellList β δ).filterMap CellItem.openInIndex =
      (r.filterMap CellItem.openInIndex).map (Prod.map id (2 * ·)) := by
    rw [← hj, key, key, h]
  rw [inSlot, inSlot, e]
  exact lookup_map_of_beq (f := id) (fun _ _ => rfl) (2 * ·) _ o

/-- Forgetting glued boundaries after a stage from the left. -/
theorem filterMap_lower_left {g : List (PairItem α γ δ)} (hg : IsLowered g) :
    (g.filterMap (embedComposite α β s).item).filterMap lowerTriple = g.filterMap lowerItem := by
  rw [List.filterMap_filterMap]
  refine List.filterMap_congr fun x hx => ?_
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hg x hx
  rcases x with l' | w | ⟨c | c, w⟩ | ⟨a, b⟩ | ⟨c | c, a⟩ | ⟨o | o, a⟩ | ⟨o | o, a⟩
  case annulus.inr => exact absurd rfl (h₁ c w)
  case closedIn.inr => exact absurd rfl (h₂ c a)
  case openIn.inr => exact absurd rfl (h₃ o a)
  case openOut.inr => exact absurd rfl (h₄ o a)
  all_goals simp [lowerItem, lowerTriple, PairEmbedding.item, CellItem.embed, embedComposite]

/-- Forgetting glued boundaries after a stage from the right renames the slots. -/
theorem filterMap_lower_right {g : List (PairItem α β δ)} (hg : IsLowered g) :
    (g.filterMap (embedCompositeRight α γ δ r).item).filterMap lowerTriple =
      (g.filterMap lowerItem).map (CellItem.mapSlots regroupTriple) := by
  rw [List.filterMap_filterMap, List.map_filterMap]
  refine List.filterMap_congr fun x hx => ?_
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hg x hx
  rcases x with l' | w | ⟨c | c, w⟩ | ⟨a, b⟩ | ⟨c | c, a⟩ | ⟨o | o, a⟩ | ⟨o | o, a⟩
  case annulus.inr => exact absurd rfl (h₁ c w)
  case closedIn.inr => exact absurd rfl (h₂ c a)
  case openIn.inr => exact absurd rfl (h₃ o a)
  case openOut.inr => exact absurd rfl (h₄ o a)
  all_goals simp [lowerItem, lowerTriple, PairEmbedding.item, CellItem.embed, embedCompositeRight,
    mapSlots]

end CellList

end ChainFactorization
