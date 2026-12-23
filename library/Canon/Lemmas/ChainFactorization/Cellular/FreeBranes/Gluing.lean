/-
The branes of composites of surfaces.
-/
import Canon.Lemmas.ChainFactorization.Cellular.FreeBranes.Basic
import Canon.Lemmas.ChainFactorization.Cellular.GlueBothWays
import Canon.Lemmas.ChainFactorization.Cellular.TripleSurface
import Canon.Lemmas.ChainFactorization.CellularUnion.Surface

/-!
# The branes of a composite

Gluing two surfaces keeps the branes of both.

## Main results

* `ChainFactorization.HasCircle.itemBranes_glueCircle`: gluing one circle.
* `ChainFactorization.CellList.itemBranes_glueTerms`: the composite of two surfaces.
* `ChainFactorization.CellList.itemBranes_disjointUnion`: the union of two surfaces.
-/

universe u

namespace ChainFactorization

open CellItem List

variable {L : Type u} {W CI OI OO : Type}

@[simp]
theorem wordBranes_none (a : ℕ) : wordBranes [(a, (none : Option L))] = ∅ := by
  ext
  simp [mem_wordBranes]

/-- The brane after a slot is written with it. -/
theorem mem_word_of_braneAfter {G : List (CellItem L W CI OI OO)} {a : ℕ} {v : L}
    (h : braneAfter G a = some v) : (a, some v) ∈ G.flatMap word := by
  obtain ⟨l₁, l₂, h, -⟩ := List.lookup_eq_some_iff.1 (Option.join_eq_some_iff.1 h)
  simp [h]

/-- The branes of a list without repeated slots are those of its free discs and its corners. -/
theorem mem_itemBranes_iff {G : List (CellItem L W CI OI OO)} (hG : (itemSlots G).Nodup) {v : L} :
    v ∈ itemBranes G ↔ freeDisc v ∈ G ∨ ∃ a, braneAfter G a = some v := by
  rw [mem_itemBranes]
  constructor
  · rintro ⟨x, hx, hv⟩
    cases x with
    | freeDisc w => exact .inl (Set.mem_singleton_iff.1 hv ▸ hx)
    | _ =>
      obtain ⟨z, hz, e⟩ := mem_map.1 hv
      exact .inr ⟨z.1, (braneAfter_of_mem hG hx hz).trans e⟩
  · rintro (h | ⟨a, h⟩)
    · exact ⟨_, h, rfl⟩
    · obtain ⟨x, hx, h⟩ := mem_flatMap.1 (mem_word_of_braneAfter h)
      exact ⟨x, hx, mem_branes_of_mem_word h⟩

/-- **Inserting an annulus along a circle** keeps all branes. -/
theorem IsCircleInsertion.itemBranes_insertCircle {e : W} {first : ℕ × Option L}
    {rest : List (ℕ × Option L)} {ci : CI} {s : ℕ} {R : List (CellItem L W CI OI OO)}
    {blocks : List (ℕ × List (ℕ × Option L))}
    (h : IsCircleInsertion e first rest ci s R blocks) :
    itemBranes (insertCircle s first blocks R) = itemBranes (withCircle e first rest ci s R) := by
  ext v
  rw [mem_itemBranes_iff h.nodup_itemSlots, mem_itemBranes_iff h.wellFormed.nodup_slots]
  refine or_congr ?_ ⟨fun ⟨a, hv⟩ => ⟨_, (h.brane_anchor ?_).symm.trans hv⟩, fun ⟨a, hv⟩ => ?_⟩
  · rw [insertCircle, mem_map]
    simp only [mem_cons, reduceCtorEq, false_or]
    refine ⟨fun ⟨x, hx, e⟩ => ?_, fun h => ⟨_, h, rfl⟩⟩
    cases x <;> cases e
    exact hx
  · exact mem_map_of_mem (f := Prod.fst) (mem_word_of_braneAfter hv)
  · have hc : a ∉ blocks.map Prod.fst := fun hc => by simp [(h.corner_spec hc).2] at hv
    have ha := h.mem_itemSlots_iff.2 ⟨mem_map_of_mem (f := Prod.fst) (mem_word_of_braneAfter hv),
      fun e : a = s => hc (e ▸ h.mark_mem)⟩
    exact ⟨a, by rw [h.brane_anchor ha, circleAnchor_of_notMem hc, hv]⟩

/-- Leaving out or changing items without branes. -/
theorem itemBranes_filterMap {W' CI' OI' OO' : Type} {G : List (CellItem L W CI OI OO)}
    {f : CellItem L W CI OI OO → Option (CellItem L W' CI' OI' OO')}
    (h : ∀ x ∈ G, (f x).elim ∅ branes = x.branes) : itemBranes (G.filterMap f) = itemBranes G := by
  induction G with
  | nil => simp
  | cons x G ih =>
    have hx := h x mem_cons_self
    have ih := ih fun y hy => h y (mem_cons_of_mem _ hy)
    cases e : f x with
    | none => rw [filterMap_cons_none e, ih, itemBranes_cons, ← hx, e, Option.elim_none,
        Set.empty_union]
    | some y => rw [filterMap_cons_some e, itemBranes_cons, itemBranes_cons, ih, ← hx, e,
        Option.elim_some]

section Circles

variable [DecidableEq W] [DecidableEq CI] {G G' : List (CellItem L W CI OI OO)}

/-- **Gluing a circle** keeps all branes. -/
theorem HasCircle.itemBranes_glueCircle {t : W × CI} (h : HasCircle t G) (hoff : CornersOff t t G)
    (hG : G' ∈ glueCircle t G) : itemBranes G' = itemBranes G := by
  obtain ⟨first, rest, P, hw, hP, rfl⟩ := exists_of_mem_glueCircle hG
  have hi := h.insertion hw hoff hP
  rw [itemBranes_perm h.glued_perm, itemBranes_perm h.perm_wordAt, hw]
  simp [hi.itemBranes_insertCircle]

/-- Gluing circles one after another keeps all branes. -/
theorem IsStack.itemBranes_glueCircles {ts : List (W × CI)} (h : IsStack ts [] G)
    (hG : G' ∈ glueCircles ts G) : itemBranes G' = itemBranes G := by
  induction ts generalizing G with
  | nil => rw [mem_singleton.1 hG]
  | cons t ts ih =>
    rw [glueCircles_cons, mem_flatMap] at hG
    obtain ⟨G₁, h₁, hG⟩ := hG
    exact (ih (h.glue_inner h₁) hG).trans ((h.circle t (by simp)).itemBranes_glueCircle
      (h.off_inner t (by simp) t (by simp)) h₁)

end Circles

namespace CellList

variable {α β γ : OpenClosedBoundary L} {l : CellList α β} {r : CellList β γ}

/-- The items of a pair as they are. -/
private def embedPair (α β γ : OpenClosedBoundary L) :
    PairEmbedding α β γ (Fin γ.numClosed ⊕ Fin β.numClosed) (Fin α.numClosed ⊕ Fin β.numClosed)
      (Fin α.numOpen ⊕ Fin β.numOpen) (Fin γ.numOpen ⊕ Fin β.numOpen) where
  slot := id
  annulus := id
  closed := id
  openIn := some
  openOut o := some (.inl o)
  slot_injective := Function.injective_id
  annulus_injective := Function.injective_id
  closed_injective := Function.injective_id

private theorem item_embedPair (x : PairItem α β γ) : (embedPair α β γ).item x = some x := by
  cases x <;> simp [PairEmbedding.item, embedPair, embed]

variable (hl : l.IsNodal) (hr : r.IsNodal)

include hl hr

private theorem isStack_joinOpen :
    IsStack ((finRange β.numClosed).map (embedPair α β γ).tag) [] (joinOpen (pairList l r)) := by
  have h := isGlueState_joinOpen hl hr
  have hn (n : ℕ) : ((finRange n).map Sum.inl ++ (finRange β.numClosed).map Sum.inr :
      List (Fin n ⊕ Fin β.numClosed)).Nodup :=
    ((nodup_finRange _).map Sum.inl_injective).append ((nodup_finRange _).map Sum.inr_injective)
      fun x hx hy => by
        obtain ⟨i, -, rfl⟩ := mem_map.1 hx
        simp at hy
  have key (c : Fin β.numClosed) : HasCircle ((embedPair α β γ).tag c) (joinOpen (pairList l r)) ∧
      ∀ x ∈ (wordAt (joinOpen (pairList l r)) ((embedPair α β γ).tag c).1).map Prod.fst,
        Even x := by
    obtain ⟨x, hx, hxc⟩ := mem_filterMap.1 (h.annulus_perm.mem_iff.2
      (mem_append_right _ (mem_map_of_mem (f := Sum.inr) (mem_finRange c))))
    obtain ⟨p, hp, hpc⟩ := mem_map.1 (h.closedIn_perm.mem_iff.2
      (mem_append_right _ (mem_map_of_mem (f := Sum.inr) (mem_finRange c))))
    obtain ⟨y, hy, hyp⟩ := mem_filterMap.1 hp
    cases x <;> cases hxc
    cases y <;> cases hyp
    cases hpc
    obtain ⟨h₁, h₂, -⟩ := hasCircle_of_mem (t := (embedPair α β γ).tag c) h.wellFormed
      (h.annulus_perm.nodup_iff.2 (hn _)) (h.closedIn_perm.nodup_iff.2 (hn _)) hx hy
    refine ⟨h₁, fun a ha => ?_⟩
    rw [h₂] at ha
    exact even_of_annulus_pairList (h.annulus_mem _ _ hx) ha
  refine ⟨fun t ht => ?_, ?_, fun t ht u hu x hx hm => ?_, by simp⟩
  · simp only [append_nil, mem_map, mem_finRange, true_and] at ht
    obtain ⟨c, rfl⟩ := ht
    exact (key c).1
  · rw [append_nil]
    exact pairwise_map.2 ((nodup_finRange _).imp fun h =>
      ⟨fun e => h (Sum.inr_injective e), fun e => h (Sum.inr_injective e)⟩)
  · obtain ⟨c, -, rfl⟩ := mem_map.1 ht
    obtain ⟨c', -, rfl⟩ := mem_map.1 hu
    obtain ⟨b, rfl⟩ := PairEmbedding.exists_of_mem_corners hl hr
      (fun x hx y hy => Option.some.inj ((item_embedPair x).symm.trans hy) ▸ hx) (key c).1 hx
    exact Nat.not_even_two_mul_add_one b ((key c').2 _ hm)

omit hl hr in
/-- The pair has the branes of both surfaces. -/
private theorem itemBranes_joinOpen :
    itemBranes (joinOpen (pairList l r)) = itemBranes l ∪ itemBranes r := by
  rw [joinOpen, itemBranes_filterMap fun x _ => ?_, pairList, itemBranes_append,
    itemBranes_map fun x _ => by simp, itemBranes_map fun x _ => by simp, Set.union_comm]
  rcases x with v | w | ⟨c, w⟩ | ⟨a, b⟩ | ⟨c, a⟩ | ⟨o | o, a⟩ | ⟨o | o, a⟩
  case openOut.inr =>
    cases e : ((pairList l r).filterMap openInIndex).lookup (Sum.inr o) <;> simp [e]
  all_goals simp

/-- **The composite of two surfaces** has the branes of both. -/
theorem itemBranes_glueTerms (d : ℤ) {t : ℤ × CellList α γ} (ht : t ∈ glueTerms d l r) :
    itemBranes t.2 = itemBranes l ∪ itemBranes r := by
  have hS := isStack_joinOpen hl hr
  have hM := PairEmbedding.IsMatch.of_joinOpen hl hr (front := []) (back := []) (D := []) hS
    (p := fun _ => true) (fun _ _ => rfl) (by simp [item_embedPair]) (by simp) (by simp)
    (fun _ _ _ _ _ => rfl) (by simp)
  refine ((forall₂_and_left (p := fun t => itemBranes t.2 = itemBranes l ∪ itemBranes r)
    (R := fun _ _ => True) _ _).1 ((forall₂_mem (hM.forall₂_glueTerms hl hr d)).imp
      fun t G ⟨⟨g, e, hg, hm, _⟩, hG⟩ => ⟨?_, trivial⟩)).1 t ht
  obtain ⟨p, -, hp, hthin⟩ := hm.keep
  have h₁ : itemBranes (g.filterMap lowerItem) = itemBranes g := by
    refine itemBranes_filterMap fun x hx => ?_
    rcases x with v | w | ⟨c | c, w⟩ | ⟨a, b⟩ | ⟨c | c, a⟩ | ⟨o | o, a⟩ | ⟨o | o, a⟩
    case annulus.inr =>
      have := hg.annulus_perm.mem_iff.1 (mem_filterMap.2 ⟨_, hx, rfl⟩)
      simp at this
    all_goals simp [lowerItem]
  have h₂ : itemBranes (G.filter p) = itemBranes G := by
    rw [← filterMap_eq_filter]
    refine itemBranes_filterMap fun x hx => ?_
    cases hpx : p x
    · obtain ⟨t, -, -, -, rfl | rfl⟩ := hthin x hx hpx <;> simp [Option.guard, hpx]
    · simp [Option.guard, hpx]
  simp only [item_embedPair, filterMap_some, nil_append, append_nil] at hp
  rw [e, ← itemBranes_joinOpen, ← hS.itemBranes_glueCircles hG, h₁, ← hp, h₂]

omit hl hr in
/-- **The union of two surfaces** has the branes of both. -/
theorem itemBranes_disjointUnion {α' β' : OpenClosedBoundary L} (l : CellList α β)
    (r : CellList α' β') : itemBranes (l.disjointUnion r) = itemBranes l ∪ itemBranes r := by
  rw [disjointUnion, union, itemBranes_append, itemBranes_map fun x _ => by simp,
    itemBranes_map fun x _ => by simp]

/-- The branes of the intervals of an object. -/
def _root_.OpenClosedBoundary.branes (α : OpenClosedBoundary L) : Set L :=
  Set.range α.src ∪ Set.range α.tgt

omit hl hr in
/-- **Strips and thin annuli** have the branes of the intervals that they join. -/
theorem itemBranes_relabelling (eC : Fin α.numClosed ≃ Fin β.numClosed)
    (eO : Fin α.numOpen ≃ Fin β.numOpen) :
    itemBranes (relabelling α β eC eO) = α.branes := by
  ext v
  simp only [mem_itemBranes, relabelling, OpenClosedBoundary.branes]
  simp [mem_wordBranes, or_and_right, exists_or]
  exact or_comm.trans (or_congr (exists_congr fun _ => eq_comm) (exists_congr fun _ => eq_comm))

end CellList

end ChainFactorization
