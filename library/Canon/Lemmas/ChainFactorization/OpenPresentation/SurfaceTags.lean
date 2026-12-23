/-
The intervals at the slots of a surface without closed boundaries.
-/
import Canon.ChainFactorization.SurfaceCells
import Canon.Lemmas.ChainFactorization.Cellular.SurfaceSlots
import Mathlib.Data.List.Rotate
import Mathlib.Data.List.Nodup

/-!
# Named intervals of a surface

In a surface without closed boundaries every slot is an interval, from the brane of the corner
before it to that of the corner after it.  A tag is the name of a slot or of an outgoing boundary
together with its interval.  All tags of the slots can be read from the words of the discs, and
the tags of the incoming boundaries and of the ends of edges and outgoing boundaries are the same
ones in another order.

## Main results

* `CellList.IsNodal.tags_perm`: the two lists of tags are permutations of one another.
-/

universe u

namespace ChainFactorization

/-- A name of a slot or of an outgoing boundary together with an interval. -/
abbrev CornerTag (L : Type u) : Type u := (ℕ ⊕ ℕ) × (L × L)

variable {L : Type u} {W CI OI OO : Type}

/-- The intervals of the open boundaries of an object, in their order. -/
def openIntervals (α : OpenClosedBoundary L) : List (L × L) :=
  (List.finRange α.numOpen).map fun o => (α.src o, α.tgt o)

/-- The tags of the outgoing boundaries. -/
def outTags (β : OpenClosedBoundary L) : List (CornerTag L) :=
  (List.finRange β.numOpen).map fun o => (Sum.inr o.val, (β.src o, β.tgt o))

/-- The corners of a word that carry branes. -/
def corners (w : List (ℕ × Option L)) : List (ℕ × L) := w.filterMap fun p => p.2.map (p.1, ·)

/-- The tags of a cyclic word: the interval at a slot runs from the brane of the preceding corner
to that of its own. -/
def cornerTags (v : List (ℕ × L)) : List (CornerTag L) :=
  List.zipWith (fun p q => (Sum.inl q.1, (p.2, q.2))) (v.rotate (v.length - 1)) v

/-- The corner tags are named by their slots. -/
theorem map_fst_cornerTags (v : List (ℕ × L)) :
    (cornerTags v).map Prod.fst = v.map fun q => Sum.inl q.1 := by
  refine List.ext_getElem (by simp [cornerTags]) fun i h₁ h₂ => ?_
  simp [cornerTags]

/-- Moving the first corner to the end rotates the tags. -/
theorem cornerTags_rotate (v : List (ℕ × L)) (k : ℕ) :
    cornerTags (v.rotate k) = (cornerTags v).rotate k := by
  simp only [cornerTags, List.length_rotate]
  rw [List.zipWith_rotate_distrib _ _ _ _ (by simp)]
  simp only [List.rotate_rotate, add_comm]

/-- Renamed corners give renamed tags. -/
theorem cornerTags_map (f : ℕ → ℕ) (v : List (ℕ × L)) :
    cornerTags (v.map (Prod.map f id)) = (cornerTags v).map (Prod.map (Sum.map f id) id) := by
  simp only [cornerTags, List.length_map, ← List.map_rotate, List.map_zipWith,
    List.zipWith_map]
  rfl

namespace CellItem

/-- The tags emitted by an edge or an outgoing boundary, `T` giving the intervals at the slots: an
edge from `a` to `b` emits first `b` and then `a`, an outgoing boundary first its slot and then
its output. -/
def emitTags {m : ℕ} (T : ℕ → Option (L × L)) : CellItem L W CI OI (Fin m) → List (CornerTag L)
  | edge a b =>
    match T b with
    | some (p, q) => [(Sum.inl b, (p, q)), (Sum.inl a, (q, p))]
    | none => []
  | openOut o b =>
    match T b with
    | some (p, q) => [(Sum.inl b, (p, q)), (Sum.inr o.val, (q, p))]
    | none => []
  | _ => []

/-- The tags of the slots of an item. -/
def slotTags (x : CellItem L W CI OI OO) : List (CornerTag L) := cornerTags (corners x.word)

end CellItem

namespace CellList

variable {α β : OpenClosedBoundary L} (l : CellList α β)

/-- The tags of all slots. -/
def slotTags : List (CornerTag L) := l.flatMap CellItem.slotTags

/-- The interval at a slot. -/
def intervalAt (a : ℕ) : Option (L × L) :=
  (l.slotTags.find? fun t => t.1 = Sum.inl a).map Prod.snd

/-- The tag at a slot. -/
def tagAt (a : ℕ) : Option (CornerTag L) := (l.intervalAt a).map (Sum.inl a, ·)

/-- The tags of the incoming boundaries, in their order. -/
def inTags : List (CornerTag L) :=
  (List.finRange α.numOpen).map fun o =>
    (Sum.inl (((l.filterMap CellItem.openInIndex).lookup o).getD 0), (α.src o, α.tgt o))

/-- The incoming tags carry the incoming intervals. -/
theorem map_snd_inTags : l.inTags.map Prod.snd = openIntervals α := by
  simp [inTags, openIntervals]

/-- The outgoing tags carry the outgoing intervals. -/
theorem map_snd_outTags : (outTags β).map Prod.snd = openIntervals β := by
  simp [outTags, openIntervals]

namespace IsNodal

variable {l} (hl : l.IsNodal) (hα : α.numClosed = 0)
include hl

/-- The brane after a slot is the one in its word. -/
theorem labelAfter_eq {x} (hx : x ∈ l) {p : ℕ × Option L} (hp : p ∈ x.word) :
    l.labelAfter p.1 = p.2 := by
  have h : (l.flatMap CellItem.word).lookup p.1 = some p.2 := by
    have hm : p ∈ l.flatMap CellItem.word := List.mem_flatMap.2 ⟨x, hx, hp⟩
    have hn := hl.nodup_slots
    rw [slots] at hn
    generalize l.flatMap CellItem.word = W at hm hn ⊢
    induction W with
    | nil => exact absurd hm List.not_mem_nil
    | cons q t ih =>
      rw [List.map_cons, List.nodup_cons] at hn
      rcases List.mem_cons.1 hm with rfl | hm
      · exact List.lookup_cons_self
      · rw [List.lookup_cons, beq_eq_false_iff_ne.2 fun he => hn.1
          (List.mem_map.2 ⟨p, hm, he⟩)]
        exact ih hm hn.2
  simp [labelAfter, h]

include hα in
/-- Without closed incoming boundaries every corner of every word has a brane. -/
theorem exists_corners {x} (hx : x ∈ l) : ∃ v : List (ℕ × L),
    corners x.word = v ∧ x.word = v.map fun q => (q.1, some q.2) := by
  refine ⟨_, rfl, ?_⟩
  have h : ∀ p ∈ x.word, ∃ b, p.2 = some b := fun p hp => by
    have h := hl.labelAfter_ne_none hα (a := p.1)
      (List.mem_map.2 ⟨p, List.mem_flatMap.2 ⟨x, hx, hp⟩, rfl⟩)
    rw [hl.labelAfter_eq hx hp] at h
    exact Option.ne_none_iff_exists'.1 h
  generalize x.word = w at h
  induction w with
  | nil => rfl
  | cons p t ih =>
    obtain ⟨b, hb⟩ := h p List.mem_cons_self
    have e : corners (p :: t) = (p.1, b) :: corners t := by simp [corners, hb]
    rw [e, List.map_cons, ← ih fun q hq => h q (List.mem_cons_of_mem _ hq)]
    exact congrArg (· :: t) (Prod.ext rfl hb)

include hα in
/-- The names of the tags are the slots. -/
theorem map_fst_slotTags : l.slotTags.map Prod.fst = l.slots.map Sum.inl := by
  rw [CellList.slotTags, List.map_flatMap, slots, List.map_map, List.map_flatMap]
  refine List.flatMap_congr fun x hx => ?_
  obtain ⟨v, hv, hw⟩ := hl.exists_corners hα hx
  rw [CellItem.slotTags, map_fst_cornerTags, hv, hw, List.map_map]
  rfl

include hα in
/-- The tags of the slots are distinct. -/
theorem nodup_slotTags : l.slotTags.Nodup :=
  List.Nodup.of_map Prod.fst
    (by rw [hl.map_fst_slotTags hα]; exact hl.nodup_slots.map Sum.inl_injective)

include hα in
/-- A tag of a slot is found at its slot. -/
theorem intervalAt_of_mem {a : ℕ} {i : L × L} (h : (Sum.inl a, i) ∈ l.slotTags) :
    l.intervalAt a = some i := by
  have hn : (l.slotTags.map Prod.fst).Nodup := by
    rw [hl.map_fst_slotTags hα]; exact hl.nodup_slots.map Sum.inl_injective
  rw [intervalAt]
  generalize l.slotTags = W at h hn ⊢
  induction W with
  | nil => exact absurd h List.not_mem_nil
  | cons q t ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 h with rfl | h
    · rw [List.find?_cons_of_pos (by simp)]
      rfl
    · rw [List.find?_cons_of_neg (by
        simpa using fun he => hn.1 (List.mem_map.2 ⟨_, h, he.symm⟩))]
      exact ih h hn.2

include hα in
/-- The interval at a slot runs between the branes beside it. -/
theorem exists_intervalAt {a : ℕ} (ha : a ∈ l.slots) : ∃ p q, l.intervalAt a = some (p, q) ∧
    l.labelBefore a = some p ∧ l.labelAfter a = some q := by
  classical
  obtain ⟨⟨a', b⟩, hm, rfl⟩ := List.mem_map.1 ha
  obtain ⟨x, hx, hp⟩ := List.mem_flatMap.1 hm
  obtain ⟨v, hv, hw⟩ := hl.exists_corners hα hx
  rw [hw] at hp
  obtain ⟨i, hi, hie⟩ := List.getElem_of_mem hp
  rw [List.length_map] at hi
  simp only [List.getElem_map, Prod.mk.injEq] at hie
  obtain ⟨rfl, rfl⟩ := hie
  -- the preceding corner
  obtain ⟨j, hj, hji⟩ : ∃ j < v.length, (j + 1) % v.length = i :=
    ⟨(i + (v.length - 1)) % v.length, Nat.mod_lt _ (by omega), by
      rw [Nat.mod_add_mod, show i + (v.length - 1) + 1 = i + v.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hi]⟩
  have hnodup : (x.word.map Prod.fst).Nodup := by
    have h := hl.nodup_slots
    rw [slots_eq_flatten] at h
    exact (List.nodup_flatten.1 h).1 _ (List.mem_map.2 ⟨x, hx, rfl⟩)
  have hnext : l.next v[j].1 = v[i].1 := by
    have hn := hl.nodup_slots
    rw [slots_eq_flatten] at hn
    have hjm : v[j].1 ∈ x.word.map Prod.fst := by
      rw [hw, List.map_map]
      exact List.mem_map.2 ⟨v[j], List.getElem_mem hj, rfl⟩
    rw [next_eq, prod_formPerm_apply_of_mem hn (List.mem_map.2 ⟨x, hx, rfl⟩) hjm]
    have he : v[j].1 = (x.word.map Prod.fst)[j]'(by simp [hw, hj]) := by simp [hw]
    rw [he, List.formPerm_apply_getElem _ hnodup]
    simp only [hw, List.length_map, List.getElem_map, hji]
  refine ⟨v[j].2, v[i].2, hl.intervalAt_of_mem hα (List.mem_flatMap.2 ⟨x, hx, ?_⟩), ?_, ?_⟩
  · rw [CellItem.slotTags, hv, List.mem_iff_getElem]
    refine ⟨i, by simp [cornerTags, hi], ?_⟩
    have hjr : (i + (v.length - 1)) % v.length = j := by
      conv_lhs => rw [← hji]
      rw [Nat.mod_add_mod, show j + 1 + (v.length - 1) = j + v.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hj]
    simp [cornerTags, List.getElem_rotate, hjr]
  · rw [← hnext, labelBefore_next]
    exact hl.labelAfter_eq hx (p := (v[j].1, some v[j].2))
      (by rw [hw]; exact List.mem_map.2 ⟨v[j], List.getElem_mem hj, rfl⟩)
  · exact hl.labelAfter_eq hx (p := (v[i].1, some v[i].2))
      (by rw [hw]; exact List.mem_map.2 ⟨v[i], List.getElem_mem hi, rfl⟩)

include hα in
/-- The tags of the slots are the tags at the slots. -/
theorem slotTags_eq_filterMap : l.slotTags = l.slots.filterMap l.tagAt := by
  have h : l.slots.map Sum.inl = l.slotTags.map Prod.fst := (hl.map_fst_slotTags hα).symm
  have h' : ∀ t ∈ l.slotTags, ∀ a, t.1 = Sum.inl a → l.tagAt a = some t := fun t ht a he => by
    obtain ⟨n, i⟩ := t
    subst he
    rw [tagAt, hl.intervalAt_of_mem hα ht]
    rfl
  generalize l.slotTags = W at h h'
  generalize l.slots = V at h
  induction W generalizing V with
  | nil => simp_all
  | cons t W ih =>
    rcases V with _ | ⟨a, V⟩
    · simp at h
    · simp only [List.map_cons, List.cons.injEq] at h
      rw [List.filterMap_cons, h' t List.mem_cons_self a h.1.symm,
        ← ih (fun u hu => h' u (List.mem_cons_of_mem _ hu)) V h.2]

/-- The slot of an incoming boundary. -/
theorem lookup_openIn {o : Fin α.numOpen} {a : ℕ} (h : CellItem.openIn o a ∈ l) :
    (l.filterMap CellItem.openInIndex).lookup o = some a := by
  have hn := hl.openIn_perm.nodup_iff.2 (List.nodup_finRange _)
  have hm : (o, a) ∈ l.filterMap CellItem.openInIndex := List.mem_filterMap.2 ⟨_, h, rfl⟩
  generalize l.filterMap CellItem.openInIndex = W at hn hm ⊢
  induction W with
  | nil => exact absurd hm List.not_mem_nil
  | cons q t ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 hm with rfl | hm
    · exact List.lookup_cons_self
    · rw [List.lookup_cons, beq_eq_false_iff_ne.2 fun he => hn.1
        (List.mem_map.2 ⟨_, hm, he⟩)]
      exact ih hn.2 hm

/-- The tags of the incoming boundaries, item by item. -/
theorem inTags_perm : l.inTags.Perm ((l.filterMap CellItem.openInIndex).map fun q =>
    ((Sum.inl q.2, (α.src q.1, α.tgt q.1)) : CornerTag L)) := by
  have h : (l.filterMap CellItem.openInIndex).map (fun q =>
      ((Sum.inl q.2, (α.src q.1, α.tgt q.1)) : CornerTag L)) =
      ((l.filterMap CellItem.openInIndex).map Prod.fst).map fun o =>
        (Sum.inl (((l.filterMap CellItem.openInIndex).lookup o).getD 0), (α.src o, α.tgt o)) := by
    rw [List.map_map]
    refine List.map_congr_left fun q hq => ?_
    obtain ⟨x, hx, hxq⟩ := List.mem_filterMap.1 hq
    cases x <;> simp [CellItem.openInIndex] at hxq
    subst hxq
    simp [hl.lookup_openIn hx]
  rw [h]
  exact (hl.openIn_perm.map _).symm

/-- The tags of the outgoing boundaries, item by item. -/
theorem outTags_perm : (outTags β).Perm ((l.filterMap CellItem.openOutIndex).map fun q =>
    ((Sum.inr q.1.val, (β.src q.1, β.tgt q.1)) : CornerTag L)) := by
  have h := (hl.openOut_perm.map fun o => ((Sum.inr o.val, (β.src o, β.tgt o)) : CornerTag L)).symm
  rwa [List.map_map] at h

include hα in
/-- The tags of the incoming boundaries and the emitted ones are those of the outgoing boundaries
and of the slots. -/
theorem tags_perm : (l.inTags ++ l.flatMap (CellItem.emitTags l.intervalAt)).Perm
    (outTags β ++ l.slotTags) := by
  rw [hl.slotTags_eq_filterMap hα]
  refine ((hl.inTags_perm.append_right _).trans ?_).trans
    (hl.outTags_perm.symm.append (hl.ends_perm.filterMap _))
  rw [List.map_filterMap, List.map_filterMap, List.filterMap_flatMap,
    List.filterMap_eq_flatMap_toList, List.filterMap_eq_flatMap_toList]
  refine ((List.flatMap_append_perm l _ _).trans (List.Perm.flatMap_left l fun x hx => ?_)).trans
    (List.flatMap_append_perm l _ _).symm
  cases x with
  | openIn o a =>
    obtain ⟨p, q, hpq, hb, ha⟩ := hl.exists_intervalAt hα (hl.end_mem_slots hx
      (List.mem_singleton.2 rfl))
    obtain ⟨h₁, h₂⟩ := hl.openIn_labels o a hx
    rw [hb] at h₁; rw [ha] at h₂
    simp only [Option.some.injEq] at h₁ h₂
    simp [CellItem.openInIndex, CellItem.openOutIndex, CellItem.emitTags, CellItem.ends, tagAt,
      hpq, h₁, h₂]
  | openOut o b =>
    obtain ⟨p, q, hpq, hb, ha⟩ := hl.exists_intervalAt hα (hl.end_mem_slots hx
      (List.mem_singleton.2 rfl))
    obtain ⟨h₁, h₂⟩ := hl.openOut_labels o b hx
    rw [hb] at h₁; rw [ha] at h₂
    simp only [Option.some.injEq] at h₁ h₂
    simp only [CellItem.openInIndex, CellItem.openOutIndex, CellItem.emitTags, CellItem.ends,
      tagAt, hpq, List.filterMap_cons, List.filterMap_nil, Option.map_some, Option.map_none,
      Option.toList_none, Option.toList_some, List.nil_append, h₁, h₂]
    exact List.Perm.swap _ _ _
  | edge a b =>
    obtain ⟨p, q, hpq, hb, ha⟩ := hl.exists_intervalAt hα (hl.end_mem_slots hx
      (x := CellItem.edge a b) (a := b) (by simp [CellItem.ends]))
    obtain ⟨p', q', hpq', hb', ha'⟩ := hl.exists_intervalAt hα (hl.end_mem_slots hx
      (x := CellItem.edge a b) (a := a) (by simp [CellItem.ends]))
    obtain ⟨h₁, h₂⟩ := hl.edge_labels a b hx
    rw [ha', hb] at h₁; rw [ha, hb'] at h₂
    simp only [Option.some.injEq] at h₁ h₂
    simp only [CellItem.openInIndex, CellItem.openOutIndex, CellItem.emitTags, CellItem.ends,
      tagAt, hpq, hpq', List.filterMap_cons, List.filterMap_nil, Option.map_some, Option.map_none,
      Option.toList_none, List.nil_append, ← h₁, ← h₂]
    exact List.Perm.swap _ _ _
  | closedIn c a => exact (Fin.cast hα c).elim0
  | freeDisc _ =>
    simp [CellItem.openInIndex, CellItem.openOutIndex, CellItem.emitTags, CellItem.ends]
  | disc _ => simp [CellItem.openInIndex, CellItem.openOutIndex, CellItem.emitTags, CellItem.ends]
  | annulus _ _ =>
    simp [CellItem.openInIndex, CellItem.openOutIndex, CellItem.emitTags, CellItem.ends]

include hα in
/-- The tags that are present before the absorptions are distinct. -/
theorem nodup_tags : (l.inTags ++ l.flatMap (CellItem.emitTags l.intervalAt)).Nodup := by
  refine (hl.tags_perm hα).nodup_iff.2 (List.nodup_append.2 ⟨?_, hl.nodup_slotTags hα, ?_⟩)
  · refine (List.nodup_finRange _).map fun o o' h => ?_
    exact Fin.ext (Sum.inr.inj (congrArg Prod.fst h))
  · intro t ht u hu htu
    subst htu
    obtain ⟨o, -, rfl⟩ := List.mem_map.1 ht
    have h := List.mem_map_of_mem (f := Prod.fst) hu
    rw [hl.map_fst_slotTags hα] at h
    simp at h

end IsNodal

end CellList

end ChainFactorization
