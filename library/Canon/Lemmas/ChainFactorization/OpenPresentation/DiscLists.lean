/-
Surfaces made of discs alone, written down from the cycles of a permutation.
-/
import Canon.Lemmas.ChainFactorization.OpenPresentation.CycleWords
import Canon.Lemmas.ChainFactorization.OpenPresentation.GenerationMoves

/-!
# Unions of discs

A surface without edges is a union of discs.  It is determined, up to a sign, by the permutation
that carries each open boundary to the next one along its disc, and by the branes of the discs
without marked points; every permutation that fits the branes occurs.

## Main definitions

* `ChainFactorization.CellList.IsDiscs`: a union of discs with its permutation.
* `ChainFactorization.CellList.ofWords`: the union of discs with given words.

## Main results

* `ChainFactorization.CellList.IsDiscs.upToSign`: uniqueness.
* `ChainFactorization.CellList.exists_isDiscs`: existence.
* `ChainFactorization.CellList.IsDiscs.reindex`: other names of the boundaries.
-/

universe w u

namespace ChainFactorization

open CellItem

variable {L : Type u}

/-- The brane of a disc without marked points. -/
def CellItem.freeLabel {W CI OI OO : Type} : CellItem L W CI OI OO → Option L
  | freeDisc l => some l
  | _ => none

/-- The word of a disc with marked points. -/
def CellItem.discWord {W CI OI OO : Type} : CellItem L W CI OI OO → Option (List (ℕ × Option L))
  | disc w => some w
  | _ => none

/-- The slots of an edge. -/
def CellItem.edgeEnds {W CI OI OO : Type} : CellItem L W CI OI OO → Option (ℕ × ℕ)
  | edge a b => some (a, b)
  | _ => none

variable {α α' β β' : OpenClosedBoundary L}

namespace CellList

/-- The slot `a` carries the open boundary `e`. -/
def HasEnd (l : CellList α β) : Fin α.numOpen ⊕ Fin β.numOpen → ℕ → Prop
  | .inl o, a => openIn o a ∈ l
  | .inr o, a => openOut o a ∈ l

/-- A union of discs without edges: `π` is the next open boundary along the discs, `s` are the
branes of the discs without marked points. -/
structure IsDiscs (l : CellList α β) (π : Equiv.Perm (Fin α.numOpen ⊕ Fin β.numOpen))
    (s : Multiset L) : Prop where
  isNodal : l.IsNodal
  edge_notMem : ∀ a b, edge a b ∉ l
  next_eq : ∀ e a b, l.HasEnd e a → l.HasEnd (π e) b → l.next a = b
  free : (l.filterMap freeLabel : Multiset L) = s

variable {l l' : CellList α β} {π : Equiv.Perm (Fin α.numOpen ⊕ Fin β.numOpen)} {s : Multiset L}

/-- Every open boundary of a surface has a slot. -/
theorem IsNodal.exists_hasEnd (hl : l.IsNodal) (e : Fin α.numOpen ⊕ Fin β.numOpen) :
    ∃ a, l.HasEnd e a := by
  rcases e with o | o
  · have h := hl.openIn_perm.mem_iff.2 (List.mem_finRange o)
    obtain ⟨⟨o', a⟩, h₁, rfl⟩ := List.mem_map.1 h
    obtain ⟨x, hx, h₂⟩ := List.mem_filterMap.1 h₁
    cases x <;> simp [openInIndex] at h₂
    obtain ⟨rfl, rfl⟩ := h₂
    exact ⟨_, hx⟩
  · have h := hl.openOut_perm.mem_iff.2 (List.mem_finRange o)
    obtain ⟨⟨o', a⟩, h₁, rfl⟩ := List.mem_map.1 h
    obtain ⟨x, hx, h₂⟩ := List.mem_filterMap.1 h₁
    cases x <;> simp [openOutIndex] at h₂
    obtain ⟨rfl, rfl⟩ := h₂
    exact ⟨_, hx⟩

/-- The slot of an open boundary is a slot of the surface. -/
theorem HasEnd.mem_slots {e : Fin α.numOpen ⊕ Fin β.numOpen} {a : ℕ} (h : l.HasEnd e a)
    (hl : l.IsNodal) : a ∈ l.slots := by
  rcases e with o | o
  · exact hl.end_mem_slots h (List.mem_singleton_self a)
  · exact hl.end_mem_slots h (List.mem_singleton_self a)

/-- A slot carries at most one open boundary. -/
theorem HasEnd.eq {e e' : Fin α.numOpen ⊕ Fin β.numOpen} {a : ℕ} (h : l.HasEnd e a)
    (h' : l.HasEnd e' a) (hl : l.IsNodal) : e = e' := by
  rcases e with o | o <;> rcases e' with o' | o' <;>
    have := hl.eq_of_mem_ends h h' (List.mem_singleton_self a) (List.mem_singleton_self a) <;>
    simp_all

/-- The branes beside the slot of an open boundary. -/
theorem HasEnd.labels {e : Fin α.numOpen ⊕ Fin β.numOpen} {a : ℕ} (h : l.HasEnd e a)
    (hl : l.IsNodal) : l.labelBefore a = some (Sum.elim α.src β.tgt e) ∧
      l.labelAfter a = some (Sum.elim α.tgt β.src e) := by
  rcases e with o | o
  · exact hl.openIn_labels o a h
  · exact hl.openOut_labels o a h

/-- The branes of open boundaries that follow one another on a disc fit. -/
theorem IsDiscs.label_eq (h : l.IsDiscs π s) (e : Fin α.numOpen ⊕ Fin β.numOpen) :
    Sum.elim α.tgt β.src e = Sum.elim α.src β.tgt (π e) := by
  obtain ⟨a, ha⟩ := h.isNodal.exists_hasEnd e
  obtain ⟨b, hb⟩ := h.isNodal.exists_hasEnd (π e)
  have h₁ := (ha.labels h.isNodal).2
  have h₂ := (hb.labels h.isNodal).1
  rw [← h.next_eq e a b ha hb, labelBefore_next, h₁] at h₂
  exact Option.some_injective _ h₂

/-- Unions of discs with other names of the boundaries. -/
theorem IsDiscs.reindex (h : l.IsDiscs π s) (e : BoundaryIso α α') (f : BoundaryIso β β') :
    (l.reindex e f).IsDiscs ((e.intervals.sumCongr f.intervals).permCongr π) s := by
  have hend : ∀ {x a}, (l.reindex e f).HasEnd (e.intervals.sumCongr f.intervals x) a ↔
      l.HasEnd x a := by
    rintro (o | o) a
    · simp only [HasEnd, CellList.reindex, List.mem_map, Equiv.sumCongr_apply, Sum.map_inl]
      constructor
      · rintro ⟨x, hx, hxo⟩
        cases x <;> simp [transport] at hxo
        obtain ⟨rfl, rfl⟩ := hxo
        exact hx
      · exact fun hx => ⟨_, hx, rfl⟩
    · simp only [HasEnd, CellList.reindex, List.mem_map, Equiv.sumCongr_apply, Sum.map_inr]
      constructor
      · rintro ⟨x, hx, hxo⟩
        cases x <;> simp [transport] at hxo
        obtain ⟨rfl, rfl⟩ := hxo
        exact hx
      · exact fun hx => ⟨_, hx, rfl⟩
  refine ⟨h.isNodal.reindex e f, fun a b hab => ?_, fun x a b ha hb => ?_, ?_⟩
  · obtain ⟨x, hx, hxo⟩ := List.mem_map.1 hab
    cases x <;> simp [transport] at hxo
    obtain ⟨rfl, rfl⟩ := hxo
    exact h.edge_notMem _ _ hx
  · obtain ⟨x, rfl⟩ := (e.intervals.sumCongr f.intervals).surjective x
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply] at hb
    rw [next_reindex]
    exact h.next_eq x a b (hend.1 ha) (hend.1 hb)
  · rw [← h.free, CellList.reindex, List.filterMap_map]
    congr 2
    funext x
    cases x <;> rfl

/-- The slot that follows a slot of a disc. -/
theorem next_getElem (hl : l.slots.Nodup) {w : List (ℕ × Option L)} (hw : disc w ∈ l) {i : ℕ}
    (hi : i < w.length) :
    l.next w[i].1 = (w[(i + 1) % w.length]'(Nat.mod_lt _ (i.zero_le.trans_lt hi))).1 := by
  have hn : (w.map Prod.fst).Nodup := by
    rw [slots_eq_flatten, List.nodup_flatten] at hl
    exact hl.1 _ (List.mem_map_of_mem hw)
  refine (next_apply_of_mem_word hl hw (List.mem_map_of_mem (List.getElem_mem hi))).trans ?_
  have := List.formPerm_apply_getElem (w.map Prod.fst) hn i (by simpa using hi)
  simpa [word] using this

/-- The slot of an open boundary in a list of discs written down from words. -/
def endSlot : Fin α.numOpen ⊕ Fin β.numOpen → ℕ :=
  Sum.elim (fun o => 2 * o.val) fun o => 2 * o.val + 1

theorem endSlot_injective : Function.Injective (endSlot (α := α) (β := β)) := by
  rintro (o | o) (o' | o') h <;> simp only [endSlot, Sum.elim_inl, Sum.elim_inr] at h
  · exact congrArg _ (Fin.ext (by omega))
  · omega
  · omega
  · exact congrArg _ (Fin.ext (by omega))

/-- A disc with a slot at each letter of a word of open boundaries. -/
def wordDisc (u : List (Fin α.numOpen ⊕ Fin β.numOpen)) :
    CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen) :=
  disc (u.map fun e => (endSlot e, some (Sum.elim α.tgt β.src e)))

variable (α β) in
/-- The open boundaries at their slots. -/
def endItems : CellList α β :=
  (List.finRange α.numOpen).map (fun o => openIn o (endSlot (β := β) (.inl o))) ++
    (List.finRange β.numOpen).map fun o => openOut o (endSlot (α := α) (.inr o))

/-- The discs with the words `W` and the discs without marked points with the branes `t`. -/
def ofWords (W : List (List (Fin α.numOpen ⊕ Fin β.numOpen))) (t : List L) : CellList α β :=
  W.map wordDisc ++ (t.map freeDisc ++ endItems α β)

variable {W : List (List (Fin α.numOpen ⊕ Fin β.numOpen))} {t : List L}

theorem flatMap_word_ofWords : (ofWords W t).flatMap CellItem.word =
    W.flatten.map fun e => (endSlot e, some (Sum.elim α.tgt β.src e)) := by
  have h₁ : (t.map freeDisc : CellList α β).flatMap CellItem.word = [] := by
    simp [List.flatMap_map, word]
  have h₂ : (endItems α β).flatMap CellItem.word = [] := by
    simp [endItems, List.flatMap_map, word]
  rw [ofWords, List.flatMap_append, List.flatMap_append, h₁, h₂, List.append_nil, List.append_nil,
    List.flatMap_map, List.map_flatten, List.flatMap_def]
  rfl

theorem slots_ofWords : (ofWords W t).slots = W.flatten.map endSlot := by
  rw [slots, flatMap_word_ofWords, List.map_map]
  rfl

theorem nodup_slots_ofWords (hW : W.flatten.Nodup) : (ofWords W t).slots.Nodup := by
  rw [slots_ofWords]
  exact hW.map endSlot_injective

/-- Along the discs an open boundary is followed by the next letter of its word. -/
theorem next_ofWords (h : IsCycleWords π W) {e : Fin α.numOpen ⊕ Fin β.numOpen}
    (he : e ∈ W.flatten) : (ofWords W t).next (endSlot e) = endSlot (π e) := by
  obtain ⟨u, hu, heu⟩ := List.mem_flatten.1 he
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem heu
  have hx : wordDisc u ∈ ofWords W t := List.mem_append_left _ (List.mem_map_of_mem hu)
  have := next_getElem (nodup_slots_ofWords h.nodup) hx (i := i) (by simpa using hi)
  simpa [h.apply_getElem u hu i hi] using this

/-- The branes beside the slots of discs that are written down from words. -/
theorem labels_ofWords (h : IsCycleWords π W) {e : Fin α.numOpen ⊕ Fin β.numOpen}
    (he : e ∈ W.flatten) :
    (ofWords W t).labelAfter (endSlot e) = some (Sum.elim α.tgt β.src e) ∧
      (ofWords W t).labelBefore (endSlot (π e)) = some (Sum.elim α.tgt β.src e) := by
  have h₁ : (ofWords W t).labelAfter (endSlot e) = some (Sum.elim α.tgt β.src e) := by
    obtain ⟨u, hu, heu⟩ := List.mem_flatten.1 he
    exact labelAfter_eq (nodup_slots_ofWords h.nodup)
      (List.mem_append_left _ (List.mem_map_of_mem hu)) (List.mem_map_of_mem heu)
  refine ⟨h₁, ?_⟩
  rw [← next_ofWords h he, labelBefore_next, h₁]

theorem ends_ofWords : (ofWords W t).flatMap CellItem.ends =
    ((List.finRange α.numOpen).map Sum.inl ++ (List.finRange β.numOpen).map Sum.inr).map
      endSlot := by
  have h₁ : (W.map wordDisc).flatMap CellItem.ends = [] := by
    simp [List.flatMap_map, wordDisc, ends]
  have h₂ : (t.map freeDisc : CellList α β).flatMap CellItem.ends = [] := by
    simp [List.flatMap_map, ends]
  rw [ofWords, List.flatMap_append, List.flatMap_append, h₁, h₂, List.nil_append, List.nil_append,
    endItems, List.flatMap_append, List.flatMap_map, List.flatMap_map, List.map_append,
    List.map_map, List.map_map, List.map_eq_flatMap, List.map_eq_flatMap]
  rfl

/-- **The discs of a permutation** that fits the branes form a surface. -/
theorem isDiscs_ofWords (hα : α.numClosed = 0) (hβ : β.numClosed = 0) (h : IsCycleWords π W)
    (hW : ∀ e, e ∈ W.flatten)
    (hπ : ∀ e, Sum.elim α.tgt β.src e = Sum.elim α.src β.tgt (π e)) :
    (ofWords W t).IsDiscs π t := by
  have hbefore : ∀ e, (ofWords W t).labelBefore (endSlot e) =
      some (Sum.elim α.src β.tgt e) := fun e => by
    obtain ⟨e, rfl⟩ := π.surjective e
    rw [(labels_ofWords h (hW e)).2, hπ]
  have hitem : ∀ x ∈ ofWords W t, (∃ u ∈ W, x = wordDisc u) ∨ (∃ m, x = freeDisc m) ∨
      (∃ o, x = openIn o (endSlot (β := β) (.inl o))) ∨
        ∃ o, x = openOut o (endSlot (α := α) (.inr o)) := fun x hx => by
    simp only [ofWords, endItems, List.mem_append, List.mem_map] at hx
    rcases hx with ⟨u, hu, rfl⟩ | ⟨m, -, rfl⟩ | ⟨o, -, rfl⟩ | ⟨o, -, rfl⟩
    · exact .inl ⟨u, hu, rfl⟩
    · exact .inr (.inl ⟨m, rfl⟩)
    · exact .inr (.inr (.inl ⟨o, rfl⟩))
    · exact .inr (.inr (.inr ⟨o, rfl⟩))
  have hin : ∀ o a, openIn o a ∈ ofWords W t → a = endSlot (.inl o) := fun o a hx => by
    rcases hitem _ hx with ⟨u, -, h⟩ | ⟨m, h⟩ | ⟨o', h⟩ | ⟨o', h⟩ <;> simp [wordDisc] at h
    obtain ⟨rfl, h⟩ := h
    exact h
  have hout : ∀ o a, openOut o a ∈ ofWords W t → a = endSlot (.inr o) := fun o a hx => by
    rcases hitem _ hx with ⟨u, -, h⟩ | ⟨m, h⟩ | ⟨o', h⟩ | ⟨o', h⟩ <;> simp [wordDisc] at h
    obtain ⟨rfl, h⟩ := h
    exact h
  have hedge : ∀ a b, edge a b ∉ ofWords W t := fun a b hx => by
    rcases hitem _ hx with ⟨u, -, h⟩ | ⟨m, h⟩ | ⟨o', h⟩ | ⟨o', h⟩ <;> simp [wordDisc] at h
  have hends : ((ofWords W t).flatMap CellItem.ends).Perm (ofWords W t).slots := by
    rw [ends_ofWords, slots_ofWords]
    refine List.Perm.map _ ((List.perm_ext_iff_of_nodup ?_ h.nodup).2 fun e => ?_)
    · exact List.nodup_append.2 ⟨(List.nodup_finRange _).map Sum.inl_injective,
        (List.nodup_finRange _).map Sum.inr_injective, by simp⟩
    · rcases e with o | o <;> simp [hW]
  refine ⟨isNodal_of_local hα hβ (nodup_slots_ofWords h.nodup) hends ?_ ?_ ?_ ?_ ?_ ?_ ?_, hedge,
    ?_, ?_⟩
  · simp [ofWords, endItems, List.filterMap_map, Function.comp_def, openInIndex, wordDisc]
  · simp [ofWords, endItems, List.filterMap_map, Function.comp_def, openOutIndex, wordDisc]
  · intro w hw
    rcases hitem _ hw with ⟨u, hu, h'⟩ | ⟨m, h'⟩ | ⟨o', h'⟩ | ⟨o', h'⟩ <;> simp [wordDisc] at h'
    subst h'
    simpa using h.ne_nil u hu
  · intro z hz
    rw [flatMap_word_ofWords] at hz
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 hz
    simp
  · exact fun a b hab => absurd hab (hedge a b)
  · rintro o a ha
    obtain rfl := hin o a ha
    exact ⟨hbefore _, (labels_ofWords h (hW _)).1⟩
  · rintro o a ha
    obtain rfl := hout o a ha
    exact ⟨hbefore _, (labels_ofWords h (hW _)).1⟩
  · have hend : ∀ e a, (ofWords W t).HasEnd e a → a = endSlot e := by
      rintro (o | o) a ha
      exacts [hin o a ha, hout o a ha]
    intro e a b ha hb
    rw [hend e a ha, hend _ b hb, next_ofWords h (hW e)]
  · simp [ofWords, endItems, List.filterMap_map, Function.comp_def, freeLabel, wordDisc]

/-- **Discs exist** for every permutation that fits the branes. -/
theorem exists_isDiscs (hα : α.numClosed = 0) (hβ : β.numClosed = 0)
    (hπ : ∀ e, Sum.elim α.tgt β.src e = Sum.elim α.src β.tgt (π e)) (s : Multiset L) :
    ∃ l : CellList α β, l.IsDiscs π s := by
  obtain ⟨W, hW, hmem⟩ := exists_isCycleWords π
  induction s using Quotient.inductionOn with
  | h t => exact ⟨_, isDiscs_ofWords (t := t) hα hβ hW hmem hπ⟩

/-- A list without closed boundaries, sorted by kinds. -/
theorem perm_sorted (hα : α.numClosed = 0) (hβ : β.numClosed = 0) : ∀ l : CellList α β,
    l.Perm ((l.filterMap edgeEnds).map (fun p => edge p.1 p.2) ++
      ((l.filterMap discWord).map disc ++ ((l.filterMap freeLabel).map freeDisc ++
        ((l.filterMap openInIndex).map (fun p => openIn p.1 p.2) ++
          (l.filterMap openOutIndex).map fun p => openOut p.1 p.2))))
  | [] => .refl _
  | x :: l => by
    refine ((perm_sorted hα hβ l).cons x).trans ?_
    cases x with
    | freeDisc m =>
      exact List.perm_middle.symm.trans (.append_left _ List.perm_middle.symm)
    | disc w => exact List.perm_middle.symm
    | annulus c => exact (hβ ▸ c).elim0
    | edge a b => exact .refl _
    | closedIn c => exact (hα ▸ c).elim0
    | openIn o a =>
      exact List.perm_middle.symm.trans (.append_left _
        (List.perm_middle.symm.trans (.append_left _ List.perm_middle.symm)))
    | openOut o a =>
      exact List.perm_middle.symm.trans (.append_left _ (List.perm_middle.symm.trans
        (.append_left _ (List.perm_middle.symm.trans (.append_left _ List.perm_middle.symm)))))

variable {K : Type w} [CommRing K] {d : ℤ}

/-- An open boundary of a union of discs has one slot. -/
theorem IsDiscs.hasEnd_inj (h : l.IsDiscs π s) {e : Fin α.numOpen ⊕ Fin β.numOpen} {a b : ℕ}
    (ha : l.HasEnd e a) (hb : l.HasEnd e b) : a = b := by
  obtain ⟨c, hc⟩ := h.isNodal.exists_hasEnd (π.symm e)
  rw [← h.next_eq _ c a hc (by rwa [π.apply_symm_apply]),
    ← h.next_eq _ c b hc (by rwa [π.apply_symm_apply])]

/-- **The normal form** of a union of discs. -/
theorem IsDiscs.exists_upToSign_ofWords (h : l.IsDiscs π s) (hα : α.numClosed = 0)
    (hβ : β.numClosed = 0) : ∃ (W : List (List (Fin α.numOpen ⊕ Fin β.numOpen))) (t : List L),
      IsCycleWords π W ∧ (∀ e, e ∈ W.flatten) ∧ (t : Multiset L) = s ∧
        UpToSign K d l (ofWords W t) := by
  have hl := h.isNodal
  choose slot hslot using hl.exists_hasEnd
  have hinj : Function.Injective slot := fun e e' he => (hslot e).eq (he ▸ hslot e') hl
  have hend : ∀ {e a}, l.HasEnd e a → a = slot e := fun ha => h.hasEnd_inj ha (hslot _)
  let F : Fin α.numOpen ⊕ Fin β.numOpen → ℕ × Option L :=
    fun e => (slot e, some (Sum.elim α.tgt β.src e))
  have hcorner : ∀ z ∈ l.flatMap CellItem.word, z ∈ Set.range F := by
    rintro ⟨a, v⟩ hz
    obtain ⟨x, hx, hxz⟩ := List.mem_flatMap.1 hz
    obtain ⟨y, hy, hay⟩ := hl.exists_end (List.mem_map_of_mem (f := Prod.fst) hz)
    obtain ⟨e, he⟩ : ∃ e, l.HasEnd e a := by
      cases y with
      | freeDisc m => simp [ends] at hay
      | disc w => simp [ends] at hay
      | annulus c w => simp [ends] at hay
      | edge b c => exact absurd hy (h.edge_notMem b c)
      | closedIn c => exact (hα ▸ c).elim0
      | openIn o b => exact ⟨.inl o, by simp only [ends, List.mem_singleton] at hay; exact hay ▸ hy⟩
      | openOut o b =>
        exact ⟨.inr o, by simp only [ends, List.mem_singleton] at hay; exact hay ▸ hy⟩
    exact ⟨e, Prod.ext (hend he).symm
      ((he.labels hl).2.symm.trans (labelAfter_eq hl.nodup_slots hx hxz))⟩
  have hdisc : ∀ w ∈ l.filterMap discWord, disc w ∈ l := fun w hw => by
    obtain ⟨x, hx, hxw⟩ := List.mem_filterMap.1 hw
    cases x <;> simp [discWord] at hxw
    exact hxw ▸ hx
  obtain ⟨W, hW⟩ : l.filterMap discWord ∈ Set.range (List.map (List.map F)) := by
    rw [Set.range_list_map, Set.range_list_map]
    exact fun w hw z hz => hcorner z (List.mem_flatMap.2 ⟨_, hdisc w hw, hz⟩)
  have hWl : ∀ u ∈ W, disc (u.map F) ∈ l := fun u hu => hdisc _ (hW ▸ List.mem_map_of_mem hu)
  have hp := perm_sorted hα hβ l
  have h0 : l.filterMap edgeEnds = [] := List.filterMap_eq_nil_iff.2 fun x hx => by
    cases x with
    | edge a b => exact absurd hx (h.edge_notMem a b)
    | _ => rfl
  rw [h0, List.map_nil, List.nil_append] at hp
  have hslots : l.slots.Perm (W.flatten.map slot) := by
    have hq := (hp.flatMap_right CellItem.word).map Prod.fst
    rw [← hW] at hq
    have e : (((W.map (List.map F)).map disc ++ ((l.filterMap freeLabel).map freeDisc ++
        ((l.filterMap openInIndex).map (fun p => openIn p.1 p.2) ++
          (l.filterMap openOutIndex).map fun p => openOut p.1 p.2)) : CellList α β).flatMap
            CellItem.word).map Prod.fst = W.flatten.map slot := by
      simp [word, List.map_flatten, List.flatMap_def, Function.comp_def, F]
    exact e ▸ hq
  have hcyc : IsCycleWords π W := by
    refine ⟨.of_map slot (hslots.nodup_iff.1 hl.nodup_slots), fun u hu h0 => ?_,
      fun u hu i hi => ?_⟩
    · exact hl.disc_ne_nil _ (hWl u hu) (by simp [h0])
    · refine hinj ?_
      have h₁ := next_getElem hl.nodup_slots (hWl u hu) (i := i) (by simpa using hi)
      rw [← h.next_eq _ _ _ (hslot u[i]) (hslot _)]
      simpa [F] using h₁
  have hmem : ∀ e, e ∈ W.flatten := fun e => by
    obtain ⟨e', he', e₁⟩ := List.mem_map.1 (hslots.mem_iff.1 ((hslot e).mem_slots hl))
    exact hinj e₁ ▸ he'
  refine ⟨W, l.filterMap freeLabel, hcyc, hmem, h.free, ?_⟩
  let φ : ℕ → ℕ := Function.extend slot endSlot 0
  have hφ : ∀ e, φ (slot e) = endSlot e := fun e => hinj.extend_apply _ _ e
  have hsl : ∀ a ∈ l.slots, ∃ e, slot e = a := fun a ha => by
    obtain ⟨e, -, he⟩ := List.mem_map.1 (hslots.mem_iff.1 ha)
    exact ⟨e, he⟩
  have h₁ : UpToSign K d l (l.map (mapSlots φ)) := UpToSign.of_rename hl fun a ha b hb e => by
    obtain ⟨x, rfl⟩ := hsl a ha
    obtain ⟨y, rfl⟩ := hsl b hb
    rw [hφ, hφ] at e
    rw [endSlot_injective e]
  refine h₁.trans (.of_perm h₁.1 ((hp.map _).trans ?_))
  rw [← hW, List.map_append, List.map_append, List.map_append, ofWords, endItems]
  refine .append (.of_eq ?_) (.append (.of_eq ?_) (.append ?_ ?_))
  · simp [List.map_map, Function.comp_def, mapSlots, wordDisc, F, hφ]
  · simp [List.map_map, Function.comp_def, mapSlots]
  · refine .trans (.of_eq ?_) (hl.openIn_perm.map fun o => openIn o (endSlot (β := β) (.inl o)))
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun p hp => ?_
    obtain ⟨x, hx, hxp⟩ := List.mem_filterMap.1 hp
    cases x <;> simp [openInIndex] at hxp
    subst hxp
    have := hend (e := .inl _) hx
    simp [mapSlots, this, hφ]
  · refine .trans (.of_eq ?_) (hl.openOut_perm.map fun o => openOut o (endSlot (α := α) (.inr o)))
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun p hp => ?_
    obtain ⟨x, hx, hxp⟩ := List.mem_filterMap.1 hp
    cases x <;> simp [openOutIndex] at hxp
    subst hxp
    have := hend (e := .inr _) hx
    simp [mapSlots, this, hφ]

/-- A disc may begin with any of its slots. -/
theorem upToSign_rotate (pre post : CellList α β) : ∀ (n : ℕ) (w : List (ℕ × Option L)),
    IsNodal (pre ++ disc w :: post) →
      UpToSign K d (pre ++ disc w :: post) (pre ++ disc (w.rotate n) :: post)
  | 0, w, h => by
    rw [List.rotate_zero]
    exact .refl h
  | n + 1, [], h => by
    rw [List.rotate_nil]
    exact .refl h
  | n + 1, q :: w, h => by
    have h₁ : UpToSign K d (pre ++ disc (q :: w) :: post) (pre ++ disc (w ++ [q]) :: post) :=
      .of_relation (c := ((((q :: w).length - 3 : ℕ) : ℤ)).negOnePow) h (.rotate pre post q w)
    rw [List.rotate_cons_succ]
    exact h₁.trans (upToSign_rotate pre post n (w ++ [q]) h₁.1)

/-- Every disc may begin with any of its slots. -/
theorem upToSign_of_forall₂ {W W' : List (List (Fin α.numOpen ⊕ Fin β.numOpen))}
    (h : List.Forall₂ (· ~r ·) W W') : ∀ (pre post : CellList α β),
      IsNodal (pre ++ (W.map wordDisc ++ post)) →
        UpToSign K d (pre ++ (W.map wordDisc ++ post)) (pre ++ (W'.map wordDisc ++ post)) := by
  induction h with
  | nil => exact fun _ _ hl => .refl hl
  | @cons u v W W' huv _ ih =>
    intro pre post hl
    obtain ⟨n, rfl⟩ := huv
    have h₁ : UpToSign K d (pre ++ wordDisc u :: (W.map wordDisc ++ post))
        (pre ++ wordDisc (u.rotate n) :: (W.map wordDisc ++ post)) := by
      have := upToSign_rotate (K := K) (d := d) pre (W.map wordDisc ++ post) n _ hl
      rwa [← List.map_rotate] at this
    have h₂ := ih (pre ++ [wordDisc (u.rotate n)]) post (by simpa using h₁.1)
    exact h₁.trans (by simpa using h₂)

/-- **Unions of discs with the same next boundaries are alike.** -/
theorem IsDiscs.upToSign (hα : α.numClosed = 0) (hβ : β.numClosed = 0) (h : l.IsDiscs π s)
    (h' : l'.IsDiscs π s) : UpToSign K d l l' := by
  obtain ⟨W, t, hW, hmem, ht, hl⟩ := h.exists_upToSign_ofWords (K := K) (d := d) hα hβ
  obtain ⟨W', t', hW', hmem', ht', hl'⟩ := h'.exists_upToSign_ofWords (K := K) (d := d) hα hβ
  obtain ⟨W'', p, q⟩ := hW.exists_forall₂_isRotated hW'
    ((List.perm_ext_iff_of_nodup hW.nodup hW'.nodup).2 fun e => by simp [hmem, hmem'])
  have h₁ := upToSign_of_forall₂ (K := K) (d := d) q [] (t.map freeDisc ++ endItems α β) hl.1
  have h₂ : UpToSign K d (W''.map wordDisc ++ (t.map freeDisc ++ endItems α β)) (ofWords W' t') :=
    .of_perm h₁.1 (.append (p.map _) (.append_right _
      (.map _ (Multiset.coe_eq_coe.1 (ht.trans ht'.symm)))))
  exact hl.trans (h₁.trans (h₂.trans (hl'.symm h'.isNodal)))

end CellList

end ChainFactorization
