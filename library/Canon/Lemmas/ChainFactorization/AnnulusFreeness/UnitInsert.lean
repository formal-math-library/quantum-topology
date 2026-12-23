/-
Composing with a unit.
-/
import Canon.Lemmas.ChainFactorization.AnnulusFreeness.CellSurface
import Canon.Lemmas.ChainFactorization.Cellular.OpenChains
import Canon.Lemmas.ChainFactorization.CellularUnion.Boundary

/-!
# Composing with a unit

Composing a cell with the unit at `j` adds a disc with one slot at the outgoing boundary `j`, and
every cell with such a disc arises in this way.

* `ChainFactorization.CellList.routeTable_of_mem`: the boundary of a routed strip.
* `ChainFactorization.chainClass_openGlue_unitCell`: the composite with a unit.
* `ChainFactorization.exists_openGlue_unitCell`: a cell with a unit at `j` is such a composite.
-/

universe w u

namespace ChainFactorization

variable {K : Type w} [CommRing K] {L : Type u} {d : ℤ} {α β γ : OpenClosedBoundary L}

/-- A finite injection of slots extends to a renaming of all slots. -/
theorem exists_perm_of_injOn (s : List ℕ) {f : ℕ → ℕ}
    (hf : ∀ a ∈ s, ∀ b ∈ s, f a = f b → a = b) :
    ∃ τ : Equiv.Perm ℕ, ∀ a ∈ s, τ a = f a := by
  induction s with
  | nil => exact ⟨1, by simp⟩
  | cons a s ih =>
    obtain ⟨τ, hτ⟩ := ih fun x hx y hy =>
      hf x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy)
    by_cases ha : a ∈ s
    · exact ⟨τ, fun x hx => hτ x (by rcases List.mem_cons.1 hx with rfl | h <;> assumption)⟩
    · refine ⟨Equiv.swap (τ a) (f a) * τ, fun x hx => ?_⟩
      rw [Equiv.Perm.mul_apply]
      rcases List.mem_cons.1 hx with rfl | h
      · exact Equiv.swap_apply_left _ _
      · have hxa : x ≠ a := fun e => ha (e ▸ h)
        rw [hτ x h, Equiv.swap_apply_of_ne_of_ne]
        · exact fun e => hxa (τ.injective ((hτ x h).trans e))
        · exact fun e => hxa (hf x (List.mem_cons_of_mem a h) a List.mem_cons_self e)

namespace CellItem

/-- Renaming slots by maps that agree on the slots of an item. -/
theorem mapSlots_congr {W CI OI OO : Type} {f g : ℕ → ℕ} (x : CellItem L W CI OI OO)
    (hw : ∀ a ∈ x.word.map Prod.fst, f a = g a) (he : ∀ a ∈ x.ends, f a = g a) :
    x.mapSlots f = x.mapSlots g := by
  cases x with
  | disc v => exact congrArg disc (List.map_congr_left fun z hz =>
      Prod.ext (hw z.1 (List.mem_map_of_mem hz)) rfl)
  | annulus c v => exact congrArg (annulus c) (List.map_congr_left fun z hz =>
      Prod.ext (hw z.1 (List.mem_map_of_mem hz)) rfl)
  | edge a b => simp [mapSlots, he a (by simp [ends]), he b (by simp [ends])]
  | closedIn c a => simp [mapSlots, he a (by simp [ends])]
  | openIn c a => simp [mapSlots, he a (by simp [ends])]
  | openOut c a => simp [mapSlots, he a (by simp [ends])]
  | freeDisc c => rfl

end CellItem

namespace CellList

/-- A routed strip keeps its outgoing boundary, and no other boundary is routed. -/
theorem routeTable_apply (σ : Fin β.numOpen → Option (Fin γ.numOpen)) :
    ∀ S : List (Strip β γ), (S.map (·.1)).Nodup →
      (∀ z ∈ S, routeTable σ S z.1 = some z.2.1) ∧
        ∀ i, i ∉ S.map (·.1) → routeTable σ S i = σ i := by
  intro S
  induction S generalizing σ with
  | nil => simp [routeTable]
  | cons z S ih =>
    intro hn
    rw [List.map_cons, List.nodup_cons] at hn
    obtain ⟨h₁, h₂⟩ := ih (Function.update σ z.1 (some z.2.1)) hn.2
    refine ⟨fun y hy => ?_, fun i hi => ?_⟩
    · rcases List.mem_cons.1 hy with rfl | hy
      · exact (h₂ y.1 hn.1).trans (Function.update_self _ _ _)
      · exact h₁ y hy
    · rw [List.map_cons, List.mem_cons, not_or] at hi
      exact (h₂ i hi.2).trans (Function.update_of_ne hi.1 _ _)

/-- A boundary with a strip is routed to it. -/
theorem routeTable_of_mem {S : List (Strip β γ)} (hn : (S.map (·.1)).Nodup) {z : Strip β γ}
    (hz : z ∈ S) : routeTable (fun _ => none) S z.1 = some z.2.1 :=
  (routeTable_apply _ S hn).1 z hz

/-- A boundary without a strip is not routed. -/
theorem routeTable_of_notMem {S : List (Strip β γ)} (hn : (S.map (·.1)).Nodup)
    {i : Fin β.numOpen} (hi : i ∉ S.map (·.1)) : routeTable (fun _ => none) S i = none :=
  (routeTable_apply _ S hn).2 i hi

variable {T : OpenClosedBoundary L} (j : Fin T.numOpen)

/-- An item of the first cell of a composite with the unit at `j`. -/
def insertItem :
    CellItem L (Fin 0) (Fin α.numClosed) (Fin α.numOpen) (Fin (T.numOpen - 1)) →
      CellItem L (Fin T.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin T.numOpen)
  | .freeDisc l => .freeDisc l
  | .disc v => .disc (v.map (Prod.map (2 * ·) id))
  | .annulus c _ => c.elim0
  | .edge a b => .edge (2 * a) (2 * b)
  | .closedIn c a => .closedIn c (2 * a)
  | .openIn o a => .openIn o (2 * a)
  | .openOut i a => .openOut (dropSlot j i) (2 * a)

/-- A cell with a disc with one slot added at `j`. -/
def insertUnit (l : CellList α (dropBoundary T j)) : CellList α T :=
  .disc [(1, some (T.src j))] :: .openOut j 1 :: l.map (insertItem j)

end CellList

open CellList

variable {T : OpenClosedBoundary L} {j : Fin T.numOpen}

/-- **The composite with a unit** adds a disc with one slot. -/
theorem chainClass_openGlue_unitCell (hT : T.numClosed = 0) (hj : T.src j = T.tgt j)
    {l : CellList α (dropBoundary T j)} (hl : l.IsNodal) :
    chainClass K d (openGlue l (unitCell T j)) = chainClass K d (insertUnit j l) ∧
      (insertUnit j l).IsNodal := by
  obtain ⟨e, hs⟩ := chainClass_openGlue_strips (K := K) (d := d)
    (X := ([.disc [(0, some (T.src j))], .openOut j 0] : CellList (dropBoundary T j) T))
    (S := unitStrips T j) rfl hl (isNodal_unitCell j hT hj)
  have hkeys : ((unitStrips T j).map (·.1)).Nodup := by
    simpa [unitStrips, Function.comp_def] using List.nodup_finRange (T.numOpen - 1)
  have hX : ([.disc [(0, some (T.src j))], .openOut j 0] : CellList (dropBoundary T j) T).filterMap
      (glueRightItem (α := α)) = [.disc [(1, some (T.src j))], .openOut j 1] := by
    simp [glueRightItem]
  have hroute : ∀ s, l.filterMap (routeItem (routeTable (fun _ => none) (unitStrips T j)) s) =
      l.map (insertItem j) := by
    intro s
    rw [← List.filterMap_eq_map]
    refine List.filterMap_congr fun x _ => ?_
    cases x with
    | annulus c v => exact c.elim0
    | openOut i a =>
      have := routeTable_of_mem hkeys (z := (i, dropSlot j i, 2 * i.val + 1, 2 * i.val + 2))
        (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩)
      simp only [routeItem, this]
      rfl
    | _ => rfl
  rw [hX, hroute] at e hs
  exact ⟨e, hs⟩

/-- An outgoing boundary with a disc of one slot has one brane. -/
theorem src_eq_tgt_of_unit {l : CellList α T} (hl : l.IsNodal) {b : ℕ} {lb : Option L}
    (hd : CellItem.disc [(b, lb)] ∈ l) (ho : CellItem.openOut j b ∈ l) :
    T.src j = T.tgt j ∧ lb = some (T.src j) := by
  have hn : l.next b = b := by
    rw [next_apply_of_mem_word hl.nodup_slots hd (by simp [CellItem.word])]
    simp [CellItem.word]
  have ha : l.labelAfter b = lb :=
    labelAfter_eq (a := b) (v := lb) hl.nodup_slots hd (by simp [CellItem.word])
  have hb : l.labelBefore b = lb := by
    conv_lhs => rw [← hn]
    rw [labelBefore_next, ha]
  obtain ⟨h₁, h₂⟩ := hl.openOut_labels j b ho
  rw [ha] at h₂
  rw [hb, h₂] at h₁
  exact ⟨Option.some.inj h₁, h₂⟩

/-- An item of a cell without the unit at `j`. -/
def removeItem (j : Fin T.numOpen) :
    CellItem L (Fin T.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin T.numOpen) →
      Option (CellItem L (Fin 0) (Fin α.numClosed) (Fin α.numOpen) (Fin (T.numOpen - 1)))
  | .freeDisc l => some (.freeDisc l)
  | .disc v => some (.disc v)
  | .annulus _ _ => none
  | .edge a b => some (.edge a b)
  | .closedIn c a => some (.closedIn c a)
  | .openIn o a => some (.openIn o a)
  | .openOut i a => if h : i = j then none else some (.openOut (undropSlot j i h) a)

/-- What is left of a surface when a unit at `j` is removed is a surface. -/
theorem isNodal_removeUnit (hα : α.numClosed = 0) (hT : T.numClosed = 0)
    {pre post : CellList α T} {b : ℕ} {lb : Option L}
    (hl : CellList.IsNodal (pre ++ .disc [(b, lb)] :: .openOut j b :: post)) :
    CellList.IsNodal ((pre ++ post).filterMap (removeItem j) :
      CellList α (dropBoundary T j)) := by
  have hl' : CellList.IsNodal (.disc [(b, lb)] :: .openOut j b :: (pre ++ post) : CellList α T) :=
    hl.of_perm (List.perm_append_comm_assoc pre [_, _] post)
  clear hl
  generalize pre ++ post = m at hl' ⊢
  clear pre post
  have hout := hl'.openOut_perm
  simp only [List.filterMap_cons, CellItem.openOutIndex, List.map_cons] at hout
  have hjm : ∀ a, CellItem.openOut j a ∉ m := fun a ha =>
    (List.nodup_cons.1 (hout.nodup_iff.2 (List.nodup_finRange _))).1
      (List.mem_map.2 ⟨_, List.mem_filterMap.2 ⟨_, ha, rfl⟩, rfl⟩)
  set m' : CellList α (dropBoundary T j) := m.filterMap (removeItem j) with hm'
  -- the items that are left have their words and ends
  have hwords : m'.flatMap CellItem.word = m.flatMap CellItem.word ∧
      m'.flatMap CellItem.ends = m.flatMap CellItem.ends := by
    rw [hm']
    clear hout hl' hm' m'
    induction m with
    | nil => exact ⟨rfl, rfl⟩
    | cons x m ih =>
      obtain ⟨i₁, i₂⟩ := ih fun a ha => hjm a (List.mem_cons_of_mem x ha)
      cases x with
      | annulus c v => exact (Fin.cast hT c).elim0
      | openOut i a =>
        have hi : i ≠ j := fun e => hjm a (e ▸ List.mem_cons_self)
        simp [removeItem, hi, CellItem.word, CellItem.ends, i₁, i₂]
      | _ => simp [removeItem, CellItem.word, CellItem.ends, i₁, i₂]
  have hslots : m'.slots = m.slots := by rw [slots, slots, hwords.1]
  have hn := hl'.nodup_slots
  simp only [slots, List.flatMap_cons, CellItem.word, List.cons_append, List.nil_append,
    List.map_cons] at hn
  obtain ⟨hbm, hnm⟩ := List.nodup_cons.1 hn
  have hn' : m'.slots.Nodup := hslots ▸ hnm
  -- an item that is left comes from one with the same word
  have hback : ∀ x ∈ m', ∃ y ∈ m, removeItem j y = some x ∧ y.word = x.word := fun x hx => by
    obtain ⟨y, hy, hyx⟩ := List.mem_filterMap.1 hx
    refine ⟨y, hy, hyx, ?_⟩
    cases y <;> simp [removeItem] at hyx
    case openOut i a => obtain ⟨_, rfl⟩ := hyx; rfl
    all_goals (subst hyx; rfl)
  have hlab : ∀ a ∈ m'.slots,
      m'.labelAfter a = (CellList.labelAfter (.disc [(b, lb)] :: .openOut j b :: m) a) ∧
      m'.labelBefore a = CellList.labelBefore (.disc [(b, lb)] :: .openOut j b :: m) a := by
    have hafter : ∀ a ∈ m'.slots, m'.labelAfter a =
        CellList.labelAfter (.disc [(b, lb)] :: .openOut j b :: m) a := fun a ha => by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 ha
      obtain ⟨x, hx, hzx⟩ := List.mem_flatMap.1 hz
      obtain ⟨y, hy, -, hyx⟩ := hback x hx
      rw [labelAfter_eq hn' hx hzx, labelAfter_eq hl'.nodup_slots
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy)) (hyx ▸ hzx)]
    intro a ha
    refine ⟨hafter a ha, ?_⟩
    have hp := next_symm_mem_of_nodup (l := m') ha
    have hnext : CellList.next (.disc [(b, lb)] :: .openOut j b :: m) (m'.next.symm a) = a := by
      obtain ⟨z, hz, hzp⟩ := List.mem_map.1 hp
      obtain ⟨x, hx, hzx⟩ := List.mem_flatMap.1 hz
      obtain ⟨y, hy, -, hyx⟩ := hback x hx
      rw [← hzp, next_apply_of_mem_word hl'.nodup_slots
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy)) (hyx ▸ List.mem_map_of_mem hzx),
        hyx, ← next_apply_of_mem_word hn' hx (List.mem_map_of_mem hzx), hzp,
        Equiv.apply_symm_apply]
    rw [labelBefore, hafter _ hp, labelBefore, (Equiv.symm_apply_eq _).2 hnext.symm]
  have hnone : ∀ a ∈ m'.slots, m'.labelAfter a ≠ none := fun a ha h => by
    refine hl'.labelAfter_ne_none hα ?_ ((hlab a ha).1 ▸ h)
    simp only [slots, List.flatMap_cons, CellItem.word, List.cons_append, List.nil_append,
      List.map_cons]
    exact List.mem_cons_of_mem _ (show a ∈ m.slots from hslots ▸ ha)
  have hendmem : ∀ x ∈ m', ∀ a ∈ x.ends, a ∈ m'.slots := fun x hx a ha => by
    have h : a ∈ m.flatMap CellItem.ends := hwords.2 ▸ List.mem_flatMap.2 ⟨x, hx, ha⟩
    have hp := hl'.ends_perm
    simp only [slots, List.flatMap_cons, CellItem.word, CellItem.ends, List.cons_append,
      List.nil_append, List.map_cons] at hp
    rw [hslots]
    exact hp.cons_inv.mem_iff.1 h
  exact ⟨hn', by
      rw [hwords.2, hslots]
      have hp := hl'.ends_perm
      simp only [slots, List.flatMap_cons, CellItem.word, CellItem.ends, List.cons_append,
        List.nil_append, List.map_cons] at hp
      exact hp.cons_inv, List.Perm.of_eq (List.eq_nil_iff_forall_not_mem.2 fun c => c.elim0), by
      rw [List.eq_nil_iff_forall_not_mem.2 (fun c => (Fin.cast hα c).elim0 :
          ∀ c, c ∉ List.finRange α.numClosed),
        List.eq_nil_iff_forall_not_mem.2 (fun c => (Fin.cast hα c).elim0 :
          ∀ c, c ∉ (m'.filterMap CellItem.closedInIndex).map Prod.fst)], by
      refine (List.Perm.of_eq ?_).trans hl'.openIn_perm
      rw [hm', List.filterMap_filterMap]
      simp only [List.filterMap_cons, CellItem.openInIndex]
      refine congrArg _ (List.filterMap_congr fun x _ => ?_)
      cases x with
      | openOut i a => simp only [removeItem]; split <;> rfl
      | _ => rfl, by
      have hp := hout.trans (perm_cons_dropSlot j).symm
      refine (List.map_perm_map_iff (dropSlot_injective j)).1 ?_
      refine (List.Perm.of_eq ?_).trans hp.cons_inv
      rw [hm', List.filterMap_filterMap, List.map_map, List.map_filterMap, List.map_filterMap]
      refine List.filterMap_congr fun x hx => ?_
      cases x with
      | openOut i a =>
        have hi : i ≠ j := fun e => hjm a (e ▸ hx)
        simp [removeItem, hi, CellItem.openOutIndex, dropSlot_undropSlot]
      | _ => rfl, fun v hv => by
      obtain ⟨y, hy, hyv, -⟩ := hback _ hv
      cases y <;> simp [removeItem] at hyv
      subst hyv
      exact hl'.disc_ne_nil _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy)),
    fun c => c.elim0, fun a a' h => by
      have ha := hlab a (hendmem _ h a (by simp [CellItem.ends]))
      have ha' := hlab a' (hendmem _ h a' (by simp [CellItem.ends]))
      rw [ha.1, ha.2, ha'.1, ha'.2]
      obtain ⟨y, hy, hyv, -⟩ := hback _ h
      cases y <;> simp [removeItem] at hyv
      obtain ⟨rfl, rfl⟩ := hyv
      exact hl'.edge_labels _ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy)),
    fun o a h => by
      obtain ⟨y, hy, hyv, -⟩ := hback _ h
      cases y <;> simp [removeItem] at hyv
      obtain ⟨rfl, rfl⟩ := hyv
      rw [(hlab _ (hendmem _ h _ List.mem_cons_self)).1,
        (hlab _ (hendmem _ h _ List.mem_cons_self)).2]
      exact hl'.openIn_labels _ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy)),
    fun o a h => by
      obtain ⟨y, hy, hyv, -⟩ := hback _ h
      cases y <;> simp [removeItem] at hyv
      obtain ⟨⟨hi, ho⟩, rfl⟩ := hyv
      rw [(hlab _ (hendmem _ h _ List.mem_cons_self)).1,
        (hlab _ (hendmem _ h _ List.mem_cons_self)).2]
      have := hl'.openOut_labels _ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy))
      simpa [← ho, dropSlot_undropSlot] using this, fun c => (Fin.cast hα c).elim0,
    fun a ha h => absurd h (hnone a ha), fun a ha => by
      obtain ⟨c, -⟩ := mem_closedInSlots.1 ha
      exact (Fin.cast hα c).elim0⟩

/-- **A cell with a unit at `j` is a composite with the unit.** -/
theorem exists_openGlue_unitCell (hα : α.numClosed = 0) (hT : T.numClosed = 0)
    {pre post : CellList α T} {b : ℕ} {lb : Option L}
    (hl : CellList.IsNodal (pre ++ .disc [(b, lb)] :: .openOut j b :: post)) :
    ∃ l' : CellList α (dropBoundary T j), l'.IsNodal ∧
      chainClass K d (pre ++ .disc [(b, lb)] :: .openOut j b :: post) =
        chainClass K d (openGlue l' (unitCell T j)) := by
  obtain ⟨hj, rfl⟩ := src_eq_tgt_of_unit hl (List.mem_append_right _ List.mem_cons_self)
    (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hl₀ := isNodal_removeUnit hα hT hl
  refine ⟨_, hl₀, ?_⟩
  rw [(chainClass_openGlue_unitCell (K := K) (d := d) hT hj hl₀).1]
  have e₂ := chainClass_move_block (K := K) (d := d) []
    [.disc [(b, some (T.src j))], .openOut j b] pre post
    (by simp [CellList.degree, CellItem.degree, CellItem.cellDim, CellItem.detCount])
  simp only [List.nil_append, List.cons_append] at e₂
  rw [← e₂]
  set m : CellList α T := pre ++ post with hm
  obtain ⟨τ, hτ⟩ := exists_perm_of_injOn (b :: m.slots)
    (f := fun x => if x = b then 1 else 2 * x) fun x _ y _ e => by
      split_ifs at e <;> omega
  refine ((chainClass_map_mapSlots (K := K) τ _).symm).trans (congrArg _ ?_)
  have hs := hl.of_perm (List.perm_append_comm_assoc pre [_, _] post)
  simp only [List.cons_append, List.nil_append, ← hm] at hs
  simp only [List.map_cons, insertUnit, CellItem.mapSlots, List.map_nil, Prod.map, id,
    hτ b List.mem_cons_self, if_pos, List.map_filterMap]
  refine congrArg (List.cons _) (congrArg (List.cons _) ?_)
  rw [← List.filterMap_eq_map]
  refine List.filterMap_congr fun x hx => ?_
  have hbx : b ∉ m.slots := by
    have h := hs.nodup_slots
    simp only [slots, List.flatMap_cons, CellItem.word, List.cons_append, List.nil_append,
      List.map_cons] at h
    exact (List.nodup_cons.1 h).1
  have hword : ∀ a ∈ x.word.map Prod.fst, τ a = 2 * a := fun a ha => by
    have hm : a ∈ m.slots := by
      rw [slots_eq_flatten]
      exact List.mem_flatten.2 ⟨_, List.mem_map.2 ⟨x, hx, rfl⟩, ha⟩
    rw [hτ a (List.mem_cons_of_mem _ hm), if_neg fun e : a = b => hbx (e ▸ hm)]
  have hend : ∀ a ∈ x.ends, τ a = 2 * a := fun a ha => by
    have h := hs.ends_perm
    simp only [slots, List.flatMap_cons, CellItem.word, CellItem.ends, List.cons_append,
      List.nil_append, List.map_cons] at h
    have hm : a ∈ m.slots := h.cons_inv.mem_iff.1 (List.mem_flatMap.2 ⟨x, hx, ha⟩)
    rw [hτ a (List.mem_cons_of_mem _ hm), if_neg fun e : a = b => hbx (e ▸ hm)]
  rw [Function.comp_apply, CellItem.mapSlots_congr x hword hend]
  cases x with
  | annulus c v => exact (Fin.cast hT c).elim0
  | openOut i a =>
    have hi : i ≠ j := fun e => by
      have h := hs.openOut_perm.nodup_iff.2 (List.nodup_finRange _)
      simp only [List.filterMap_cons, CellItem.openOutIndex, List.map_cons] at h
      exact (List.nodup_cons.1 h).1 (List.mem_map.2 ⟨_, List.mem_filterMap.2 ⟨_, hx, rfl⟩, e⟩)
    simp [removeItem, hi, insertItem, CellItem.mapSlots, dropSlot_undropSlot]
  | _ => simp [removeItem, insertItem, CellItem.mapSlots]

end ChainFactorization
