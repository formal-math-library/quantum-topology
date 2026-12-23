/-
The open part of a surface is a surface.
-/
import Canon.Lemmas.ChainFactorization.AnnulusFreeness.Cut
import Canon.Lemmas.ChainFactorization.Cellular.RelationSurface

/-!
# The open part of a surface

If the circles of a surface with open incoming boundary carry the words `w`, cutting it along all
slots of its annuli gives a surface to `cutBoundary β w`: the old slots keep their corners, at
even places, and every slot of an annulus gets a strip to a new interval, at odd places.

* `ChainFactorization.CellList.labelBefore_cut_even`: old corners keep their branes.
* `ChainFactorization.CellList.IsNodal.cut`: the open part is a surface.
-/

universe u

namespace ChainFactorization.CellList

open CellItem

variable {L : Type u} {α β : OpenClosedBoundary L} {l : CellList α β}

/-- The slots are the slots of the items. -/
theorem mem_slots {a : ℕ} : a ∈ l.slots ↔ ∃ x ∈ l, a ∈ x.word.map Prod.fst := by
  simp only [slots_eq_flatten, List.mem_flatten, List.mem_map]
  exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, ha⟩ => ⟨x, hx, List.mem_map.1 ha⟩,
    fun ⟨x, hx, ha⟩ => ⟨_, ⟨x, hx, rfl⟩, List.mem_map.2 ha⟩⟩

/-- The slots of the annuli of a list. -/
def annulusSlots (l : CellList α β) : List ℕ :=
  ((l.filter fun x => x.annulusIndex.isSome).flatMap CellItem.word).map Prod.fst

variable (w : Fin β.numClosed → List L)

/-- The corner after the one before is the corner itself. -/
theorem prevCorner_add_one {n : ℕ} (k : Fin n) : ((prevCorner k : ℕ) + 1) % n = k := by
  cases n with
  | zero => exact k.elim0
  | succ n =>
    have h : prevCorner k + 1 = k := by
      rw [← finRotate_apply]
      exact (finRotate (n + 1)).apply_symm_apply k
    simpa [Fin.val_add] using congrArg Fin.val h

/-- An annulus with the word `w c` becomes one strip for each of its slots, in their order. -/
theorem cutItem_annulus {c : Fin β.numClosed} {v : List (ℕ × Option L)}
    (hv : v.length = (w c).length) :
    cutItem (α := α) w (.annulus c v) = (List.finRange (w c).length).flatMap fun k =>
      cornerStrip w c k (v[k.val]'(k.isLt.trans_eq hv.symm)).1 := by
  simp only [cutItem]
  refine List.flatMap_congr fun k _ => ?_
  rw [List.getElem?_eq_getElem (k.isLt.trans_eq hv.symm)]

/-- Reading a list at all its places gives the list. -/
theorem finRange_map_getElem {A : Type*} {v : List A} {n : ℕ} (hv : v.length = n) :
    ((List.finRange n).map fun k => v[k.val]'(k.isLt.trans_eq hv.symm)) = v := by
  subst hv
  exact List.map_getElem_finRange v

variable {w}

/-- The slots and the ends of the open part: the old ones doubled, and an odd one for each slot
of an annulus. -/
theorem slots_ends_cut : ∀ {l : CellList α β}, HasWords w l →
    (cut w l).slots.Perm (l.slots.map (2 * ·) ++
      ((annulusSlots l).map (2 * · + 1))) ∧
    ((cut w l).flatMap CellItem.ends).Perm ((l.flatMap CellItem.ends).map (2 * ·) ++
      ((annulusSlots l).map (2 * · + 1))) := by
  intro l
  induction l with
  | nil => exact fun _ => ⟨List.Perm.refl _, List.Perm.refl _⟩
  | cons x l ih =>
    intro hw
    obtain ⟨h₁, h₂⟩ := ih fun c v hv => hw c v (List.mem_cons_of_mem _ hv)
    cases x with
    | annulus c v =>
      have hv : v.length = (w c).length := by
        simpa using congrArg List.length (hw c v List.mem_cons_self)
      have e₁ : (cutItem (α := α) w (.annulus c v)).slots.Perm
          ((v.map Prod.fst).map (2 * ·) ++ (v.map Prod.fst).map (2 * · + 1)) := by
        rw [cutItem_annulus w hv]
        simp only [slots, cornerStrip, List.flatMap_assoc, List.map_flatMap, List.flatMap_cons,
          List.flatMap_nil, CellItem.word, List.map_cons, List.map_nil, List.append_nil]
        rw [show v.map Prod.fst = (List.finRange (w c).length).map fun k =>
            (v[k.val]'(k.isLt.trans_eq hv.symm)).1 by
          conv_lhs => rw [← finRange_map_getElem hv]
          rw [List.map_map]; rfl,
          List.map_map, List.map_map]
        refine (List.map_append_flatMap_perm _ _ _).symm.trans (List.perm_append_comm.trans ?_)
        rw [← List.map_eq_flatMap]
        exact List.Perm.refl _
      have e₂ : (cutItem (α := α) w (.annulus c v)).flatMap CellItem.ends =
          (v.map Prod.fst).map (2 * · + 1) := by
        rw [cutItem_annulus w hv]
        conv_rhs => rw [← finRange_map_getElem hv]
        simp [cornerStrip, List.flatMap_assoc, CellItem.ends, List.map_map, Function.comp_def,
          ← List.map_eq_flatMap]
      constructor
      · simp only [cut, annulusSlots, List.flatMap_cons, List.filter_cons, CellItem.annulusIndex,
          Option.isSome_some, if_true, slots, List.flatMap_append, List.map_append,
          CellItem.word] at h₁ e₁ ⊢
        refine (e₁.append h₁).trans ?_
        rw [List.append_assoc, List.append_assoc]
        exact (List.perm_append_comm_assoc _ _ _).append_left _
      · simp only [cut, annulusSlots, List.flatMap_cons, List.filter_cons, CellItem.annulusIndex,
          Option.isSome_some, if_true, List.flatMap_append, List.map_append,
          CellItem.word, CellItem.ends, List.nil_append] at h₂ e₂ ⊢
        rw [e₂]
        exact (h₂.append_left _).trans (List.perm_append_comm_assoc _ _ _)
    | _ =>
      simp only [cut, cutItem, slots, annulusSlots, List.flatMap_cons, List.filter_cons,
        CellItem.annulusIndex, Option.isSome_none, Bool.false_eq_true, if_false,
        List.map_append, CellItem.word, CellItem.ends, List.map_cons, List.map_map,
        List.nil_append, List.cons_append, List.append_assoc] at h₁ h₂ ⊢
      first
        | exact ⟨h₁, h₂⟩
        | exact ⟨h₁, h₂.cons _⟩
        | exact ⟨h₁, (h₂.cons _).cons _⟩
        | exact ⟨(List.Perm.of_eq (List.map_congr_left fun _ _ => rfl)).append h₁, h₂⟩

/-- An item of the open part comes from an item of the cell. -/
theorem mem_cut {y} : y ∈ cut w l ↔ ∃ x ∈ l, y ∈ cutItem (α := α) w x := List.mem_flatMap

variable (hl : l.IsNodal) (hw : HasWords w l)
include hl hw

/-- The open part has no slot twice. -/
theorem nodup_slots_cut : (cut w l).slots.Nodup := by
  rw [(slots_ends_cut hw).1.nodup_iff, List.nodup_append]
  refine ⟨hl.nodup_slots.map fun a b (h : 2 * a = 2 * b) => by omega, ?_, ?_⟩
  · refine (hl.nodup_slots.sublist ?_).map fun a b (h : 2 * a + 1 = 2 * b + 1) => by omega
    exact (List.Sublist.flatMap List.filter_sublist _).map _
  · intro a ha b hb
    obtain ⟨a', -, rfl⟩ := List.mem_map.1 ha
    obtain ⟨b', -, rfl⟩ := List.mem_map.1 hb
    omega

omit hl in
/-- The strip at a slot of an annulus lies in the open part. -/
theorem cornerStrip_subset {c : Fin β.numClosed} {v : List (ℕ × Option L)}
    (hx : CellItem.annulus c v ∈ l) (k : Fin (w c).length) :
    ∃ h : k.val < v.length, cornerStrip w c k (v[k.val]'h).1 ⊆ cut (α := α) w l ∧
      (v[k.val]'h).2 = some ((w c).get k) := by
  have hv : v.length = (w c).length := by simpa using congrArg List.length (hw c v hx)
  refine ⟨k.isLt.trans_eq hv.symm, fun y hy => mem_cut.2 ⟨_, hx, ?_⟩, ?_⟩
  · rw [cutItem_annulus w hv]
    exact List.mem_flatMap.2 ⟨k, List.mem_finRange k, hy⟩
  · have := congrArg (fun u => u[k.val]?) (hw c v hx)
    simpa [List.getElem?_eq_getElem (k.isLt.trans_eq hv.symm : k.val < v.length)] using this

/-- The branes at the two slots of a strip. -/
theorem labels_cornerStrip {c : Fin β.numClosed} {k : Fin (w c).length} {a : ℕ}
    (h : cornerStrip w c k a ⊆ cut (α := α) w l) :
    ((cut w l).labelAfter (2 * a + 1) = some ((w c).get (prevCorner k)) ∧
      (cut w l).labelBefore (2 * a + 1) = some ((w c).get k)) ∧
    ((cut w l).labelAfter (2 * a) = some ((w c).get k) ∧
      (cut w l).labelBefore (2 * a) = some ((w c).get (prevCorner k))) := by
  have hn := nodup_slots_cut hl hw
  have hx := h (List.mem_cons_self (a := _))
  have h₁ := labelAfter_eq hn hx (a := 2 * a + 1) (v := some ((w c).get (prevCorner k)))
    (by simp [CellItem.word])
  have h₂ := labelAfter_eq hn hx (a := 2 * a) (v := some ((w c).get k))
    (by simp [CellItem.word])
  have e₁ : (cut w l).next (2 * a + 1) = 2 * a := by
    rw [next_apply_of_mem_word hn hx (by simp [CellItem.word])]
    simp [CellItem.word]
  have e₂ : (cut w l).next (2 * a) = 2 * a + 1 := by
    rw [next_apply_of_mem_word hn hx (by simp [CellItem.word])]
    simp [CellItem.word]
  exact ⟨⟨h₁, by rw [labelBefore, ← e₂, Equiv.symm_apply_apply]; exact h₂⟩,
    h₂, by rw [labelBefore, ← e₁, Equiv.symm_apply_apply]; exact h₁⟩

/-- Old corners keep the brane after them. -/
theorem labelAfter_cut_even {a : ℕ} (ha : a ∈ l.slots) :
    (cut w l).labelAfter (2 * a) = l.labelAfter a := by
  obtain ⟨x, hx, hax⟩ := mem_slots.1 ha
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hax
  rw [labelAfter_eq hl.nodup_slots hx hz]
  cases x with
  | disc v =>
    exact labelAfter_eq (nodup_slots_cut hl hw) (mem_cut.2 ⟨_, hx, List.mem_cons_self⟩)
      (a := 2 * z.1) (v := z.2) (List.mem_map_of_mem (f := Prod.map (2 * ·) id) hz)
  | annulus c v =>
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
    have hv : v.length = (w c).length := by simpa using congrArg List.length (hw c v hx)
    obtain ⟨_, hs, hz'⟩ := cornerStrip_subset hw hx ⟨i, hi.trans_eq hv⟩
    exact (labels_cornerStrip hl hw hs).2.1.trans hz'.symm
  | _ => simp [CellItem.word] at hz

/-- Old corners keep the brane before them. -/
theorem labelBefore_cut_even {a : ℕ} (ha : a ∈ l.slots) :
    (cut w l).labelBefore (2 * a) = l.labelBefore a := by
  obtain ⟨x, hx, hax⟩ := mem_slots.1 ha
  have hnl := hl.nodup_slots
  cases x with
  | disc v =>
    have hy : CellItem.disc (v.map (Prod.map (2 * ·) id)) ∈ cut (α := α) w l :=
      mem_cut.2 ⟨_, hx, List.mem_cons_self⟩
    set b := l.next.symm a with hb
    have hbm : b ∈ (CellItem.word (.disc v : CellItem L (Fin β.numClosed) (Fin α.numClosed)
        (Fin α.numOpen) (Fin β.numOpen))).map Prod.fst := by
      rw [hb, next_eq, prod_formPerm_symm_apply_of_mem
        (by rw [← slots_eq_flatten]; exact hnl) (List.mem_map.2 ⟨_, hx, rfl⟩) hax]
      exact List.mem_of_formPerm_apply_mem (by rwa [Equiv.apply_symm_apply])
    have hmap : ((CellItem.word (.disc (v.map (Prod.map (2 * ·) id)) : CellItem L (Fin 0)
        (Fin α.numClosed) (Fin α.numOpen) (Fin (cutBoundary β w).numOpen))).map Prod.fst) =
        (v.map Prod.fst).map (2 * ·) := by
      simp [CellItem.word, List.map_map, Function.comp_def]
    have e : (cut w l).next (2 * b) = 2 * a := by
      rw [next_apply_of_mem_word (nodup_slots_cut hl hw) hy (hmap ▸ List.mem_map_of_mem hbm), hmap,
        formPerm_map_apply (fun p q (h : 2 * p = 2 * q) => by omega)]
      exact congrArg (2 * ·) (((next_apply_of_mem_word hnl hx hbm).symm).trans
        (l.next.apply_symm_apply a))
    rw [labelBefore, ← e, Equiv.symm_apply_apply, labelBefore,
      labelAfter_cut_even hl hw (mem_slots.2 ⟨_, hx, hbm⟩)]
  | annulus c v =>
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hax
    simp only [CellItem.word] at hz
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
    have hv : v.length = (w c).length := by simpa using congrArg List.length (hw c v hx)
    obtain ⟨_, hs, -⟩ := cornerStrip_subset hw hx ⟨i, hi.trans_eq hv⟩
    obtain ⟨hj, hs', hz'⟩ := cornerStrip_subset hw hx (prevCorner ⟨i, hi.trans_eq hv⟩)
    rw [(labels_cornerStrip hl hw hs).2.2, ← hz',
      ← labelAfter_eq hnl hx (a := (v[(prevCorner ⟨i, hi.trans_eq hv⟩).val]'hj).1)
        (v := (v[(prevCorner ⟨i, hi.trans_eq hv⟩).val]'hj).2) (List.getElem_mem hj), labelBefore]
    refine congrArg l.labelAfter (Equiv.symm_apply_eq _ |>.2 ?_).symm
    rw [next_apply_of_mem_word hnl hx (List.mem_map_of_mem (List.getElem_mem hj))]
    have hnd : (v.map Prod.fst).Nodup := by
      rw [slots_eq_flatten] at hnl
      exact List.Nodup.sublist (List.sublist_flatten_of_mem (List.mem_map.2 ⟨_, hx, rfl⟩)) hnl
    have := List.formPerm_apply_getElem _ hnd (prevCorner (⟨i,
        hi.trans_eq hv⟩ : Fin (w c).length)).val
      (by simpa using hj)
    simp only [List.getElem_map, List.length_map] at this
    simp only [CellItem.word]
    rw [this]
    congr 2
    exact ((congrArg (_ % ·) hv).trans
      (prevCorner_add_one (⟨i, hi.trans_eq hv⟩ : Fin (w c).length))).symm
  | _ => simp [CellItem.word] at hax

omit hl in
/-- The boundaries of the open part. -/
theorem openOutIndex_cut (hp : (l.filterMap CellItem.annulusIndex).Perm
      (List.finRange β.numClosed))
    (ho : ((l.filterMap CellItem.openOutIndex).map Prod.fst).Perm (List.finRange β.numOpen)) :
    (((cut w l).filterMap CellItem.openOutIndex).map Prod.fst).Perm
      (List.finRange (cutBoundary β w).numOpen) := by
  have key : ∀ m : CellList α β, HasWords w m →
      (((cut w m).filterMap CellItem.openOutIndex).map Prod.fst).Perm
        ((((m.filterMap CellItem.openOutIndex).map Prod.fst).map Sum.inl ++
          (m.filterMap CellItem.annulusIndex).flatMap fun c =>
            (List.finRange (w c).length).map fun k =>
              (Sum.inr ⟨c, k⟩ : Fin β.numOpen ⊕ Σ c, Fin (w c).length)).map (cutSlot β w)) := by
    intro m
    induction m with
    | nil => exact fun _ => List.Perm.refl _
    | cons x m ih =>
      intro h
      have e := ih fun c v hv => h c v (List.mem_cons_of_mem _ hv)
      cases x with
      | annulus c v =>
        have hv : v.length = (w c).length := by
          simpa using congrArg List.length (h c v List.mem_cons_self)
        simp only [cut, List.flatMap_cons, cutItem_annulus w hv, List.filterMap_cons,
          CellItem.openOutIndex, CellItem.annulusIndex, List.filterMap_append,
          List.filterMap_flatMap, cornerStrip, List.filterMap_nil, List.map_append,
          ← List.map_eq_flatMap, List.map_map] at e ⊢
        exact (e.append_left _).trans (List.perm_append_comm_assoc _ _ _)
      | _ =>
        simp only [cut, List.flatMap_cons, cutItem, List.filterMap_cons, CellItem.openOutIndex,
          CellItem.annulusIndex, List.map_append,
          List.map_cons, List.nil_append, List.cons_append] at e ⊢
        first
          | exact e
          | exact e.cons _
  refine (key l hw).trans ((((ho.map _).append (hp.flatMap_right _)).map _).trans ?_)
  refine (List.perm_ext_iff_of_nodup ?_ (List.nodup_finRange _)).2 fun j => ?_
  · refine List.Nodup.map (cutSlot β w).injective (List.nodup_append.2
      ⟨(List.nodup_finRange _).map Sum.inl_injective, List.nodup_flatMap.2 ⟨fun c _ =>
        (List.nodup_finRange _).map fun a b hab => by simpa using hab, ?_⟩, ?_⟩)
    · refine (List.nodup_finRange _).imp fun {c c'} hcc y hy hy' => ?_
      simp only [List.mem_map] at hy hy'
      obtain ⟨k, -, rfl⟩ := hy
      obtain ⟨k', -, hk⟩ := hy'
      exact hcc (congrArg Sigma.fst (Sum.inr_injective hk)).symm
    · intro a ha b hb
      simp only [List.mem_map, List.mem_flatMap] at ha hb
      obtain ⟨o, -, rfl⟩ := ha
      obtain ⟨c, -, k, -, rfl⟩ := hb
      simp
  · obtain ⟨s | ⟨c, k⟩, rfl⟩ := (cutSlot β w).surjective j <;>
      simp [List.mem_flatMap]

/-- **The open part of a surface with open incoming boundary is a surface.** -/
theorem IsNodal.cut (hα : α.numClosed = 0) : (CellList.cut w l).IsNodal := by
  have hn := nodup_slots_cut hl hw
  have hsl := (slots_ends_cut hw).1
  have hnone : ∀ a ∈ (CellList.cut w l).slots, (CellList.cut w l).labelAfter a ≠ none := by
    intro a ha
    rw [hsl.mem_iff, List.mem_append, List.mem_map, List.mem_map] at ha
    rcases ha with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
    · rw [labelAfter_cut_even hl hw hb]
      exact hl.labelAfter_ne_none hα hb
    · obtain ⟨x, hx, hbx⟩ := mem_slots.1 hb
      obtain ⟨hxl, hxa⟩ := List.mem_filter.1 hx
      cases x with
      | annulus c v =>
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hbx
        simp only [CellItem.word] at hz
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
        have hv : v.length = (w c).length := by simpa using congrArg List.length (hw c v hxl)
        obtain ⟨_, hs, -⟩ := cornerStrip_subset hw hxl ⟨i, hi.trans_eq hv⟩
        simp [(labels_cornerStrip hl hw hs).1.1]
      | _ => simp [CellItem.annulusIndex] at hxa
  exact ⟨hn, (slots_ends_cut hw).2.trans
      (((hl.ends_perm.map _).append_right _).trans hsl.symm),
    List.Perm.of_eq (List.eq_nil_iff_forall_not_mem.2 fun c => c.elim0), by
      rw [List.eq_nil_iff_forall_not_mem.2
          (fun c => (Fin.cast hα c).elim0 : ∀ c, c ∉ List.finRange α.numClosed),
        List.eq_nil_iff_forall_not_mem.2 (fun c => (Fin.cast hα c).elim0 :
          ∀ c, c ∉ ((CellList.cut w l).filterMap CellItem.closedInIndex).map Prod.fst)], by
      refine (List.Perm.of_eq ?_).trans hl.openIn_perm
      clear hl hn hsl hnone
      induction l with
      | nil => rfl
      | cons x l ih =>
        have e := ih fun c v hv => hw c v (List.mem_cons_of_mem _ hv)
        simp only [CellList.cut, List.flatMap_cons, List.filterMap_append, List.map_append] at e ⊢
        rw [e]
        cases x with
        | annulus c v =>
          rw [cutItem_annulus w (by simpa using congrArg List.length (hw c v List.mem_cons_self))]
          simp [cornerStrip, CellItem.openInIndex, List.filterMap_flatMap, List.filterMap_cons]
        | _ => simp [cutItem, CellItem.openInIndex, List.filterMap_cons],
    openOutIndex_cut hw hl.annulus_perm hl.openOut_perm, by
      intro v hv
      obtain ⟨x, hx, hvx⟩ := mem_cut.1 hv
      cases x with
      | disc u =>
        obtain rfl : v = u.map (Prod.map (2 * ·) id) := by simpa [cutItem] using hvx
        simpa using hl.disc_ne_nil _ hx
      | annulus c u =>
        rw [cutItem_annulus w (by simpa using congrArg List.length (hw c u hx))] at hvx
        simp [cornerStrip] at hvx
        obtain ⟨k, rfl⟩ := hvx
        simp
      | _ => simp [cutItem] at hvx, fun c => c.elim0, by
      intro a b h
      obtain ⟨x, hx, hax⟩ := mem_cut.1 h
      cases x with
      | edge p q =>
        obtain ⟨rfl, rfl⟩ : a = 2 * p ∧ b = 2 * q := by simpa [cutItem] using hax
        have hp := hl.end_mem_slots hx (a := p) (by simp [CellItem.ends])
        have hq := hl.end_mem_slots hx (a := q) (by simp [CellItem.ends])
        rw [labelAfter_cut_even hl hw hp, labelAfter_cut_even hl hw hq,
          labelBefore_cut_even hl hw hp, labelBefore_cut_even hl hw hq]
        exact hl.edge_labels p q hx
      | annulus c u =>
        rw [cutItem_annulus w (by simpa using congrArg List.length (hw c u hx))] at hax
        simp [cornerStrip] at hax
      | _ => simp [cutItem] at hax, by
      intro o a h
      obtain ⟨x, hx, hax⟩ := mem_cut.1 h
      cases x with
      | openIn o' p =>
        obtain ⟨rfl, rfl⟩ : o = o' ∧ a = 2 * p := by simpa [cutItem] using hax
        have hp := hl.end_mem_slots hx (a := p) (by simp [CellItem.ends])
        rw [labelBefore_cut_even hl hw hp, labelAfter_cut_even hl hw hp]
        exact hl.openIn_labels o p hx
      | annulus c u =>
        rw [cutItem_annulus w (by simpa using congrArg List.length (hw c u hx))] at hax
        simp [cornerStrip] at hax
      | _ => simp [cutItem] at hax, by
      intro j a h
      obtain ⟨x, hx, hax⟩ := mem_cut.1 h
      cases x with
      | openOut o p =>
        obtain ⟨rfl, rfl⟩ : j = cutSlot β w (.inl o) ∧ a = 2 * p := by simpa [cutItem] using hax
        have hp := hl.end_mem_slots hx (a := p) (by simp [CellItem.ends])
        rw [labelBefore_cut_even hl hw hp, labelAfter_cut_even hl hw hp]
        simpa using hl.openOut_labels o p hx
      | annulus c u =>
        have hv : u.length = (w c).length := by simpa using congrArg List.length (hw c u hx)
        rw [cutItem_annulus w hv] at hax
        obtain ⟨k, -, hk⟩ := List.mem_flatMap.1 hax
        obtain ⟨rfl, rfl⟩ : j = cutSlot β w (.inr ⟨c,
            k⟩) ∧ a = 2 * (u[k.val]'(k.isLt.trans_eq hv.symm)).1 + 1 :=
          by simpa [cornerStrip] using hk
        obtain ⟨_, hs, -⟩ := cornerStrip_subset hw hx k
        rw [(labels_cornerStrip hl hw hs).1.1, (labels_cornerStrip hl hw hs).1.2]
        simp
      | _ => simp [cutItem] at hax, fun c => (Fin.cast hα c).elim0,
    fun a ha h => absurd h (hnone a ha), fun a ha => by
      obtain ⟨c, -⟩ := mem_closedInSlots.1 ha
      exact (Fin.cast hα c).elim0⟩

end ChainFactorization.CellList
