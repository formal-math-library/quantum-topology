/-
The composite of two surfaces along open boundaries is a surface.
-/
import Canon.Lemmas.ChainFactorization.Cellular.OpenGlue
import Canon.Lemmas.ChainFactorization.Cellular.SurfaceSlots

/-!
# Gluing surfaces along open boundaries gives surfaces

In the composite the slots of the second cell are the odd ones and those of the first the even
ones.  Cyclic orders and branes are those of the two cells, and the only new edges join an
outgoing open boundary of the first cell to the matching incoming one of the second, so the
circles of closed incoming boundaries are those of the first cell.

* `ChainFactorization.CellList.next_openGlue_odd`, `next_openGlue_even`: the cyclic orders.
* `ChainFactorization.CellList.labelAfter_openGlue_odd`, `labelAfter_openGlue_even`: the branes.
* `ChainFactorization.CellList.IsNodal.openGlue`: the composite is a surface.
-/

universe u

namespace ChainFactorization

variable {L : Type u}

/-- A key that is not in the image of a renaming is not found. -/
theorem lookup_map_key_eq_none {f : ℕ → ℕ} {β : Type*} (xs : List (ℕ × β)) {y : ℕ}
    (h : ∀ x, f x ≠ y) : (xs.map (Prod.map f id)).lookup y = none := by
  rw [List.lookup_eq_none_iff]
  intro p hp
  obtain ⟨q, -, rfl⟩ := List.mem_map.1 hp
  simpa using (h q.1).symm

/-- With distinct keys lookup finds the value of every pair. -/
theorem lookup_eq_some_of_mem {α β : Type*} [BEq α] [LawfulBEq α] {xs : List (α × β)}
    (hn : (xs.map Prod.fst).Nodup) {p : α × β} (hp : p ∈ xs) : xs.lookup p.1 = some p.2 := by
  induction xs with
  | nil => simp at hp
  | cons q xs ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 hp with rfl | hp'
    · obtain ⟨a, b⟩ := p
      exact List.lookup_cons_self
    · have hne : p.1 ≠ q.1 := fun he => hn.1 (he ▸ List.mem_map_of_mem hp')
      obtain ⟨a, b⟩ := q
      have hne' : (p.1 == a) = false := beq_eq_false_iff_ne.2 hne
      rw [List.lookup_cons, hne']
      exact ih hn.2 hp'

namespace CellList

open CellItem

variable {α β γ : OpenClosedBoundary L} (hβ : β.numClosed = 0)

/-- The words of the second cell keep their slots, at odd places. -/
theorem word_glueRightItem
    (x : CellItem L (Fin γ.numClosed) (Fin β.numClosed) (Fin β.numOpen) (Fin γ.numOpen)) :
    ((glueRightItem (α := α) x).elim [] CellItem.word) =
      x.word.map (Prod.map (2 * · + 1) id) := by
  cases x <;> rfl

include hβ in
/-- The words of the first cell keep their slots, at even places. -/
theorem word_glueLeftItem (s : Fin β.numOpen → Option ℕ)
    (x : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen)) :
    ((glueLeftItem (γ := γ) s x).elim [] CellItem.word) = x.word.map (Prod.map (2 * ·) id) := by
  cases x with
  | annulus c w => exact (Fin.cast hβ c).elim0
  | openOut o b =>
    simp only [glueLeftItem]
    cases s o <;> rfl
  | _ => rfl

/-- If a partial map of items carries the words along `f`, so does it for their concatenation. -/
theorem flatMap_word_filterMap {W CI OI OO W' CI' OI' OO' : Type} (f : ℕ → ℕ)
    (φ : CellItem L W CI OI OO → Option (CellItem L W' CI' OI' OO'))
    (hφ : ∀ x, (φ x).elim [] CellItem.word = x.word.map (Prod.map f id))
    (l : List (CellItem L W CI OI OO)) :
    (l.filterMap φ).flatMap CellItem.word = (l.flatMap CellItem.word).map (Prod.map f id) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have h := hφ x
    cases hx : φ x <;> simp only [hx, Option.elim] at h <;>
      simp [hx, ih, ← h]

/-- If a partial map of items carries the words along an injective `f`, the product of their
cycles is carried along as well, and fixes what is outside of the image. -/
theorem next_filterMap {W CI OI OO W' CI' OI' OO' : Type} {f : ℕ → ℕ}
    (hf : Function.Injective f)
    (φ : CellItem L W CI OI OO → Option (CellItem L W' CI' OI' OO'))
    (hφ : ∀ x, (φ x).elim [] CellItem.word = x.word.map (Prod.map f id))
    (l : List (CellItem L W CI OI OO)) :
    (∀ a, ((l.filterMap φ).map fun x => (x.word.map Prod.fst).formPerm).prod (f a) =
      f ((l.map fun x => (x.word.map Prod.fst).formPerm).prod a)) ∧
      ∀ b, (∀ a, f a ≠ b) →
        ((l.filterMap φ).map fun x => (x.word.map Prod.fst).formPerm).prod b = b := by
  induction l with
  | nil => exact ⟨fun _ => rfl, fun _ _ => rfl⟩
  | cons x l ih =>
    have h := congrArg (List.map Prod.fst) (hφ x)
    rw [List.map_map,
      show (Prod.fst ∘ Prod.map f id : ℕ × Option L → ℕ) = f ∘ Prod.fst from rfl,
      ← List.map_map] at h
    cases hx : φ x with
    | none =>
      rw [hx] at h
      have h1 : x.word.map Prod.fst = [] := by
        simpa using h
      simpa [List.filterMap_cons, hx, h1] using ih
    | some y =>
      rw [hx] at h
      simp only [List.filterMap_cons, hx, List.map_cons, List.prod_cons, Equiv.Perm.mul_apply]
      refine ⟨fun a => ?_, fun b hb => ?_⟩
      · rw [ih.1, ← formPerm_map_apply hf]
        exact congrArg (fun w => List.formPerm w _) h
      · rw [ih.2 b hb]
        refine List.formPerm_apply_of_notMem fun hm => ?_
        rw [show y.word.map Prod.fst = _ from h] at hm
        obtain ⟨a, -, ha⟩ := List.mem_map.1 hm
        exact hb a ha

variable {l : CellList α β} {r : CellList β γ}

include hβ in
/-- The words of the composite. -/
theorem flatMap_word_openGlue :
    (openGlue l r).flatMap CellItem.word =
      (r.flatMap CellItem.word).map (Prod.map (2 * · + 1) id) ++
        (l.flatMap CellItem.word).map (Prod.map (2 * ·) id) := by
  rw [openGlue, List.flatMap_append,
    flatMap_word_filterMap (2 * · + 1) glueRightItem word_glueRightItem,
    flatMap_word_filterMap (2 * ·) (glueLeftItem _) (word_glueLeftItem hβ _)]

include hβ in
/-- The slots of the composite. -/
theorem slots_openGlue :
    (openGlue l r).slots = r.slots.map (2 * · + 1) ++ l.slots.map (2 * ·) := by
  simp only [slots, flatMap_word_openGlue hβ, List.map_append, List.map_map]
  rfl

include hβ in
/-- The next slot at a slot of the second cell. -/
theorem next_openGlue_odd (a : ℕ) : (openGlue l r).next (2 * a + 1) = 2 * r.next a + 1 := by
  rw [next, nextSlot, openGlue, List.map_append, List.prod_append, Equiv.Perm.mul_apply,
    (next_filterMap (f := (2 * ·)) (fun x y h => Nat.eq_of_mul_eq_mul_left two_pos h)
      (glueLeftItem _) (word_glueLeftItem hβ _) l).2 _ (fun b => by omega),
    (next_filterMap (f := (2 * · + 1)) (fun x y h => by simp only at h; omega)
      glueRightItem word_glueRightItem r).1]
  rfl

include hβ in
/-- The next slot at a slot of the first cell. -/
theorem next_openGlue_even (a : ℕ) : (openGlue l r).next (2 * a) = 2 * l.next a := by
  rw [next, nextSlot, openGlue, List.map_append, List.prod_append, Equiv.Perm.mul_apply,
    (next_filterMap (f := (2 * ·)) (fun x y h => Nat.eq_of_mul_eq_mul_left two_pos h)
      (glueLeftItem _) (word_glueLeftItem hβ _) l).1,
    (next_filterMap (f := (2 * · + 1)) (fun x y h => by simp only at h; omega)
      glueRightItem word_glueRightItem r).2 _ (fun b => by omega)]
  rfl

include hβ in
/-- The brane after a slot of the second cell. -/
theorem labelAfter_openGlue_odd (a : ℕ) :
    (openGlue l r).labelAfter (2 * a + 1) = r.labelAfter a := by
  rw [labelAfter, flatMap_word_openGlue hβ, List.lookup_append,
    lookup_map_of_beq (f := (2 * · + 1)) (fun x y => by simp) id,
    lookup_map_key_eq_none (f := (2 * ·)) _ (fun b => by omega), Option.or_none, Option.map_id]
  rfl

include hβ in
/-- The brane after a slot of the first cell. -/
theorem labelAfter_openGlue_even (a : ℕ) :
    (openGlue l r).labelAfter (2 * a) = l.labelAfter a := by
  rw [labelAfter, flatMap_word_openGlue hβ, List.lookup_append,
    lookup_map_key_eq_none (f := (2 * · + 1)) _ (fun b => by omega), Option.none_or,
    lookup_map_of_beq (f := (2 * ·)) (fun x y => by simp) id, Option.map_id]
  rfl

include hβ in
/-- The brane before a slot of the second cell. -/
theorem labelBefore_openGlue_odd (a : ℕ) :
    (openGlue l r).labelBefore (2 * a + 1) = r.labelBefore a := by
  have h : (openGlue l r).next.symm (2 * a + 1) = 2 * r.next.symm a + 1 := by
    rw [Equiv.symm_apply_eq, next_openGlue_odd hβ, Equiv.apply_symm_apply]
  rw [labelBefore, h, labelAfter_openGlue_odd hβ]
  rfl

include hβ in
/-- The brane before a slot of the first cell. -/
theorem labelBefore_openGlue_even (a : ℕ) :
    (openGlue l r).labelBefore (2 * a) = l.labelBefore a := by
  have h : (openGlue l r).next.symm (2 * a) = 2 * l.next.symm a := by
    rw [Equiv.symm_apply_eq, next_openGlue_even hβ, Equiv.apply_symm_apply]
  rw [labelBefore, h, labelAfter_openGlue_even hβ]
  rfl

/-- An item of the composite comes from one of the two cells. -/
theorem mem_openGlue
    {y : CellItem L (Fin γ.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin γ.numOpen)} :
    y ∈ openGlue l r ↔
      (∃ x ∈ r, glueRightItem x = some y) ∨ ∃ x ∈ l, glueLeftItem (inSlot r) x = some y := by
  simp [openGlue, List.mem_filterMap]

/-- The slot of an incoming open boundary of a surface. -/
theorem IsNodal.inSlot_eq (hr : r.IsNodal) {o : Fin β.numOpen} {a : ℕ}
    (h : CellItem.openIn o a ∈ r) : inSlot r o = some a :=
  lookup_eq_some_of_mem (p := (o, a))
    (hr.openIn_perm.nodup_iff.2 (List.nodup_finRange _)) (List.mem_filterMap.2 ⟨_, h, rfl⟩)

/-- Every incoming open boundary of a surface has a slot. -/
theorem IsNodal.exists_inSlot (hr : r.IsNodal) (o : Fin β.numOpen) :
    ∃ a, inSlot r o = some a ∧ CellItem.openIn o a ∈ r := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (hr.openIn_perm.mem_iff.2 (List.mem_finRange o))
  obtain ⟨x, hx, hxp⟩ := List.mem_filterMap.1 hp
  cases x <;> simp [CellItem.openInIndex] at hxp
  subst hxp
  exact ⟨_, hr.inSlot_eq hx, hx⟩

include hβ in
/-- The ends of the second cell, completed by the glued slots. -/
theorem flatMap_ends_glueRight (r : CellList β γ) :
    ((r.filterMap (glueRightItem (α := α))).flatMap CellItem.ends ++
        (r.filterMap CellItem.openInIndex).map fun p : Fin β.numOpen × ℕ => 2 * p.2 + 1).Perm
      ((r.flatMap CellItem.ends).map (2 * · + 1)) := by
  induction r with
  | nil => rfl
  | cons x r ih =>
    cases x with
    | closedIn c a => exact (Fin.cast hβ c).elim0
    | openIn o a =>
      simp only [List.filterMap_cons, glueRightItem, CellItem.openInIndex, List.map_cons,
        List.flatMap_cons, CellItem.ends, List.singleton_append]
      exact List.perm_middle.trans (ih.cons _)
    | freeDisc c => simpa [List.filterMap_cons, glueRightItem, CellItem.openInIndex,
        CellItem.ends] using ih
    | disc w => simpa [List.filterMap_cons, glueRightItem, CellItem.openInIndex,
        CellItem.ends] using ih
    | annulus c w => simpa [List.filterMap_cons, glueRightItem, CellItem.openInIndex,
        CellItem.ends] using ih
    | edge a b => simpa [List.filterMap_cons, glueRightItem, CellItem.openInIndex,
        CellItem.ends] using ih
    | openOut o a => simpa [List.filterMap_cons, glueRightItem, CellItem.openInIndex,
        CellItem.ends] using ih

include hβ in
/-- The ends of the first cell in the composite, the glued slots of the second apart. -/
theorem flatMap_ends_glueLeft (s : Fin β.numOpen → Option ℕ) (hs : ∀ o, (s o).isSome)
    (l : CellList α β) :
    ((l.filterMap (glueLeftItem (γ := γ) s)).flatMap CellItem.ends).Perm
      (((l.filterMap CellItem.openOutIndex).map fun p => 2 * (s p.1).getD 0 + 1) ++
        (l.flatMap CellItem.ends).map (2 * ·)) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases x with
    | annulus c w => exact (Fin.cast hβ c).elim0
    | openOut o b =>
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (hs o)
      simp only [List.filterMap_cons, glueLeftItem, ha, Option.map_some, CellItem.openOutIndex,
        List.map_cons, List.flatMap_cons, CellItem.ends, Option.getD_some,
        List.cons_append, List.nil_append]
      exact ((ih.cons _).trans List.perm_middle.symm).cons _
    | freeDisc c => simpa [List.filterMap_cons, glueLeftItem, CellItem.openOutIndex,
        CellItem.ends] using ih
    | disc w => simpa [List.filterMap_cons, glueLeftItem, CellItem.openOutIndex,
        CellItem.ends] using ih
    | edge a b =>
      simp only [List.filterMap_cons, glueLeftItem, CellItem.openOutIndex, List.flatMap_cons,
        CellItem.ends, List.map_append]
      exact (ih.append_left _).trans (List.perm_append_comm_assoc _ _ _)
    | closedIn c a =>
      simp only [List.filterMap_cons, glueLeftItem, CellItem.openOutIndex, List.flatMap_cons,
        CellItem.ends, List.map_append]
      exact (ih.append_left _).trans (List.perm_append_comm_assoc _ _ _)
    | openIn o a =>
      simp only [List.filterMap_cons, glueLeftItem, CellItem.openOutIndex, List.flatMap_cons,
        CellItem.ends, List.map_append]
      exact (ih.append_left _).trans (List.perm_append_comm_assoc _ _ _)

namespace IsNodal

variable (hl : l.IsNodal) (hr : r.IsNodal)

include hβ hl hr in
/-- The ends of the composite are its slots. -/
theorem ends_perm_openGlue :
    ((CellList.openGlue l r).flatMap CellItem.ends).Perm (CellList.openGlue l r).slots := by
  have hs : ∀ o, (inSlot r o).isSome := fun o => by
    obtain ⟨a, ha, -⟩ := hr.exists_inSlot o
    simp [ha]
  have hA : ((l.filterMap CellItem.openOutIndex).map fun p =>
        2 * (inSlot r p.1).getD 0 + 1).Perm
      ((r.filterMap CellItem.openInIndex).map fun p => 2 * p.2 + 1) := by
    have h := ((hl.openOut_perm.trans hr.openIn_perm.symm).map fun o =>
      2 * (inSlot r o).getD 0 + 1)
    rw [List.map_map, List.map_map] at h
    refine h.trans (List.Perm.of_eq (List.map_congr_left fun p hp => ?_))
    have hk : inSlot r p.1 = some p.2 :=
      lookup_eq_some_of_mem (hr.openIn_perm.nodup_iff.2 (List.nodup_finRange _)) hp
    simp [hk]
  rw [CellList.openGlue, List.flatMap_append, ← CellList.openGlue, slots_openGlue hβ]
  refine (((flatMap_ends_glueLeft hβ _ hs l).trans (hA.append_right _)).append_left _).trans ?_
  rw [← List.append_assoc]
  exact ((flatMap_ends_glueRight hβ r).trans (hr.ends_perm.map _)).append (hl.ends_perm.map _)

include hβ hl hr in
/-- Gluing two surfaces along open boundaries gives a surface. -/
theorem openGlue : (CellList.openGlue l r).IsNodal := by
  have hnd : (CellList.openGlue l r).slots.Nodup := by
    rw [slots_openGlue hβ]
    refine List.nodup_append.2 ⟨hr.nodup_slots.map fun x y (h : 2 * x + 1 = 2 * y + 1) => by omega,
      hl.nodup_slots.map fun x y (h : 2 * x = 2 * y) => by omega, ?_⟩
    simp only [List.mem_map]
    rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩
    omega
  have hends : ((CellList.openGlue l r).map CellItem.ends).flatten.Nodup := by
    rw [← List.flatMap_def]
    exact (hl.ends_perm_openGlue hβ hr).nodup_iff.2 hnd
  -- a corner without brane is a corner of the first cell
  have hnone : ∀ a ∈ (CellList.openGlue l r).slots, (CellList.openGlue l r).labelAfter a = none →
      ∃ x, a = 2 * x ∧ x ∈ l.slots ∧ l.labelAfter x = none := by
    intro a ha hn
    rw [slots_openGlue hβ, List.mem_append, List.mem_map, List.mem_map] at ha
    rcases ha with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · rw [labelAfter_openGlue_odd hβ] at hn
      exact absurd hn (hr.labelAfter_ne_none hβ hx)
    · rw [labelAfter_openGlue_even hβ] at hn
      exact ⟨x, rfl, hx, hn⟩
  -- on corners without brane the boundary steps are those of the first cell
  have hstep : ∀ x ∈ {a | a ∈ l.slots ∧ l.labelAfter a = none},
      (CellList.openGlue l r).faceStep (2 * x) = 2 * l.faceStep x := by
    rintro x ⟨hx, hn⟩
    obtain ⟨-, hout⟩ := hl.faceStep_mem_of_labelAfter_eq_none hx hn
    obtain ⟨y, hy, hay⟩ := hl.exists_end (hl.next_mem_slots hx)
    rw [faceStep, Equiv.Perm.mul_apply, next_openGlue_even hβ, faceStep, Equiv.Perm.mul_apply]
    have hout' : ∀ z, glueLeftItem (γ := γ) (inSlot r) y = some z →
        z ∈ CellList.openGlue l r := fun z hz => mem_openGlue.2 (Or.inr ⟨y, hy, hz⟩)
    have hw : ∀ z, z ∈ CellList.openGlue l r → ∀ b ∈ z.ends,
        (CellList.openGlue l r).opposite b = z.ends.formPerm b := fun z hz b hb => by
      rw [opposite_eq]
      exact prod_formPerm_apply_of_mem hends (List.mem_map.2 ⟨z, hz, rfl⟩) hb
    cases y with
    | edge p q =>
      obtain ⟨hpq, hqp⟩ := hl.opposite_edge hy
      have hm := hw (.edge (2 * p) (2 * q)) (hout' _ rfl)
      rcases List.mem_pair.1 hay with h | h <;> rw [h]
      · rw [hpq, hm _ List.mem_cons_self]
        simp [CellItem.ends]
      · rw [hqp, hm _ (List.mem_cons_of_mem _ List.mem_cons_self)]
        simp [CellItem.ends]
    | closedIn c p =>
      obtain rfl := List.mem_singleton.1 hay
      rw [hl.opposite_eq_self hy rfl,
        hw (.closedIn c (2 * l.next x)) (hout' _ rfl) _ List.mem_cons_self]
      rfl
    | openIn o p =>
      obtain rfl := List.mem_singleton.1 hay
      rw [hl.opposite_eq_self hy rfl,
        hw (.openIn o (2 * l.next x)) (hout' _ rfl) _ List.mem_cons_self]
      rfl
    | openOut o p =>
      obtain rfl := List.mem_singleton.1 hay
      exact absurd hy (hout o)
    | freeDisc c => simp [CellItem.ends] at hay
    | disc w => simp [CellItem.ends] at hay
    | annulus c w => simp [CellItem.ends] at hay
  have hmaps : Set.MapsTo l.faceStep {a | a ∈ l.slots ∧ l.labelAfter a = none}
      {a | a ∈ l.slots ∧ l.labelAfter a = none} :=
    fun x hx => (hl.faceStep_mem_of_labelAfter_eq_none hx.1 hx.2).1
  have hfin : {a | a ∈ l.slots ∧ l.labelAfter a = none}.Finite :=
    l.slots.finite_toSet.subset fun _ h => h.1
  have hcycle : ∀ x y, x ∈ l.slots → l.labelAfter x = none →
      ((CellList.openGlue l r).faceStep.SameCycle (2 * x) (2 * y) ↔ l.faceStep.SameCycle x y) :=
    fun x y hx hn => sameCycle_map_iff hfin (f := (2 * ·))
      (fun a b h => Nat.eq_of_mul_eq_mul_left two_pos h) hmaps hstep ⟨hx, hn⟩
  have hcin' : ∀ a, a ∈ (CellList.openGlue l r).closedInSlots ↔
      ∃ x ∈ l.closedInSlots, 2 * x = a := by
    intro a
    rw [mem_closedInSlots]
    constructor
    · rintro ⟨c, hc⟩
      rcases mem_openGlue.1 hc with ⟨x, -, hxy⟩ | ⟨x, hx, hxy⟩
      · cases x <;> simp [glueRightItem] at hxy
      · cases x with
        | closedIn c' b =>
          simp only [glueLeftItem, Option.some.injEq, CellItem.closedIn.injEq] at hxy
          exact ⟨b, mem_closedInSlots.2 ⟨c', hx⟩, hxy.2⟩
        | openOut o b => cases h : inSlot r o <;> simp [glueLeftItem, h] at hxy
        | _ => simp [glueLeftItem] at hxy
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨c, hc⟩ := mem_closedInSlots.1 hx
      exact ⟨c, mem_openGlue.2 (Or.inr ⟨_, hc, rfl⟩)⟩
  refine ⟨hnd, hl.ends_perm_openGlue hβ hr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine List.Perm.trans (List.Perm.of_eq ?_) hr.annulus_perm
    have h0 : (l.filterMap fun x => (glueLeftItem (γ := γ) (inSlot r) x).bind
        CellItem.annulusIndex) = [] := List.filterMap_eq_nil_iff.2 fun x _ => by
      cases x with
      | openOut o b => cases h : inSlot r o <;> simp [glueLeftItem, h, CellItem.annulusIndex]
      | _ => rfl
    rw [CellList.openGlue, List.filterMap_append, List.filterMap_filterMap,
      List.filterMap_filterMap, h0, List.append_nil]
    exact List.filterMap_congr fun x _ => by cases x <;> rfl
  · refine List.Perm.trans (List.Perm.of_eq ?_) hl.closedIn_perm
    have h0 : (r.filterMap fun x => (glueRightItem (α := α) x).bind
        CellItem.closedInIndex) = [] :=
      List.filterMap_eq_nil_iff.2 fun x _ => by cases x <;> rfl
    rw [CellList.openGlue, List.filterMap_append, List.filterMap_filterMap,
      List.filterMap_filterMap, h0, List.nil_append, List.map_filterMap, List.map_filterMap]
    refine List.filterMap_congr fun x _ => ?_
    cases x with
    | annulus c w => exact (Fin.cast hβ c).elim0
    | openOut o b => cases h : inSlot r o <;> simp [glueLeftItem, h, CellItem.closedInIndex]
    | _ => rfl
  · refine List.Perm.trans (List.Perm.of_eq ?_) hl.openIn_perm
    have h0 : (r.filterMap fun x => (glueRightItem (α := α) x).bind
        CellItem.openInIndex) = [] :=
      List.filterMap_eq_nil_iff.2 fun x _ => by cases x <;> rfl
    rw [CellList.openGlue, List.filterMap_append, List.filterMap_filterMap,
      List.filterMap_filterMap, h0, List.nil_append, List.map_filterMap, List.map_filterMap]
    refine List.filterMap_congr fun x _ => ?_
    cases x with
    | annulus c w => exact (Fin.cast hβ c).elim0
    | openOut o b => cases h : inSlot r o <;> simp [glueLeftItem, h, CellItem.openInIndex]
    | _ => rfl
  · refine List.Perm.trans (List.Perm.of_eq ?_) hr.openOut_perm
    have h0 : (l.filterMap fun x => (glueLeftItem (γ := γ) (inSlot r) x).bind
        CellItem.openOutIndex) = [] := List.filterMap_eq_nil_iff.2 fun x _ => by
      cases x with
      | openOut o b => cases h : inSlot r o <;> simp [glueLeftItem, h, CellItem.openOutIndex]
      | _ => rfl
    rw [CellList.openGlue, List.filterMap_append, List.filterMap_filterMap,
      List.filterMap_filterMap, h0, List.append_nil, List.map_filterMap, List.map_filterMap]
    exact List.filterMap_congr fun x _ => by cases x <;> rfl
  · intro w hw
    rcases mem_openGlue.1 hw with ⟨x, hx, hxy⟩ | ⟨x, hx, hxy⟩
    · cases x <;> simp [glueRightItem] at hxy
      subst hxy
      simpa using hr.disc_ne_nil _ hx
    · cases x with
      | disc v =>
        simp only [glueLeftItem, Option.some.injEq, CellItem.disc.injEq] at hxy
        subst hxy
        simpa using hl.disc_ne_nil _ hx
      | openOut o b => cases h : inSlot r o <;> simp [glueLeftItem, h] at hxy
      | _ => simp [glueLeftItem] at hxy
  · intro c w hw
    rcases mem_openGlue.1 hw with ⟨x, hx, hxy⟩ | ⟨x, hx, hxy⟩
    · cases x <;> simp [glueRightItem] at hxy
      obtain ⟨rfl, rfl⟩ := hxy
      simpa using hr.annulus_ne_nil _ _ hx
    · cases x with
      | openOut o b => cases h : inSlot r o <;> simp [glueLeftItem, h] at hxy
      | _ => simp [glueLeftItem] at hxy
  · intro a b hab
    rcases mem_openGlue.1 hab with ⟨x, hx, hxy⟩ | ⟨x, hx, hxy⟩
    · cases x <;> simp [glueRightItem] at hxy
      obtain ⟨rfl, rfl⟩ := hxy
      simpa [labelAfter_openGlue_odd hβ, labelBefore_openGlue_odd hβ] using hr.edge_labels _ _ hx
    · cases x with
      | edge p q =>
        simp only [glueLeftItem, Option.some.injEq, CellItem.edge.injEq] at hxy
        obtain ⟨rfl, rfl⟩ := hxy
        simpa [labelAfter_openGlue_even hβ, labelBefore_openGlue_even hβ] using
          hl.edge_labels _ _ hx
      | openOut o q =>
        obtain ⟨p, hp, hpr⟩ := hr.exists_inSlot o
        simp only [glueLeftItem, hp, Option.map_some, Option.some.injEq,
          CellItem.edge.injEq] at hxy
        obtain ⟨rfl, rfl⟩ := hxy
        rw [labelAfter_openGlue_odd hβ, labelBefore_openGlue_even hβ, labelAfter_openGlue_even hβ,
          labelBefore_openGlue_odd hβ, (hr.openIn_labels o p hpr).1, (hr.openIn_labels o p hpr).2,
          (hl.openOut_labels o q hx).1, (hl.openOut_labels o q hx).2]
        exact ⟨rfl, rfl⟩
      | _ => simp [glueLeftItem] at hxy
  · intro o a ha
    rcases mem_openGlue.1 ha with ⟨x, hx, hxy⟩ | ⟨x, hx, hxy⟩
    · cases x <;> simp [glueRightItem] at hxy
    · cases x with
      | openIn o' b =>
        simp only [glueLeftItem, Option.some.injEq, CellItem.openIn.injEq] at hxy
        obtain ⟨rfl, rfl⟩ := hxy
        simpa [labelAfter_openGlue_even hβ, labelBefore_openGlue_even hβ] using
          hl.openIn_labels _ _ hx
      | openOut o' b => cases h : inSlot r o' <;> simp [glueLeftItem, h] at hxy
      | _ => simp [glueLeftItem] at hxy
  · intro o a ha
    rcases mem_openGlue.1 ha with ⟨x, hx, hxy⟩ | ⟨x, hx, hxy⟩
    · cases x <;> simp [glueRightItem] at hxy
      obtain ⟨rfl, rfl⟩ := hxy
      simpa [labelAfter_openGlue_odd hβ, labelBefore_openGlue_odd hβ] using
        hr.openOut_labels _ _ hx
    · cases x with
      | openOut o' b => cases h : inSlot r o' <;> simp [glueLeftItem, h] at hxy
      | _ => simp [glueLeftItem] at hxy
  · intro c a ha
    rcases mem_openGlue.1 ha with ⟨x, hx, hxy⟩ | ⟨x, hx, hxy⟩
    · cases x <;> simp [glueRightItem] at hxy
    · cases x with
      | closedIn c' b =>
        simp only [glueLeftItem, Option.some.injEq, CellItem.closedIn.injEq] at hxy
        obtain ⟨rfl, rfl⟩ := hxy
        simpa [labelAfter_openGlue_even hβ, labelBefore_openGlue_even hβ] using
          hl.closedIn_labels _ _ hx
      | openOut o b => cases h : inSlot r o <;> simp [glueLeftItem, h] at hxy
      | _ => simp [glueLeftItem] at hxy
  · intro a ha hn
    obtain ⟨x, rfl, hx, hn'⟩ := hnone a ha hn
    obtain ⟨y, hy, hxy⟩ := hl.closed_face x hx hn'
    exact ⟨2 * y, (hcin' _).2 ⟨y, hy, rfl⟩, (hcycle x y hx hn').2 hxy⟩
  · intro a ha b hb hab
    obtain ⟨x, hx, rfl⟩ := (hcin' a).1 ha
    obtain ⟨y, hy, rfl⟩ := (hcin' b).1 hb
    obtain ⟨c, hc⟩ := mem_closedInSlots.1 hx
    have hxs : x ∈ l.slots := hl.end_mem_slots hc (by simp [CellItem.ends])
    rw [hl.closed_face_unique x hx y hy
      ((hcycle x y hxs (hl.closedIn_labels c x hc).2).1 hab)]

end IsNodal

end CellList

end ChainFactorization
