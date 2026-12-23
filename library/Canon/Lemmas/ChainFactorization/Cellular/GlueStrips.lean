/-
Gluing thin strips along open boundaries only.
-/
import Canon.Lemmas.ChainFactorization.Cellular.AbsorbStrip
import Canon.Lemmas.ChainFactorization.Cellular.GlueSurface

/-!
# Thin strips are units for gluing along open boundaries

Strips in the first or second cell of a composite along open boundaries, with any other items
beside them, are absorbed: the glued boundary takes the index of the other end of its strip.

* `ChainFactorization.CellList.thinStrip`: the three items of a strip.
* `ChainFactorization.CellList.cellClass_openGlue_strips_left`: strips in the first cell.
* `ChainFactorization.CellList.cellClass_openGlue_strips_right`: strips in the second cell.
-/

universe w u

namespace ChainFactorization.CellList

open CellItem

variable {K : Type w} [CommRing K] {L : Type u} {d : ℤ} {α β γ : OpenClosedBoundary L} {m : ℤ}

/-- The strip from the incoming boundary `i` at the slot `a` to the outgoing boundary `o` at the
slot `b`, the data being `(i, o, (a, la), (b, lb))`. -/
def thinStrip (s : Fin α.numOpen × Fin β.numOpen × (ℕ × Option L) × (ℕ × Option L)) :
    CellList α β :=
  [disc [s.2.2.1, s.2.2.2], openOut s.2.1 s.2.2.2.1, openIn s.1 s.2.2.1.1]

/-- Strips in the first cell are absorbed: each incoming boundary of a strip moves to the slot of
the second cell to which its strip was glued. -/
theorem cellClass_openGlue_strips_left (hβ : β.numClosed = 0)
    (S : List (Fin α.numOpen × Fin β.numOpen × (ℕ × Option L) × (ℕ × Option L)))
    (X : CellList α β) {r : CellList β γ} (hl : CellList.IsNodal (S.flatMap thinStrip ++ X))
    (hr : r.IsNodal) (hm : (openGlue (S.flatMap thinStrip ++ X) r).degree d = m) :
    let res : CellList α γ := r.filterMap glueRightItem ++
      (S.map fun s => openIn s.1 (2 * (inSlot r s.2.1).getD 0 + 1)) ++
        X.filterMap (glueLeftItem (inSlot r))
    (res.IsNodal ∧ res.degree d = m) ∧
      cellClass K d m (openGlue (S.flatMap thinStrip ++ X) r) = cellClass K d m res := by
  set T : List ((ℕ × Option L) × (ℕ × Option L) × Fin α.numOpen × ℕ) := S.map fun s =>
    (Prod.map (2 * ·) id s.2.2.1, Prod.map (2 * ·) id s.2.2.2, s.1,
      2 * (inSlot r s.2.1).getD 0 + 1)
  have key : openGlue (S.flatMap thinStrip ++ X) r =
      r.filterMap glueRightItem ++
        (T.flatMap fun t => [disc [t.1, t.2.1], edge t.2.2.2 t.2.1.1, openIn t.2.2.1 t.1.1]) ++
          X.filterMap (glueLeftItem (inSlot r)) := by
    rw [openGlue, List.filterMap_append, List.append_assoc]
    congr 2
    simp only [T, List.flatMap_map]
    clear hl hm T
    induction S with
    | nil => rfl
    | cons s S ih =>
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (hr.isSome_inSlot s.2.1)
      simp only [List.flatMap_cons, List.filterMap_append, ih]
      simp [thinStrip, glueLeftItem, ha]
  rw [key]
  have h := hl.openGlue hβ hr
  rw [key] at h hm
  intro res
  have hres := cellClass_absorb_incomings (K := K) T _ _ ⟨h, hm⟩
  simp only [T, List.map_map] at hres
  exact hres

/-- The item left in the place of an item of the first cell after the strips of the second have
been absorbed, `φ` sending the incoming end of a strip to its outgoing end. -/
def passStripItem (r : CellList β γ) (φ : Fin β.numOpen → Option (Fin γ.numOpen))
    (x : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen)) :
    Option (CellItem L (Fin γ.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin γ.numOpen)) :=
  match x with
  | .openOut o c =>
    match φ o with
    | some o' => some (.openOut o' (2 * c))
    | none => glueLeftItem (inSlot r) x
  | _ => glueLeftItem (inSlot r) x

/-- Strips in the second cell are absorbed: each outgoing boundary of a strip moves to the slot
of the first cell to which its strip was glued. -/
theorem cellClass_openGlue_strips_right (hβ : β.numClosed = 0)
    (S : List (Fin β.numOpen × Fin γ.numOpen × (ℕ × Option L) × (ℕ × Option L)))
    (X : CellList β γ) (φ : Fin β.numOpen → Option (Fin γ.numOpen))
    (hφ : ∀ o o', φ o = some o' ↔ ∃ s ∈ S, s.1 = o ∧ s.2.1 = o')
    {l : CellList α β} (hl : l.IsNodal) (hr : CellList.IsNodal (S.flatMap thinStrip ++ X))
    (hm : (openGlue l (S.flatMap thinStrip ++ X)).degree d = m) :
    let res : CellList α γ := X.filterMap glueRightItem ++
      l.filterMap (passStripItem (S.flatMap thinStrip ++ X) φ)
    (res.IsNodal ∧ res.degree d = m) ∧
      cellClass K d m (openGlue l (S.flatMap thinStrip ++ X)) = cellClass K d m res := by
  classical
  set r : CellList β γ := S.flatMap thinStrip ++ X with hrdef
  set T : List ((ℕ × Option L) × (ℕ × Option L) × Fin γ.numOpen) := S.map fun s =>
    (Prod.map (2 * · + 1) id s.2.2.1, Prod.map (2 * · + 1) id s.2.2.2, s.2.1)
  set strips : CellList α γ := T.flatMap fun t => [disc [t.1, t.2.1], openOut t.2.2 t.2.1.1]
  set XR : CellList α γ := X.filterMap glueRightItem
  have key : openGlue l r = [] ++ strips ++ (XR ++ l.filterMap (glueLeftItem (inSlot r))) := by
    have hS : (S.flatMap thinStrip).filterMap (glueRightItem (α := α) (β := β) (γ := γ)) =
        strips := by
      simp only [strips, T, List.flatMap_map]
      clear hφ hr hm hrdef
      induction S with
      | nil => rfl
      | cons s S ih =>
        simp only [List.flatMap_cons, List.filterMap_append, ih]
        rfl
    rw [openGlue, List.nil_append]
    nth_rewrite 1 [hrdef]
    rw [List.filterMap_append, hS, List.append_assoc]
  have hin : ∀ s ∈ S, inSlot r s.1 = some s.2.2.1.1 := fun s hs => hr.inSlot_eq
    (List.mem_append_left _ (List.mem_flatMap.2 ⟨s, hs, by simp [thinStrip]⟩))
  let f : CellItem L (Fin γ.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin γ.numOpen) →
      CellItem L (Fin γ.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin γ.numOpen) := fun x =>
    match x with
    | .edge y c =>
      match S.find? fun s => decide (y = 2 * s.2.2.1.1 + 1) with
      | some s => .openOut s.2.1 c
      | none => x
    | _ => x
  have hout : ∀ o, ∃ c, openOut o c ∈ l := fun o => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (hl.openOut_perm.mem_iff.2 (List.mem_finRange o))
    obtain ⟨x, hx, hxp⟩ := List.mem_filterMap.1 hp
    cases x <;> simp [openOutIndex] at hxp
    subst hxp
    exact ⟨_, hx⟩
  have hmem : ∀ s ∈ S, openIn s.1 s.2.2.1.1 ∈ r := fun s hs =>
    List.mem_append_left _ (List.mem_flatMap.2 ⟨s, hs, by simp [thinStrip]⟩)
  have huniq : ∀ s ∈ S, ∀ s' ∈ S, s.2.2.1.1 = s'.2.2.1.1 → s.1 = s'.1 ∧ s.2.1 = s'.2.1 := by
    intro s hs s' hs' e
    have ho : s.1 = s'.1 := (CellItem.openIn.inj (hr.eq_of_mem_ends (hmem s hs) (hmem s' hs')
      (a := s.2.2.1.1) (by simp [ends]) (by simp [ends, e]))).1
    refine ⟨ho, Option.some.inj ?_⟩
    rw [← (hφ s.1 s.2.1).2 ⟨s, hs, rfl, rfl⟩, (hφ s.1 s'.2.1).2 ⟨s', hs', ho.symm, rfl⟩]
  have hf : ∀ s ∈ S, ∀ c, f (edge (2 * s.2.2.1.1 + 1) c) = openOut s.2.1 c := by
    intro s hs c
    simp only [f]
    cases hfd : S.find? fun s' => decide (2 * s.2.2.1.1 + 1 = 2 * s'.2.2.1.1 + 1) with
    | none => simpa using List.find?_eq_none.1 hfd s hs
    | some s' =>
      have hs' := List.mem_of_find?_eq_some hfd
      have he := List.find?_some hfd
      simp only [decide_eq_true_eq] at he
      simp [(huniq s hs s' hs' (by omega)).2]
  obtain ⟨h₁, e₁⟩ := cellClass_absorb_outgoings (K := K) T [] (XR ++ l.filterMap
      (glueLeftItem (inSlot r))) f
    (fun t ht => by
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
      obtain ⟨c, hc⟩ := hout s.1
      refine ⟨2 * c, List.mem_append_right _ (List.mem_filterMap.2 ⟨_, hc, ?_⟩), hf s hs _⟩
      simp [glueLeftItem, hin s hs])
    (fun x _ hne => by
      cases x with
      | edge y c =>
        simp only [f]
        cases hfd : S.find? fun s => decide (y = 2 * s.2.2.1.1 + 1) with
        | none => rfl
        | some s =>
          have he := List.find?_some hfd
          simp only [decide_eq_true_eq] at he
          exact absurd (by rw [he]; rfl)
            (hne _ (List.mem_map_of_mem (List.mem_of_find?_eq_some hfd)) c)
      | _ => rfl)
    ⟨key ▸ hl.openGlue hβ hr, key ▸ hm⟩
  have hXR : XR.map f = XR := by
    refine (List.map_congr_left fun x hx => ?_).trans (List.map_id XR)
    obtain ⟨x, hxX, hx'⟩ := List.mem_filterMap.1 hx
    cases x <;> simp [glueRightItem] at hx' <;> subst hx' <;> try rfl
    next p q =>
      simp only [f]
      cases hfd : S.find? fun s => decide (2 * p + 1 = 2 * s.2.2.1.1 + 1) with
      | none => rfl
      | some s =>
        have he := List.find?_some hfd
        simp only [decide_eq_true_eq] at he
        have hs := List.mem_of_find?_eq_some hfd
        refine absurd (hr.eq_of_mem_ends (hmem s hs) (List.mem_append_right _ hxX) (a := p)
          (by simp [ends]; omega) (by simp [ends])) ?_
        simp
  have hL : (l.filterMap (glueLeftItem (inSlot r))).map f = l.filterMap (passStripItem r φ) := by
    rw [List.map_filterMap]
    refine List.filterMap_congr fun x hx => ?_
    cases x with
    | edge p q =>
      simp only [passStripItem, glueLeftItem, Option.map_some, f]
      cases hfd : S.find? fun s => decide (2 * p = 2 * s.2.2.1.1 + 1) with
      | none => rfl
      | some s =>
        have he := List.find?_some hfd
        simp only [decide_eq_true_eq] at he
        omega
    | openOut o c =>
      obtain ⟨a, ha, ha'⟩ := hr.exists_inSlot o
      simp only [passStripItem]
      cases hp : φ o with
      | some o' =>
        obtain ⟨s, hs, rfl, rfl⟩ := (hφ o o').1 hp
        obtain rfl : a = s.2.2.1.1 := Option.some.inj (ha.symm.trans (hin s hs))
        simp [glueLeftItem, ha, hf s hs]
      | none =>
        simp only [glueLeftItem, ha, Option.map_some, f]
        cases hfd : S.find? fun s => decide (2 * a + 1 = 2 * s.2.2.1.1 + 1) with
        | none => rfl
        | some s =>
          have he := List.find?_some hfd
          simp only [decide_eq_true_eq] at he
          obtain rfl : a = s.2.2.1.1 := by omega
          have hs := List.mem_of_find?_eq_some hfd
          have ho : o = s.1 := (CellItem.openIn.inj (hr.eq_of_mem_ends ha' (hmem s hs)
            (List.mem_cons_self) (List.mem_cons_self))).1
          subst ho
          rw [(hφ s.1 s.2.1).2 ⟨s, hs, rfl, rfl⟩] at hp
          exact absurd hp (by simp)
    | annulus c w => exact (Fin.cast hβ c).elim0
    | _ => rfl
  rw [key]
  simp only [List.map_append, hXR, hL, List.nil_append] at h₁ e₁
  exact ⟨h₁, e₁⟩

end ChainFactorization.CellList
