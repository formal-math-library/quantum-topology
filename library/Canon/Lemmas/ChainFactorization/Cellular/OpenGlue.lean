/-
Gluing two cells along open boundaries.
-/
import Canon.ChainFactorization.CellularGluing.Order
import Mathlib.Logic.Equiv.Nat

/-!
# Open gluing of cells

When the middle object has no closed boundaries the composite of two cells has one term and no
sign.  Its items are those of the second cell without its incoming boundaries, then those of the
first with every outgoing boundary turned into an edge.

## Main results

* `ChainFactorization.CellList.glueTerms_of_numClosed`: gluing is the one term `openGlue`.
* `ChainFactorization.CellList.openGlue_relation_left`, `openGlue_relation_right`: it respects
  the relations between cells in both arguments.
* `ChainFactorization.CellList.openGlue_assoc`: associativity up to renaming of slots.
-/

universe u

namespace ChainFactorization.CellList

open CellItem

/-- Lookup commutes with a change of keys that keeps their comparison and any change of values. -/
theorem lookup_map_of_beq {A A' B B' : Type*} [BEq A] [BEq A']
    {f : A → A'} (hf : ∀ a b, (f a == f b) = (a == b)) (g : B → B') (l : List (A × B)) (a : A) :
    (l.map (Prod.map f g)).lookup (f a) = (l.lookup a).map g := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨k, v⟩ := x
    simp only [List.map_cons, Prod.map_apply, List.lookup_cons, hf]
    cases a == k <;> simp [ih]

variable {L : Type u} {α β γ δ : OpenClosedBoundary L}

/-- The slot of the incoming open boundary `o`, if there is one. -/
def inSlot (r : CellList α β) (o : Fin α.numOpen) : Option ℕ :=
  (r.filterMap CellItem.openInIndex).lookup o

/-- An item of the second cell in the composite; the glued boundaries are left out. -/
def glueRightItem :
    CellItem L (Fin γ.numClosed) (Fin β.numClosed) (Fin β.numOpen) (Fin γ.numOpen) →
      Option (CellItem L (Fin γ.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin γ.numOpen))
  | .freeDisc l => some (.freeDisc l)
  | .disc w => some (.disc (w.map (Prod.map (2 * · + 1) id)))
  | .annulus c w => some (.annulus c (w.map (Prod.map (2 * · + 1) id)))
  | .edge a b => some (.edge (2 * a + 1) (2 * b + 1))
  | .closedIn _ _ => none
  | .openIn _ _ => none
  | .openOut o a => some (.openOut o (2 * a + 1))

/-- An item of the first cell in the composite, `s` giving the slots of the glued boundaries in
the second cell. -/
def glueLeftItem (s : Fin β.numOpen → Option ℕ) :
    CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen) →
      Option (CellItem L (Fin γ.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin γ.numOpen))
  | .freeDisc l => some (.freeDisc l)
  | .disc w => some (.disc (w.map (Prod.map (2 * ·) id)))
  | .annulus _ _ => none
  | .edge a b => some (.edge (2 * a) (2 * b))
  | .closedIn c a => some (.closedIn c (2 * a))
  | .openIn o a => some (.openIn o (2 * a))
  | .openOut o b => (s o).map fun a => .edge (2 * a + 1) (2 * b)

/-- The composite of `l` followed by `r` along open boundaries. -/
def openGlue (l : CellList α β) (r : CellList β γ) : CellList α γ :=
  r.filterMap glueRightItem ++ l.filterMap (glueLeftItem (inSlot r))

/-- The glued incoming boundaries of the pair are those of the second cell. -/
theorem lookup_openInIndex_pairList (l : CellList α β) (r : CellList β γ) (o : Fin β.numOpen) :
    ((pairList l r).filterMap CellItem.openInIndex).lookup (Sum.inr o) =
      (inSlot r o).map (2 * · + 1) := by
  simp only [pairList, List.filterMap_append, inSlot]
  have hl : ((l.map fun x => ((x.mapSlots (2 * ·)).mapIndex Sum.inr Sum.inl Sum.inl Sum.inr :
      PairItem α β γ)).filterMap CellItem.openInIndex).lookup (Sum.inr o) = none := by
    rw [List.lookup_eq_none_iff]
    intro q hq
    obtain ⟨y, hy, hyq⟩ := List.mem_filterMap.1 hq
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy
    cases x <;> simp [CellItem.mapSlots, CellItem.mapIndex, CellItem.openInIndex] at hyq
    subst hyq; rfl
  rw [List.lookup_append, hl, Option.or_none]
  have hr : (r.map fun x => ((x.mapSlots (2 * · + 1)).mapIndex Sum.inl Sum.inr Sum.inr Sum.inl :
      PairItem α β γ)).filterMap CellItem.openInIndex =
      (r.filterMap CellItem.openInIndex).map (Prod.map Sum.inr (2 * · + 1)) := by
    rw [List.filterMap_map, List.map_filterMap]
    refine List.filterMap_congr fun x _ => ?_
    cases x <;> rfl
  rw [hr]
  generalize r.filterMap CellItem.openInIndex = t
  induction t with
  | nil => rfl
  | cons q t ih =>
    obtain ⟨o', a⟩ := q
    simp only [List.map_cons, Prod.map_apply, List.lookup_cons]
    rw [show ((Sum.inr o : Fin α.numOpen ⊕ Fin β.numOpen) == Sum.inr o') = (o == o') from rfl]
    cases o == o'
    · exact ih
    · rfl

/-- Gluing along a boundary without closed circles gives the single term `openGlue l r`. -/
theorem glueTerms_of_numClosed (hβ : β.numClosed = 0) (d : ℤ) (l : CellList α β)
    (r : CellList β γ) : glueTerms d l r = [(0, openGlue l r)] := by
  have he : IsEmpty (Fin β.numClosed) := by rw [hβ]; infer_instance
  have hnil : List.finRange β.numClosed = [] := by
    rw [List.finRange_eq_nil_iff]; exact hβ
  rw [glueTerms, hnil, List.foldl_nil, List.map_singleton, openGlue]
  refine congrArg (fun t => [((0 : ℤ), t)]) ?_
  rw [joinOpen, List.filterMap_filterMap]
  set g := (pairList l r).filterMap CellItem.openInIndex with hg
  have key := lookup_openInIndex_pairList l r
  rw [← hg] at key
  clear_value g
  clear hg
  simp only [pairList, List.filterMap_append, List.filterMap_map]
  refine congrArg₂ (· ++ ·) (List.filterMap_congr fun x _ => ?_)
    (List.filterMap_congr fun x _ => ?_)
  · cases x with
    | closedIn c a => exact he.elim c
    | _ => rfl
  · cases x with
    | annulus c w => exact he.elim c
    | openOut o b =>
      simp only [Function.comp_apply, CellItem.mapSlots, CellItem.mapIndex, glueLeftItem, key]
      cases inSlot r o <;> rfl
    | _ => rfl

/-- In a surface every incoming open boundary has a slot. -/
theorem IsNodal.isSome_inSlot {r : CellList β γ} (hr : r.IsNodal) (o : Fin β.numOpen) :
    (inSlot r o).isSome := by
  rw [inSlot, List.lookup_isSome_iff]
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (hr.openIn_perm.mem_iff.2 (List.mem_finRange o))
  exact ⟨p, hp, by simp⟩

/-- Without closed boundaries in the middle every item of the first cell stays, in its degree. -/
theorem exists_glueLeftItem {s : Fin β.numOpen → Option ℕ} (hs : ∀ o, (s o).isSome)
    (hβ : β.numClosed = 0) (d : ℤ)
    (x : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen)) :
    ∃ y, glueLeftItem (γ := γ) s x = some y ∧ y.degree d = x.degree d := by
  cases x with
  | annulus c w => exact absurd c.isLt (by omega)
  | openOut o b =>
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (hs o)
    exact ⟨_, by rw [glueLeftItem, ha]; rfl, rfl⟩
  | disc w => exact ⟨_, rfl, by simp [CellItem.degree, CellItem.cellDim, CellItem.detCount]⟩
  | _ => exact ⟨_, rfl, rfl⟩

/-- Moving the slots of an item of the first cell, the second one staying. -/
theorem glueLeftItem_mapSlots (s : Fin β.numOpen → Option ℕ) {f g : ℕ → ℕ}
    (hg : ∀ a, g (2 * a) = 2 * f a) (hs : ∀ a, g (2 * a + 1) = 2 * a + 1)
    (x : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen)) :
    glueLeftItem (γ := γ) s (x.mapSlots f) = (glueLeftItem s x).map (mapSlots g) := by
  cases x <;> simp [glueLeftItem, mapSlots, Function.comp_def, hg, hs]

/-- Moving the ends of an item of the first cell, the second one staying. -/
theorem glueLeftItem_mapEnds (s : Fin β.numOpen → Option ℕ) {f g : ℕ → ℕ}
    (hg : ∀ a, g (2 * a) = 2 * f a) (hs : ∀ a, g (2 * a + 1) = 2 * a + 1)
    (x : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen)) :
    glueLeftItem (γ := γ) s (x.mapEnds f) = (glueLeftItem s x).map (mapEnds g) := by
  cases x <;> simp [glueLeftItem, mapEnds, Function.comp_def, hg, hs]

/-- Moving the slots of an item of the second cell. -/
theorem glueRightItem_mapSlots {f g : ℕ → ℕ} (hg : ∀ a, g (2 * a + 1) = 2 * f a + 1)
    (x : CellItem L (Fin γ.numClosed) (Fin β.numClosed) (Fin β.numOpen) (Fin γ.numOpen)) :
    glueRightItem (α := α) (x.mapSlots f) = (glueRightItem x).map (mapSlots g) := by
  cases x <;> simp [glueRightItem, mapSlots, Function.comp_def, hg]

/-- Moving the ends of an item of the second cell. -/
theorem glueRightItem_mapEnds {f g : ℕ → ℕ} (hg : ∀ a, g (2 * a + 1) = 2 * f a + 1)
    (x : CellItem L (Fin γ.numClosed) (Fin β.numClosed) (Fin β.numOpen) (Fin γ.numOpen)) :
    glueRightItem (α := α) (x.mapEnds f) = (glueRightItem x).map (mapEnds g) := by
  cases x <;> simp [glueRightItem, mapEnds, hg]

/-- Moving the ends of an item of the first cell when the slots in the second move by `f`. -/
theorem glueLeftItem_map {s : Fin β.numOpen → Option ℕ} {f g : ℕ → ℕ}
    (hg : ∀ a, g (2 * a + 1) = 2 * f a + 1) (hs : ∀ a, g (2 * a) = 2 * a)
    (x : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen)) :
    glueLeftItem (γ := γ) (fun o => (s o).map f) x = (glueLeftItem s x).map (mapEnds g) ∧
      glueLeftItem (γ := γ) (fun o => (s o).map f) x = (glueLeftItem s x).map (mapSlots g) := by
  cases x <;> simp [glueLeftItem, mapEnds, mapSlots, Function.comp_def, hg, hs]

private theorem natSum_permCongr (e : Equiv.Perm (ℕ ⊕ ℕ)) (z : ℕ ⊕ ℕ) :
    Equiv.natSumNatEquivNat.permCongr e (Equiv.natSumNatEquivNat z) =
      Equiv.natSumNatEquivNat (e z) := by
  simp [Equiv.permCongr_apply, -Equiv.natSumNatEquivNat_apply]

/-- Gluing to a fixed second cell respects the relations between first cells. -/
theorem openGlue_relation_left {d : ℤ} (hβ : β.numClosed = 0) {l l' : CellList α β} {c : ℤ}
    {r : CellList β γ} (hr : r.IsNodal) (h : CellRelation d l c l') :
    CellRelation d (openGlue l r) c (openGlue l' r) := by
  cases h with
  | rename l f =>
    have hg := fun z => natSum_permCongr (Equiv.Perm.sumCongr f 1) z
    convert CellRelation.rename (openGlue l r)
      (Equiv.natSumNatEquivNat.permCongr (Equiv.Perm.sumCongr f 1)) using 1
    have h0 : ∀ a, Equiv.natSumNatEquivNat.permCongr (Equiv.Perm.sumCongr f 1) (2 * a) = 2 * f a :=
      fun a => by simpa only [Equiv.natSumNatEquivNat_apply, Sum.elim_inl,
        Equiv.Perm.sumCongr_apply, Sum.map_inl] using hg (.inl a)
    have h1 : ∀ a, Equiv.natSumNatEquivNat.permCongr (Equiv.Perm.sumCongr f 1) (2 * a + 1) =
        2 * a + 1 := fun a => by simpa only [Equiv.natSumNatEquivNat_apply, Sum.elim_inr,
        Equiv.Perm.sumCongr_apply, Sum.map_inr, Equiv.Perm.one_apply] using hg (.inr a)
    rw [openGlue, openGlue, List.map_append, List.filterMap_map, List.map_filterMap,
      List.map_filterMap]
    congr 1
    · refine List.filterMap_congr fun x _ => ?_
      cases x <;> simp [glueRightItem, mapSlots, Function.comp_def, h1]
    · refine List.filterMap_congr fun x _ => ?_
      exact glueLeftItem_mapSlots _ h0 (h1) x
  | exchange pre post x y =>
    obtain ⟨x', hx, hxd⟩ := exists_glueLeftItem (γ := γ) hr.isSome_inSlot hβ d x
    obtain ⟨y', hy, hyd⟩ := exists_glueLeftItem (γ := γ) hr.isSome_inSlot hβ d y
    simp only [openGlue, List.filterMap_append, List.filterMap_cons, hx, hy, ← List.append_assoc,
      ← hxd, ← hyd]
    exact .exchange _ _ _ _
  | rotate pre post a t =>
    simp only [openGlue, List.filterMap_append, List.filterMap_cons, glueLeftItem,
      ← List.append_assoc, List.map_append, List.map_cons, List.map_nil]
    have := CellRelation.rotate (d := d)
      (r.filterMap glueRightItem ++ pre.filterMap (glueLeftItem (inSlot r)))
      (post.filterMap (glueLeftItem (inSlot r))) (Prod.map (2 * ·) id a)
      (t.map (Prod.map (2 * ·) id))
    simpa [rotationSign] using this
  | reverse pre post a b =>
    simp only [openGlue, List.filterMap_append, List.filterMap_cons, glueLeftItem,
      ← List.append_assoc]
    exact .reverse _ _ _ _
  | absorbBivalent pre post a b y la lb h =>
    simp only [openGlue, List.filterMap_append, List.filterMap_cons, glueLeftItem,
      ← List.append_assoc, List.map_cons, List.map_nil, Prod.map_apply, id_eq, List.filterMap_map]
    convert CellRelation.absorbBivalent (d := d) _ _ (2 * a) (2 * b) (2 * y) la lb (by omega)
      using 1
    rw [List.map_append, List.map_append, List.map_filterMap, List.map_filterMap,
      List.map_filterMap, List.append_assoc, List.append_assoc]
    congr 1
    · refine List.filterMap_congr fun x _ => ?_
      cases x <;> simp [glueRightItem, mapEnds] <;> omega
    · congr 1 <;>
      · refine List.filterMap_congr fun x _ => ?_
        exact glueLeftItem_mapEnds _ (f := fun x => if x = b then y else x)
          (g := fun x => if x = 2 * b then 2 * y else x)
          (fun a => by split <;> split <;> omega) (fun a => if_neg (by omega)) x
  | absorbUnit pre post a b la lb q r hla hlast =>
    simp only [openGlue, List.filterMap_append, List.filterMap_cons, glueLeftItem,
      ← List.append_assoc, List.map_cons, List.map_nil]
    exact .absorbUnit _ _ _ _ _ _ _ _ hla (by simpa using hlast)
  | absorbUnitPair pre post a b m lb hlb =>
    simp only [openGlue, List.filterMap_append, List.filterMap_cons, glueLeftItem,
      ← List.append_assoc, List.map_cons, List.map_nil]
    exact .absorbUnitPair _ _ _ _ _ _ hlb
  | unitAtDisc pre post a b la lb w hw hla hlast =>
    simp only [openGlue, List.filterMap_append, List.filterMap_cons, glueLeftItem,
      ← List.append_assoc, List.map_cons, List.map_nil]
    exact .unitAtDisc _ _ _ _ _ _ _ (by simpa using hw) hla
      (by simpa using hlast)
  | unitAtAnnulus pre post a b la lb c v w hv hla hlast => exact absurd c.isLt (by omega)

/-- The degree of a composite is the sum of the degrees. -/
theorem degree_openGlue (d : ℤ) (hβ : β.numClosed = 0) (l : CellList α β) {r : CellList β γ}
    (hr : r.IsNodal) : (openGlue l r).degree d = l.degree d + r.degree d := by
  rw [openGlue, degree, List.map_append, List.sum_append, degree, degree,
    add_comm (l.map _).sum]
  congr 1
  · clear hr
    induction r with
    | nil => rfl
    | cons x r ih =>
      cases x <;> simp [List.filterMap_cons, glueRightItem, CellItem.degree, CellItem.cellDim,
        CellItem.detCount, ih]
  · generalize hs : inSlot r = s
    have hs' : ∀ o, (s o).isSome := hs ▸ hr.isSome_inSlot
    clear hs hr
    induction l with
    | nil => rfl
    | cons x l ih =>
      obtain ⟨y, hy, hd⟩ := exists_glueLeftItem (γ := γ) hs' hβ d x
      simp [hy, hd, ih]

/-- Every list is related to itself with coefficient `1`. -/
theorem cellRelation_refl (d : ℤ) (l : CellList α β) : CellRelation d l 1 l := by
  convert CellRelation.rename (d := d) l 1 using 1
  refine (List.map_id l).symm.trans (List.map_congr_left fun x _ => ?_)
  cases x <;> simp [mapSlots, Equiv.Perm.coe_one]

/-- The incoming boundaries of a surface are listed once. -/
theorem IsNodal.nodup_openInIndex {r : CellList β γ} (hr : r.IsNodal) :
    ((r.filterMap openInIndex).map Prod.fst).Nodup :=
  hr.openIn_perm.nodup_iff.2 (List.nodup_finRange _)

/-- The slots of the incoming boundaries do not depend on the order of the items. -/
theorem inSlot_perm {r r' : CellList β γ} (h : r.Perm r')
    (hn : ((r.filterMap openInIndex).map Prod.fst).Nodup) : inSlot r = inSlot r' := by
  funext o
  exact lookup_eq_of_perm (h.filterMap _) hn o

/-- The slots of the incoming boundaries under a map of items moving them by `f`. -/
theorem inSlot_map (r : CellList β γ)
    (F : CellItem L (Fin γ.numClosed) (Fin β.numClosed) (Fin β.numOpen) (Fin γ.numOpen) →
      CellItem L (Fin γ.numClosed) (Fin β.numClosed) (Fin β.numOpen) (Fin γ.numOpen))
    (f : ℕ → ℕ) (hF : ∀ x, openInIndex (F x) = (openInIndex x).map (Prod.map id f))
    (o : Fin β.numOpen) : inSlot (r.map F) o = (inSlot r o).map f := by
  rw [inSlot, inSlot, List.filterMap_map, ← lookup_map_of_beq (f := id) (fun _ _ => rfl) f,
    List.map_filterMap]
  exact congrArg (List.lookup o) (List.filterMap_congr fun x _ => hF x)

/-- Gluing a fixed first cell respects the relations between second cells. -/
theorem openGlue_relation_right {d : ℤ} (l : CellList α β) {r r' : CellList β γ} {c : ℤ}
    (hr : r.IsNodal) (h : CellRelation d r c r') :
    CellRelation d (openGlue l r) c (openGlue l r') := by
  cases h with
  | rename r f =>
    have hg := fun z => natSum_permCongr (Equiv.Perm.sumCongr 1 f) z
    convert CellRelation.rename (openGlue l r)
      (Equiv.natSumNatEquivNat.permCongr (Equiv.Perm.sumCongr 1 f)) using 1
    have h0 : ∀ a, Equiv.natSumNatEquivNat.permCongr (Equiv.Perm.sumCongr 1 f) (2 * a) = 2 * a :=
      fun a => by simpa only [Equiv.natSumNatEquivNat_apply, Sum.elim_inl,
        Equiv.Perm.sumCongr_apply, Sum.map_inl, Equiv.Perm.one_apply] using hg (.inl a)
    have h1 : ∀ a, Equiv.natSumNatEquivNat.permCongr (Equiv.Perm.sumCongr 1 f) (2 * a + 1) =
        2 * f a + 1 := fun a => by simpa only [Equiv.natSumNatEquivNat_apply, Sum.elim_inr,
          Equiv.Perm.sumCongr_apply, Sum.map_inr] using hg (.inr a)
    have hs : inSlot (r.map (mapSlots f)) = fun o => (inSlot r o).map f :=
      funext (inSlot_map r _ f fun x => by cases x <;> rfl)
    rw [openGlue, openGlue, List.map_append, List.filterMap_map, List.map_filterMap,
      List.map_filterMap, hs]
    congr 1
    · exact List.filterMap_congr fun x _ => glueRightItem_mapSlots h1 x
    · exact List.filterMap_congr fun x _ => (glueLeftItem_map h1 h0 x).2
  | exchange pre post x y =>
    have hs : inSlot (pre ++ x :: y :: post) = inSlot (pre ++ y :: x :: post) :=
      inSlot_perm ((List.Perm.swap y x post).append_left pre) hr.nodup_openInIndex
    have hd : ∀ (z : CellItem L (Fin γ.numClosed) (Fin β.numClosed) (Fin β.numOpen)
        (Fin γ.numOpen)), match glueRightItem (α := α) z with
        | none => z.degree d = 0
        | some z' => z'.degree d = z.degree d := by
      intro z; cases z <;> simp [glueRightItem, CellItem.degree, CellItem.cellDim,
        CellItem.detCount]
    have hx := hd x
    have hy := hd y
    simp only [openGlue, hs, List.filterMap_append, List.filterMap_cons]
    cases ex : glueRightItem (α := α) x with
    | none =>
      rw [ex] at hx
      simpa [hx] using cellRelation_refl d _
    | some x' =>
      cases ey : glueRightItem (α := α) y with
      | none =>
        rw [ey] at hy
        simpa [hy] using cellRelation_refl d _
      | some y' =>
        rw [ex] at hx
        rw [ey] at hy
        simp only [List.append_assoc, List.cons_append, ← hx, ← hy]
        exact .exchange _ _ _ _
  | rotate pre post a t =>
    have hs : inSlot (pre ++ .disc (t ++ [a]) :: post) =
        inSlot (pre ++ .disc (a :: t) :: post) := by
      funext o; simp [inSlot, List.filterMap_cons, openInIndex]
    simp only [openGlue, hs, List.filterMap_append, List.filterMap_cons, glueRightItem,
      List.append_assoc, List.cons_append, List.map_append, List.map_cons, List.map_nil]
    simpa [rotationSign] using CellRelation.rotate (d := d) (pre.filterMap (glueRightItem (α := α)))
      (post.filterMap glueRightItem ++
        l.filterMap (glueLeftItem (inSlot (pre ++ .disc (a :: t) :: post))))
      (Prod.map (2 * · + 1) id a) (t.map (Prod.map (2 * · + 1) id))
  | reverse pre post a b =>
    have hs : inSlot (pre ++ .edge b a :: post) = inSlot (pre ++ .edge a b :: post) := by
      funext o; simp [inSlot, List.filterMap_cons, openInIndex]
    simp only [openGlue, hs, List.filterMap_append, List.filterMap_cons, glueRightItem,
      List.append_assoc, List.cons_append]
    exact .reverse _ _ _ _
  | absorbBivalent pre post a b y la lb h =>
    have hs : inSlot ((pre ++ post).map (mapEnds fun x => if x = b then y else x)) =
        fun o => (inSlot (pre ++ .disc [(a, la), (b, lb)] :: .edge y a :: post) o).map
          fun x => if x = b then y else x := by
      funext o
      rw [inSlot_map (pre ++ post) _ (fun x => if x = b then y else x)
        fun x => by cases x <;> rfl]
      simp [inSlot, List.filterMap_cons, openInIndex]
    have h1 : ∀ x, (if 2 * x + 1 = 2 * b + 1 then 2 * y + 1 else 2 * x + 1) =
        2 * (if x = b then y else x) + 1 := fun x => by split <;> split <;> omega
    simp only [openGlue, hs, List.filterMap_append, List.filterMap_cons, glueRightItem,
      List.append_assoc, List.cons_append, List.map_cons, List.map_nil, Prod.map_apply, id_eq]
    convert CellRelation.absorbBivalent (d := d) _ _ (2 * a + 1) (2 * b + 1) (2 * y + 1) la lb
      (by omega) using 1
    simp only [List.map_append, List.map_filterMap, List.filterMap_append, List.filterMap_map,
      List.append_assoc]
    refine congrArg₂ (· ++ ·) ?_ (congrArg₂ (· ++ ·) ?_ ?_)
    · exact List.filterMap_congr fun x _ => glueRightItem_mapEnds h1 x
    · exact List.filterMap_congr fun x _ => glueRightItem_mapEnds h1 x
    · exact List.filterMap_congr fun x _ =>
        (glueLeftItem_map (f := fun x => if x = b then y else x)
          (g := fun x => if x = 2 * b + 1 then 2 * y + 1 else x) h1
          (fun a => if_neg (by omega)) x).1
  | absorbUnit pre post a b la lb q r hla hlast =>
    have hs : inSlot (pre ++ .disc [q, r] :: post) =
        inSlot (pre ++ .disc [(b, lb)] :: .edge a b :: .disc [(a, la), q, r] :: post) := by
      funext o; simp [inSlot, List.filterMap_cons, openInIndex]
    simp only [openGlue, hs, List.filterMap_append, List.filterMap_cons, glueRightItem,
      List.append_assoc, List.cons_append, List.map_cons, List.map_nil]
    exact .absorbUnit _ _ _ _ _ _ _ _ hla (by simpa using hlast)
  | absorbUnitPair pre post a b m lb hlb =>
    have hs : inSlot (pre ++ .freeDisc m :: post) =
        inSlot (pre ++ .disc [(b, lb)] :: .edge a b :: .disc [(a, some m)] :: post) := by
      funext o; simp [inSlot, List.filterMap_cons, openInIndex]
    simp only [openGlue, hs, List.filterMap_append, List.filterMap_cons, glueRightItem,
      List.append_assoc, List.cons_append, List.map_cons, List.map_nil]
    exact .absorbUnitPair _ _ _ _ _ _ hlb
  | unitAtDisc pre post a b la lb w hw hla hlast =>
    have hs : inSlot (pre ++ post) =
        inSlot (pre ++ .disc [(b, lb)] :: .edge a b :: .disc ((a, la) :: w) :: post) := by
      funext o; simp [inSlot, List.filterMap_cons, openInIndex]
    simp only [openGlue, hs, List.filterMap_append, List.filterMap_cons, glueRightItem,
      List.append_assoc, List.cons_append, List.map_cons, List.map_nil]
    exact .unitAtDisc _ _ _ _ _ _ _ (by simpa using hw) hla
      (by simpa using hlast)
  | unitAtAnnulus pre post a b la lb c v w hv hla hlast =>
    have hs : inSlot (pre ++ post) =
        inSlot (pre ++ .disc [(b, lb)] :: .edge a b :: .annulus c (v ++ (a, la) :: w) :: post) := by
      funext o; simp [inSlot, List.filterMap_cons, openInIndex]
    simp only [openGlue, hs, List.filterMap_append, List.filterMap_cons, glueRightItem,
      List.append_assoc, List.cons_append, List.map_cons, List.map_nil, List.map_append]
    exact .unitAtAnnulus _ _ _ _ _ _ _ _ _ (by simpa using hv) hla
      (by simpa using hlast)

private theorem glueRightItem_openIn (x : CellItem L (Fin γ.numClosed) (Fin β.numClosed)
    (Fin β.numOpen) (Fin γ.numOpen)) :
    (glueRightItem (α := α) x).bind openInIndex = none := by
  cases x <;> rfl

/-- The incoming slots of a composite are those of the first cell, doubled. -/
theorem inSlot_openGlue (l : CellList α β) (r : CellList β γ) (o : Fin α.numOpen) :
    inSlot (openGlue l r) o = (inSlot l o).map (2 * ·) := by
  rw [inSlot, inSlot, openGlue, List.filterMap_append, List.filterMap_filterMap,
    List.filterMap_filterMap, List.filterMap_eq_nil_iff.2 fun x _ => glueRightItem_openIn x,
    List.nil_append, ← lookup_map_of_beq (f := id) (fun _ _ => rfl) (2 * ·), List.map_filterMap]
  refine congrArg (List.lookup o) (List.filterMap_congr fun x _ => ?_)
  cases x <;> simp only [glueLeftItem, Option.bind_some, Option.bind_none, openInIndex,
    Option.map_some, Option.map_none, Prod.map_apply, id_eq]
  cases inSlot r _ <;> rfl

private def regroup : Equiv.Perm ℕ :=
  ((Equiv.sumCongr Equiv.natSumNatEquivNat (Equiv.refl ℕ)).trans
    Equiv.natSumNatEquivNat).symm.trans <| (Equiv.sumAssoc ℕ ℕ ℕ).trans <|
      (Equiv.sumCongr (Equiv.refl ℕ) Equiv.natSumNatEquivNat).trans Equiv.natSumNatEquivNat

private theorem regroup_apply (a : ℕ) :
    regroup (2 * (2 * a)) = 2 * a ∧ regroup (2 * (2 * a + 1)) = 2 * (2 * a) + 1 ∧
      regroup (2 * a + 1) = 2 * (2 * a + 1) + 1 := by
  refine ⟨?_, ?_, ?_⟩
  · have h : ((Equiv.sumCongr Equiv.natSumNatEquivNat (Equiv.refl ℕ)).trans
        Equiv.natSumNatEquivNat) (.inl (.inl a)) = 2 * (2 * a) := by simp
    rw [regroup, ← h, Equiv.trans_apply, Equiv.symm_apply_apply]; simp
  · have h : ((Equiv.sumCongr Equiv.natSumNatEquivNat (Equiv.refl ℕ)).trans
        Equiv.natSumNatEquivNat) (.inl (.inr a)) = 2 * (2 * a + 1) := by simp
    rw [regroup, ← h, Equiv.trans_apply, Equiv.symm_apply_apply]; simp
  · have h : ((Equiv.sumCongr Equiv.natSumNatEquivNat (Equiv.refl ℕ)).trans
        Equiv.natSumNatEquivNat) (.inr a) = 2 * a + 1 := by simp
    rw [regroup, ← h, Equiv.trans_apply, Equiv.symm_apply_apply]; simp

/-- Open gluing is associative up to the renaming of slots. -/
theorem openGlue_assoc (d : ℤ) (l : CellList α β) (r : CellList β γ) (t : CellList γ δ) :
    CellRelation d (openGlue (openGlue l r) t) 1 (openGlue l (openGlue r t)) := by
  convert CellRelation.rename (d := d) (openGlue (openGlue l r) t) regroup using 1
  conv_lhs => rw [openGlue]
  conv_rhs => rw [openGlue, List.map_append, List.map_filterMap, List.map_filterMap]
  simp only [openGlue, List.filterMap_append, List.filterMap_filterMap, List.append_assoc]
  have hs : inSlot (t.filterMap (glueRightItem (α := β)) ++
      r.filterMap (glueLeftItem (inSlot t))) = fun o => (inSlot r o).map (2 * ·) :=
    funext fun o => inSlot_openGlue r t o
  rw [hs]
  refine congrArg₂ (· ++ ·) ?_ (congrArg₂ (· ++ ·) ?_ ?_)
  · refine List.filterMap_congr fun x _ => ?_
    cases x <;>
      simp [glueRightItem, mapSlots, Function.comp_def, (regroup_apply _).2.2]
  · refine List.filterMap_congr fun x _ => ?_
    cases x <;>
      simp [glueRightItem, glueLeftItem, mapSlots, Function.comp_def,
        Option.map_eq_bind, Option.bind_assoc, (regroup_apply _).2.1, (regroup_apply _).2.2]
  · refine List.filterMap_congr fun x _ => ?_
    cases x <;>
      simp [glueLeftItem, mapSlots, Function.comp_def,
        Option.map_eq_bind, Option.bind_assoc, (regroup_apply _).1, (regroup_apply _).2.1]

end ChainFactorization.CellList
