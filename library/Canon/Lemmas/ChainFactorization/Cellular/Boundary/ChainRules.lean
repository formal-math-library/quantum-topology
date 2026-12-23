/-
Relations of cells as equations between the chains of arbitrary lists.
-/
import Canon.Lemmas.ChainFactorization.Cellular.OpenChains
import Canon.Lemmas.ChainFactorization.Cellular.ItemSurface
import Canon.Lemmas.ChainFactorization.Cellular.PermSurface

/-!
# Computing with chains of cells

A disc may be turned and an edge reversed in the chain of any list, with the signs of the
relations.  A unit at a disc with three slots that meets a node disappears together with that disc
and the node: the other component at the node gets the remaining slot.

## Main results

* `ChainFactorization.chainClass_rotate`, `ChainFactorization.chainClass_reverse`.
* `ChainFactorization.chainClass_absorb_unit`: a unit, a disc with three slots and a node.
* `ChainFactorization.chainClass_unit_disc_of_mem`, `ChainFactorization.chainClass_unit_annulus`:
  units that kill the chain.
-/

universe w u

namespace ChainFactorization

open List

namespace CellList

variable {L : Type u} {α β : OpenClosedBoundary L} {pre post : CellList α β}

/-- A disc may be turned by any number of slots. -/
theorem IsNodal.rotate_append : ∀ {u v : List (ℕ × Option L)},
    CellList.IsNodal (pre ++ .disc (u ++ v) :: post) →
      CellList.IsNodal (pre ++ .disc (v ++ u) :: post)
  | [], v, h => by simpa using h
  | q :: u, v, h => by
    have h' : CellList.IsNodal (pre ++ .disc (u ++ (v ++ [q])) :: post) := by
      simpa using h.rotate
    simpa using h'.rotate_append

/-- A slot that meets a unit has the brane of the slot before it. -/
theorem IsNodal.label_eq_of_unit {l : CellList α β} (h : l.IsNodal) {a b p : ℕ}
    {la lb lp : Option L} (hb : CellItem.disc [(b, lb)] ∈ l) (he : CellItem.edge a b ∈ l)
    {x : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen)}
    (hx : x ∈ l) (ha : (a, la) ∈ x.word) (hp : (p, lp) ∈ x.word)
    (hn : [p, a] <:+: x.word.map Prod.fst ++ x.word.map Prod.fst) : la = lp := by
  obtain ⟨e₁, e₂⟩ := h.edge_labels a b he
  have hnb : l.next b = b := by
    rw [next_apply_of_mem_word h.nodup_slots hb (by simp [CellItem.word])]
    simp [CellItem.word]
  have hna : l.next p = a := by
    rw [next_apply_of_mem_word h.nodup_slots hx (mem_map_of_mem hp)]
    refine formPerm_eq_of_infix ?_ hn
    have := h.nodup_slots
    rw [slots_eq_flatten] at this
    exact (nodup_flatten.1 this).1 _ (mem_map_of_mem hx)
  rw [← hnb, labelBefore_next] at e₁
  rw [← hna, labelBefore_next] at e₂
  rw [← labelAfter_eq h.nodup_slots hx ha, e₁, e₂, labelAfter_eq h.nodup_slots hx hp]

end CellList

variable {K : Type w} [CommRing K] {L : Type u} {d : ℤ} {α β : OpenClosedBoundary L}

/-- Turning a disc by one slot, in the chain of any list. -/
theorem chainClass_rotate (pre post : CellList α β) (q : ℕ × Option L) (t : List (ℕ × Option L)) :
    chainClass K d (pre ++ .disc (q :: t) :: post) =
      (CellItem.rotationSign (q :: t) : K) • chainClass K d (pre ++ .disc (t ++ [q]) :: post) := by
  by_cases h : CellList.IsNodal (pre ++ .disc (q :: t) :: post)
  · exact chainClass_eq_of_relation K d h (.rotate pre post q t)
  · rw [chainClass_eq_zero h,
      chainClass_eq_zero fun h' => h (by simpa using h'.rotate_append), chains_smul_zero]

/-- A disc with at most three slots turns without a sign. -/
theorem chainClass_rotate_small (pre post : CellList α β) : ∀ {u v : List (ℕ × Option L)},
    (u ++ v).length ≤ 3 →
      chainClass K d (pre ++ .disc (u ++ v) :: post) =
        chainClass K d (pre ++ .disc (v ++ u) :: post)
  | [], v, _ => by simp
  | q :: u, v, h => by
    have ih := chainClass_rotate_small pre post (u := u) (v := v ++ [q]) (by simp at h ⊢; omega)
    have hs : CellItem.rotationSign (q :: (u ++ v)) = 1 := by
      rw [CellItem.rotationSign, Nat.sub_eq_zero_of_le (by simpa using h)]
      simp
    rw [cons_append, chainClass_rotate, hs, Int.cast_one, chains_one_smul, append_assoc, ih,
      append_assoc]
    simp

/-- Reversing an edge, in the chain of any list. -/
theorem chainClass_reverse (pre post : CellList α β) (a b : ℕ) :
    chainClass K d (pre ++ .edge a b :: post) =
      ((d.negOnePow : ℤ) : K) • chainClass K d (pre ++ .edge b a :: post) := by
  by_cases h : CellList.IsNodal (pre ++ .edge a b :: post)
  · exact chainClass_eq_of_relation K d h (.reverse pre post a b)
  · rw [chainClass_eq_zero h, chainClass_eq_zero fun h' => h h'.reverse, chains_smul_zero]

/-- A disc with two slots and an edge at it are absorbed: the component at the far end of the
edge gets the other slot of the disc. -/
theorem chainClass_absorb_edge {pre post : CellList α β}
    {x : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen)}
    {y z q : ℕ} {lz lq : Option L} (hy : y ∈ x.word.map Prod.fst) (hx : x.ends = [])
    (h : CellList.IsNodal (pre ++ x :: .disc [(z, lz), (q, lq)] :: .edge y z :: post)) :
    chainClass K d (pre ++ x :: .disc [(z, lz), (q, lq)] :: .edge y z :: post) =
      chainClass K d (pre ++ x.modifyWord (map (Prod.map (Equiv.swap y q) id)) :: post) := by
  have hs := h.nodup_slots
  have he := h.nodup_ends
  simp only [CellList.slots, flatMap_append, flatMap_cons, CellItem.word, map_append, map_cons,
    map_nil, nodup_append, mem_append, mem_cons, not_mem_nil, nodup_cons] at hs
  rw [map_append, map_cons, hx] at he
  simp only [map_cons, flatten_append, flatten_cons, CellItem.ends, nodup_append,
    nil_append, mem_cons, cons_append, nodup_cons] at he
  have hyq : y ≠ q := fun e => hs.2.1.2.2 y hy q (by simp) e
  have hpre : ∀ v ∈ pre.flatMap CellItem.word, v.1 ≠ y ∧ v.1 ≠ q := fun v hv =>
    ⟨hs.2.2 v.1 (mem_map_of_mem hv) y (.inl hy),
      hs.2.2 v.1 (mem_map_of_mem hv) q (.inr (.inl (.inr (.inl rfl))))⟩
  have hpost : ∀ v ∈ post.flatMap CellItem.word, v.1 ≠ y ∧ v.1 ≠ q := fun v hv =>
    ⟨fun e => hs.2.1.2.2 y hy v.1 (.inr (.inr (mem_map_of_mem hv))) e.symm,
      fun e => hs.2.1.2.1.2.2 q (.inr (.inl rfl)) v.1 (.inr (mem_map_of_mem hv)) e.symm⟩
  have hepre : y ∉ (pre.map CellItem.ends).flatten := fun hv =>
    he.2.2 y hv y (.inl rfl) rfl
  have hepost : y ∉ (post.map CellItem.ends).flatten := fun hv =>
    he.2.1.1 (.inr hv)
  have hfix : ∀ B : CellList α β, (∀ v ∈ B.flatMap CellItem.word, v.1 ≠ y ∧ v.1 ≠ q) →
      y ∉ (B.map CellItem.ends).flatten →
      (B.map (CellItem.mapEnds fun e => if e = q then y else e)).map
        (CellItem.mapSlots (Equiv.swap y q)) = B := by
    intro B hw hB
    rw [map_map]
    refine (map_congr_left fun i hi => ?_).trans (map_id B)
    have hword : ∀ v ∈ i.word, Prod.map (Equiv.swap y q) id v = v := fun v hv => by
      obtain ⟨h₁, h₂⟩ := hw v (mem_flatMap.2 ⟨i, hi, hv⟩)
      exact Prod.ext (Equiv.swap_apply_of_ne_of_ne h₁ h₂) rfl
    have hend : ∀ e ∈ i.ends, Equiv.swap y q (if e = q then y else e) = e := fun e hv => by
      have hne : e ≠ y := fun e' => hB (e' ▸ mem_flatten.2 ⟨_, mem_map_of_mem hi, hv⟩)
      split_ifs with hq
      · rw [hq, Equiv.swap_apply_left]
      · exact Equiv.swap_apply_of_ne_of_ne hne hq
    have hw' : i.word.map (Prod.map (Equiv.swap y q) id) = i.word :=
      (map_congr_left hword).trans (map_id _)
    cases i with
    | freeDisc => rfl
    | disc w => exact congrArg CellItem.disc hw'
    | annulus c w => exact congrArg (CellItem.annulus c) hw'
    | edge m n =>
      exact congrArg₂ CellItem.edge (hend m (by simp [CellItem.ends]))
        (hend n (by simp [CellItem.ends]))
    | closedIn c m => exact congrArg (CellItem.closedIn c) (hend m (by simp [CellItem.ends]))
    | openIn c m => exact congrArg (CellItem.openIn c) (hend m (by simp [CellItem.ends]))
    | openOut c m => exact congrArg (CellItem.openOut c) (hend m (by simp [CellItem.ends]))
  have e := chainClass_eq_of_relation K d (l := (pre ++ [x]) ++
      .disc [(z, lz), (q, lq)] :: .edge y z :: post) (by simpa using h)
    (CellRelation.absorbBivalent (pre ++ [x]) post z q y lz lq hyq)
  simp only [append_assoc, singleton_append, Int.cast_one] at e
  rw [e, chains_one_smul, ← chainClass_map_mapSlots (Equiv.swap y q)]
  congr 1
  rw [map_append, map_append, map_cons, map_cons, hfix pre hpre hepre, hfix post hpost hepost]
  congr 2
  cases x <;> simp [CellItem.mapEnds, CellItem.mapSlots, CellItem.modifyWord, CellItem.ends] at hx ⊢

/-- **A unit at a disc with three slots that meets an edge**: the three are absorbed and the
component at the far end of the edge gets the remaining slot of the disc. -/
theorem chainClass_absorb_unit {pre post : CellList α β}
    {x : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen)}
    {a b y z q : ℕ} {la lb lz lq : Option L} {w : List (ℕ × Option L)}
    (hy : y ∈ x.word.map Prod.fst) (hx : x.ends = []) (hw : w ~ [(a, la), (z, lz), (q, lq)])
    (h : CellList.IsNodal
      (pre ++ .disc [(b, lb)] :: .edge a b :: x :: .disc w :: .edge y z :: post)) :
    chainClass K d (pre ++ .disc [(b, lb)] :: .edge a b :: x :: .disc w :: .edge y z :: post) =
      chainClass K d (pre ++ x.modifyWord (map (Prod.map (Equiv.swap y q) id)) :: post) := by
  have hX : CellList.degree ([.disc [(b, lb)], .edge a b] : CellList α β) d = 0 := by
    simp [CellList.degree, CellItem.degree, CellItem.cellDim, CellItem.detCount]
  have e₁ := chainClass_block_swap (K := K) (d := d) pre [.disc [(b, lb)], .edge a b] [x]
    (.disc w :: .edge y z :: post)
  rw [hX, zero_mul, Int.negOnePow_zero, Units.val_one, Int.cast_one, chains_one_smul] at e₁
  simp only [cons_append, nil_append] at e₁
  rw [e₁]
  have h₁ : CellList.IsNodal
      ((pre ++ [x]) ++ .disc [(b, lb)] :: .edge a b :: .disc w :: .edge y z :: post) := by
    refine h.of_perm ?_
    simp only [append_assoc, singleton_append]
    exact Perm.append_left _ (((Perm.swap x _ _).cons _).trans (Perm.swap x _ _))
  -- turn the disc so that the slot of the unit is first
  have turn : ∀ u v, w = u ++ v → w.length ≤ 3 →
      chainClass K d (pre ++ x :: .disc [(b, lb)] :: .edge a b :: .disc w :: .edge y z :: post) =
        chainClass K d (pre ++ x :: .disc [(b, lb)] :: .edge a b :: .disc (v ++ u) ::
          .edge y z :: post) ∧
      CellList.IsNodal ((pre ++ [x]) ++ .disc [(b, lb)] :: .edge a b :: .disc (v ++ u) ::
          .edge y z :: post) := by
    intro u v huv hlen
    subst huv
    refine ⟨?_, ?_⟩
    · have := chainClass_rotate_small (K := K) (d := d) (pre ++ [x, .disc [(b, lb)], .edge a b])
        (.edge y z :: post) hlen
      simpa using this
    · have h₂ : CellList.IsNodal ((pre ++ [x, .disc [(b, lb)], .edge a b]) ++
          .disc (u ++ v) :: .edge y z :: post) := by simpa using h₁
      simpa using h₂.rotate_append
  -- then forget it and absorb the disc with two slots
  have main : ∀ s t : ℕ × Option L, s = (z, lz) ∧ t = (q, lq) ∨ s = (q, lq) ∧ t = (z, lz) →
      CellList.IsNodal ((pre ++ [x]) ++ .disc [(b, lb)] :: .edge a b :: .disc [(a, la), s, t] ::
        .edge y z :: post) →
      chainClass K d (pre ++ x :: .disc [(b, lb)] :: .edge a b :: .disc [(a, la), s, t] ::
        .edge y z :: post) =
      chainClass K d (pre ++ x.modifyWord (map (Prod.map (Equiv.swap y q) id)) :: post) := by
    intro s t hst hsur
    obtain ⟨hla, ht⟩ := hsur.unit_labels (v := []) (w := [s, t]) (a := a) (b := b) (la := la)
      (lb := lb) (x := .disc [(a, la), s, t]) (by simp) (by simp) (by simp) rfl (by simp)
    have rel := CellRelation.absorbUnit (d := d) (pre ++ [x]) (.edge y z :: post) a b la lb s t hla
      (by simpa using ht)
    have e₂ := chainClass_eq_of_relation K d hsur rel
    have h₂ : CellList.IsNodal (pre ++ x :: .disc [s, t] :: .edge y z :: post) := by
      simpa using rel.isNodal hsur one_ne_zero
    simp only [append_assoc, singleton_append, Int.cast_one] at e₂
    rw [e₂, chains_one_smul]
    rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact chainClass_absorb_edge hy hx h₂
    · have e₃ := chainClass_rotate_small (K := K) (d := d) (pre ++ [x]) (.edge y z :: post)
        (u := [(q, lq)]) (v := [(z, lz)]) (by simp)
      simp only [append_assoc, cons_append, nil_append] at e₃
      rw [e₃]
      refine chainClass_absorb_edge hy hx ?_
      have h₃ : CellList.IsNodal
          ((pre ++ [x]) ++ .disc ([(q, lq)] ++ [(z, lz)]) :: .edge y z :: post) := by
        simpa using h₂
      simpa using h₃.rotate_append
  obtain ⟨u, v, rfl⟩ := append_of_mem (hw.mem_iff.2 mem_cons_self)
  have hp : (v ++ u) ~ [(z, lz), (q, lq)] := by
    refine (Perm.cons_inv (a := (a, la)) ?_)
    exact ((perm_append_comm (l₁ := (a, la) :: v) (l₂ := u))).trans hw
  obtain ⟨s, t, hst⟩ := length_eq_two.1 hp.length_eq
  obtain ⟨e, hsur⟩ := turn u _ rfl (le_of_eq hw.length_eq)
  rw [cons_append, hst] at e hsur
  rw [e]
  refine main s t ?_ hsur
  rw [hst] at hp
  rcases mem_pair.1 (hp.mem_iff.1 mem_cons_self) with rfl | rfl
  · exact .inl ⟨rfl, by simpa using hp.cons_inv.eq_singleton⟩
  · exact .inr ⟨rfl, by simpa using (hp.trans (Perm.swap _ _ _)).cons_inv.eq_singleton⟩

/-- A unit at a slot of a disc with at least four slots kills the chain, with other items between
them. -/
theorem chainClass_unit_disc_of_mem (pre mid post : CellList α β) {a b : ℕ} {la lb : Option L}
    {w : List (ℕ × Option L)} (ha : (a, la) ∈ w) (hw : 4 ≤ w.length) :
    chainClass K d (pre ++ .disc [(b, lb)] :: .edge a b :: (mid ++ .disc w :: post)) = 0 := by
  have hX : CellList.degree ([.disc [(b, lb)], .edge a b] : CellList α β) d = 0 := by
    simp [CellList.degree, CellItem.degree, CellItem.cellDim, CellItem.detCount]
  have e₁ := chainClass_block_swap (K := K) (d := d) pre [.disc [(b, lb)], .edge a b] mid
    (.disc w :: post)
  rw [hX, zero_mul, Int.negOnePow_zero, Units.val_one, Int.cast_one, chains_one_smul] at e₁
  simp only [cons_append, nil_append] at e₁
  rw [e₁]
  obtain ⟨u, v, rfl⟩ := append_of_mem ha
  clear e₁ ha
  induction u generalizing v with
  | nil =>
    by_cases h : CellList.IsNodal ((pre ++ mid) ++
        .disc [(b, lb)] :: .edge a b :: .disc ((a, la) :: v) :: post)
    · have ht := h.unit_labels (v := []) (a := a) (la := la) (lb := lb) (b := b) (w := v)
        (x := .disc ((a, la) :: v)) (by simp) (by simp) (by simp) rfl
        (by rintro e; simp at e; simp [e] at hw)
      have e := chainClass_eq_of_relation K d h
        (CellRelation.unitAtDisc (d := d) (pre ++ mid) post a b la lb v (by simp at hw; omega) ht.1
          (by simpa using ht.2))
      rw [Int.cast_zero, append_assoc] at e
      exact e.trans (zero_smul K (A := SurfaceChains K d α β) _)
    · rw [append_assoc] at h
      exact chainClass_eq_zero (by simpa using h)
  | cons q u ih =>
    have e := chainClass_rotate (K := K) (d := d) (pre ++ (mid ++ [.disc [(b, lb)], .edge a b]))
      post q (u ++ (a, la) :: v)
    simp only [append_assoc, cons_append, nil_append] at e
    simp only [cons_append]
    rw [e, ih (v ++ [q]) (by simp at hw ⊢; omega), chains_smul_zero]

/-- A unit at a slot of an annulus other than the first kills the chain. -/
theorem chainClass_unit_annulus (pre post : CellList α β) {a b : ℕ} {la lb : Option L}
    {c : Fin β.numClosed} {v u : List (ℕ × Option L)} (hv : v ≠ []) :
    chainClass K d
      (pre ++ .disc [(b, lb)] :: .edge a b :: .annulus c (v ++ (a, la) :: u) :: post) = 0 := by
  by_cases h : CellList.IsNodal
      (pre ++ .disc [(b, lb)] :: .edge a b :: .annulus c (v ++ (a, la) :: u) :: post)
  · have e := chainClass_eq_of_relation K d h
      (have ht := h.unit_labels (a := a) (la := la) (lb := lb) (b := b) (v := v) (w := u)
        (x := .annulus c (v ++ (a, la) :: u)) (by simp) (by simp) (by simp) rfl (by simp [hv])
       CellRelation.unitAtAnnulus (d := d) pre post a b la lb c v u hv ht.1
        (by simpa [List.getLast?_append_of_ne_nil _ hv] using ht.2))
    rw [Int.cast_zero] at e
    exact e.trans (zero_smul K (A := SurfaceChains K d α β) _)
  · exact chainClass_eq_zero h

end ChainFactorization
