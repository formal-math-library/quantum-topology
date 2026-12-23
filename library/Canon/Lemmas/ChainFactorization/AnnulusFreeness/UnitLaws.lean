/-
The laws of units and merges.
-/
import Canon.Lemmas.ChainFactorization.AnnulusFreeness.UnitInsert
import Canon.Lemmas.ChainFactorization.Cellular.RelabellingSurface

/-!
# The laws of units and merges

A unit followed by the merge back is the identity, and a unit followed by the idempotent of a
later unit passes through the same unit again, which is the exchange law of these idempotents.

* `ChainFactorization.chainClass_unitCell_mergeCell`: the unit is split by the merge.
* `ChainFactorization.exists_exchange`: the exchange law.
-/

universe w u

namespace ChainFactorization

open CellList

variable {K : Type w} [CommRing K] {L : Type u} {d : ℤ} {α β γ : OpenClosedBoundary L}

/-- Composites of cells with the same chain have the same chain. -/
theorem chainClass_openGlue_congr_left (hβ : β.numClosed = 0) {l l' : CellList α β}
    (hl : l.IsNodal) (hl' : l'.IsNodal) {r : CellList β γ} (hr : r.IsNodal)
    (h : chainClass K d l = chainClass K d l') :
    chainClass K d (openGlue l r) = chainClass K d (openGlue l' r) := by
  have e := congrArg (liftChains _ (respectsRelations_glueSum_left K d (α := α) hβ hr)) h
  rwa [liftChains_chainClass _ hl, liftChains_chainClass _ hl', glueSum_eq_chainClass K d hβ,
    glueSum_eq_chainClass K d hβ] at e

/-- Composites with cells with the same chain have the same chain. -/
theorem chainClass_openGlue_congr_right (hβ : β.numClosed = 0) {l : CellList α β}
    (hl : l.IsNodal) {r r' : CellList β γ} (hr : r.IsNodal) (hr' : r'.IsNodal)
    (h : chainClass K d r = chainClass K d r') :
    chainClass K d (openGlue l r) = chainClass K d (openGlue l r') := by
  have e := congrArg (liftChains _ (respectsRelations_glueSum_right K d (γ := γ) hβ hl)) h
  rwa [liftChains_chainClass _ hr, liftChains_chainClass _ hr', glueSum_eq_chainClass K d hβ,
    glueSum_eq_chainClass K d hβ] at e

/-- A relation with coefficient one read from a surface. -/
theorem chainClass_step_one {l l' : CellList α β} (hl : l.IsNodal)
    (h : CellRelation d l 1 l') : chainClass K d l = chainClass K d l' ∧ l'.IsNodal := by
  obtain ⟨e, hs⟩ := chainClass_step (K := K) (c := 1) hl (by simpa using h)
  refine ⟨e.trans ?_, hs⟩
  rw [Units.val_one, Int.cast_one]
  exact one_smul K (α := SurfaceChains K d α β) _

/-- A disc with two slots may be turned. -/
theorem chainClass_turn_strip (pre post : CellList α β) (p q : ℕ) (la lb : Option L)
    (hl : CellList.IsNodal (pre ++ .disc [(p, la), (q, lb)] :: post)) :
    chainClass K d (pre ++ .disc [(p, la), (q, lb)] :: post) =
        chainClass K d (pre ++ .disc [(q, lb), (p, la)] :: post) ∧
      CellList.IsNodal (pre ++ .disc [(q, lb), (p, la)] :: post) :=
  chainClass_step_one hl (by
    simpa [CellItem.rotationSign] using CellRelation.rotate (d := d) pre post (p, la) [(q, lb)])

/-- **Absorbing a unit**: a disc with one slot at a node forgets that slot of a disc with three. -/
theorem chainClass_absorb_unit_openOut (pre mid post : CellList α β) {p q r b : ℕ}
    {lp lq lr lb : Option L} {o : Fin β.numOpen}
    (hl : CellList.IsNodal (pre ++ (.disc [(p, lp), (q, lq), (r, lr)] :: .openOut o p ::
      (mid ++ .disc [(b, lb)] :: .edge q b :: post)))) :
    chainClass K d (pre ++ (.disc [(p, lp), (q, lq), (r, lr)] :: .openOut o p ::
        (mid ++ .disc [(b, lb)] :: .edge q b :: post))) =
      chainClass K d (pre ++ (.disc [(p, lp), (r, lr)] :: .openOut o p :: (mid ++ post))) ∧
      CellList.IsNodal (pre ++ (.disc [(p, lp), (r, lr)] :: .openOut o p :: (mid ++ post))) := by
  -- the pair moves in front of the disc and the disc is turned
  have e₁ := chainClass_move_block (K := K) (d := d) pre [.disc [(b, lb)], .edge q b]
    (.disc [(p, lp), (q, lq), (r, lr)] :: .openOut o p :: mid) post
    (by simp [CellList.degree, CellItem.degree, CellItem.cellDim, CellItem.detCount])
  have h₁ : CellList.IsNodal (pre ++ .disc [(b, lb)] :: .edge q b ::
      .disc [(p, lp), (q, lq), (r, lr)] :: .openOut o p :: (mid ++ post)) := by
    refine hl.of_perm (List.Perm.append_left pre ?_)
    have := (List.perm_append_comm_assoc
      (.disc [(p, lp), (q, lq), (r, lr)] :: .openOut o p :: mid)
      ([.disc [(b, lb)], .edge q b] : CellList α β) post)
    simpa using this
  simp only [List.nil_append, List.cons_append] at e₁
  obtain ⟨e₂, h₂⟩ := chainClass_step_one (K := K) (d := d) h₁ (l' := pre ++ .disc [(b, lb)] ::
      .edge q b :: .disc [(q, lq), (r, lr), (p, lp)] :: .openOut o p :: (mid ++ post)) (by
    convert CellRelation.rotate (d := d) (pre ++ [.disc [(b, lb)], .edge q b])
      (.openOut o p :: (mid ++ post)) (p, lp) [(q, lq), (r, lr)] using 1 <;>
      simp [CellItem.rotationSign])
  obtain ⟨e₃, h₃⟩ := chainClass_step_one (K := K) (d := d) h₂
    (have ht := h₂.unit_labels (v := []) (a := q) (la := lq) (lb := lb) (b := b)
      (w := [(r, lr), (p, lp)]) (x := .disc [(q, lq), (r, lr), (p, lp)]) (by simp) (by simp)
      (by simp) rfl (by simp)
     CellRelation.absorbUnit pre (.openOut o p :: (mid ++ post)) q b lq lb (r, lr) (p, lp) ht.1
      (by simpa using ht.2))
  obtain ⟨e₄, h₄⟩ := chainClass_turn_strip (K := K) (d := d) pre _ r p lr lp h₃
  exact ⟨e₁.symm.trans (e₂.trans (e₃.trans e₄)), h₄⟩

namespace CellList

variable {T : OpenClosedBoundary L}

/-- Strips turned so that their incoming slot is first. -/
def turnedStrip {β γ : OpenClosedBoundary L} : Strip β γ → CellList β γ := fun (i, o, p, q) =>
  [.disc [(q, some (γ.tgt o)), (p, some (γ.src o))], .openOut o p, .openIn i q]

end CellList

variable {T : OpenClosedBoundary L}

/-- Turning all strips does not change the chain. -/
theorem chainClass_turn_strips : ∀ (S : List (Strip T T)) (pre : CellList T T),
    CellList.IsNodal (pre ++ S.flatMap stripItems) →
      chainClass K d (pre ++ S.flatMap stripItems) =
          chainClass K d (pre ++ S.flatMap turnedStrip) ∧
        CellList.IsNodal (pre ++ S.flatMap turnedStrip) := by
  intro S
  induction S with
  | nil => exact fun pre h => ⟨rfl, h⟩
  | cons z S ih =>
    obtain ⟨i, o, p, q⟩ := z
    intro pre h
    obtain ⟨e₁, h₁⟩ := chainClass_turn_strip (K := K) (d := d) pre
      ([.openOut o p, .openIn i q] ++ S.flatMap stripItems) p q (some (T.src o)) (some (T.tgt o))
      (by simpa [stripItems] using h)
    obtain ⟨e₂, h₂⟩ := ih (pre ++ turnedStrip (i, o, p, q))
      (by simpa [turnedStrip] using h₁)
    simp only [List.flatMap_cons, List.append_assoc, stripItems, turnedStrip, List.cons_append,
      List.nil_append] at e₁ e₂ h₂ ⊢
    exact ⟨e₁.trans e₂, h₂⟩

/-- **Strips at all intervals are the identity.** -/
theorem chainClass_strips_eq_relabelling (hT : T.numClosed = 0) (p q : Fin T.numOpen → ℕ)
    (hl : CellList.IsNodal (((List.finRange T.numOpen).map fun i =>
      ((i, i, p i, q i) : Strip T T)).flatMap stripItems)) :
    chainClass K d (((List.finRange T.numOpen).map fun i =>
        ((i, i, p i, q i) : Strip T T)).flatMap stripItems) =
      chainClass K d (relabelling T T (Equiv.refl _) (Equiv.refl _)) := by
  obtain ⟨e₁, h₁⟩ := chainClass_turn_strips (K := K) (d := d) _ [] hl
  simp only [List.nil_append] at e₁ h₁
  refine e₁.trans ?_
  set g : Fin T.numOpen → ℕ × ℕ := fun i => (2 * (2 * i.val), 2 * (2 * i.val + 1)) with hg
  set m : CellList T T := ((List.finRange T.numOpen).map fun i =>
    ((i, i, p i, q i) : Strip T T)).flatMap turnedStrip with hm
  have hslots : m.slots = (List.finRange T.numOpen).flatMap fun i => [q i, p i] := by
    simp [hm, slots, turnedStrip, List.flatMap_map, List.flatMap_assoc, List.map_flatMap,
      CellItem.word]
  have hn := h₁.nodup_slots
  rw [hslots] at hn
  -- the renaming
  classical
  set f : ℕ → ℕ := fun a => if h : ∃ i, q i = a then (g h.choose).1
    else if h : ∃ i, p i = a then (g h.choose).2 else 0 with hf
  have hinj : (∀ i i', q i = q i' → i = i') ∧ (∀ i i', p i = p i' → i = i') ∧
      ∀ i i', q i ≠ p i' := by
    rw [List.nodup_flatMap] at hn
    have hne : ∀ i i', i ≠ i' → List.Disjoint [q i, p i] [q i', p i'] := fun i i' h => by
      have hsymm : Std.Symm (Function.onFun List.Disjoint fun i => [q i, p i]) :=
        ⟨fun _ _ hab _ hx hy => hab hy hx⟩
      exact hn.2.forall (List.mem_finRange i) (List.mem_finRange i') h
    refine ⟨fun i i' e => by_contra fun h => hne i i' h (a := q i) (by simp) (by simp [e]),
      fun i i' e => by_contra fun h => hne i i' h (a := p i) (by simp) (by simp [e]),
      fun i i' e => ?_⟩
    rcases eq_or_ne i i' with rfl | h
    · simpa [e] using hn.1 i (List.mem_finRange i)
    · exact hne i i' h (a := q i) (by simp) (by simp [e])
  have hfq : ∀ i, f (q i) = 2 * (2 * i.val) := fun i => by
    have h : ∃ i', q i' = q i := ⟨i, rfl⟩
    simp only [hf, dif_pos h, hinj.1 _ _ h.choose_spec, hg]
  have hfp : ∀ i, f (p i) = 2 * (2 * i.val + 1) := fun i => by
    have h : ∃ i', p i' = p i := ⟨i, rfl⟩
    have h' : ¬∃ i', q i' = p i := fun ⟨i', e⟩ => hinj.2.2 i' i e
    simp only [hf, dif_neg h', dif_pos h, hinj.2.1 _ _ h.choose_spec, hg]
  have hmem : ∀ a ∈ m.slots, (∃ i, q i = a) ∨ ∃ i, p i = a := fun a ha => by
    rw [hslots, List.mem_flatMap] at ha
    obtain ⟨i, -, hi⟩ := ha
    simp at hi
    exact hi.elim (fun e => Or.inl ⟨i, e.symm⟩) fun e => Or.inr ⟨i, e.symm⟩
  obtain ⟨τ, hτ⟩ := exists_perm_of_injOn m.slots (f := f) fun a ha b hb e => by
    rcases hmem a ha with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rcases hmem b hb with ⟨i', rfl⟩ | ⟨i', rfl⟩ <;>
      simp only [hfq, hfp] at e <;>
      first | omega | exact congrArg _ (Fin.ext (by omega))
  refine (chainClass_map_mapSlots (K := K) τ _).symm.trans (congrArg _ ?_)
  have hnil : List.finRange T.numClosed = [] := by rw [List.finRange_eq_nil_iff]; exact hT
  simp only [relabelling, hnil, List.flatMap_nil, List.append_nil, hm, List.flatMap_map,
    List.map_flatMap, turnedStrip, List.map_cons, List.map_nil, CellItem.mapSlots, Prod.map, id,
    Equiv.refl_apply]
  refine List.flatMap_congr fun i _ => ?_
  have hqi : q i ∈ m.slots := by
    rw [hslots]; exact List.mem_flatMap.2 ⟨i, List.mem_finRange i, by simp⟩
  have hpi : p i ∈ m.slots := by
    rw [hslots]; exact List.mem_flatMap.2 ⟨i, List.mem_finRange i, by simp⟩
  rw [hτ _ hqi, hτ _ hpi, hfq, hfp]

variable {j m : Fin T.numOpen}

/-- **The merge splits the unit.** -/
theorem chainClass_unitCell_mergeCell (hT : T.numClosed = 0) (hj : T.src j = T.tgt j)
    (hm : T.src m = T.tgt j) (h : m ≠ j) :
    chainClass K d (openGlue (unitCell T j) (mergeCell T j m h)) =
      chainClass K d (relabelling (dropBoundary T j) (dropBoundary T j) (Equiv.refl _)
        (Equiv.refl _)) := by
  set o' := undropSlot j m h with ho'
  have hu := isNodal_unitCell j hT hj
  obtain ⟨e₀, h₀⟩ := chainClass_openGlue_strips (K := K) (d := d)
    (X := ([.disc [(0, some (T.src j)), (1, some (T.tgt j)), (2, some (T.tgt m))],
      .openOut o' 0, .openIn j 1, .openIn m 2] : CellList T (dropBoundary T j)))
    (S := mergeStrips T j m h) hT hu (isNodal_mergeCell j m h hT hj hm)
  have hkeys : ((mergeStrips T j m h).map (·.1)).Nodup := by
    simp only [mergeStrips, List.map_map]
    exact ((List.nodup_finRange _).filter _).map (dropSlot_injective j)
  have hr := isNodal_mergeCell j m h hT hj hm
  have hsj : inSlot (mergeCell T j m h) j = some 1 := hr.inSlot_eq (by simp [mergeCell])
  have hsm : inSlot (mergeCell T j m h) m = some 2 := hr.inSlot_eq (by simp [mergeCell])
  rw [mergeCell] at hsj hsm ⊢
  set s := inSlot ([.disc [(0, some (T.src j)), (1, some (T.tgt j)), (2, some (T.tgt m))],
      .openOut o' 0, .openIn j 1, .openIn m 2] ++
    (mergeStrips T j m h).flatMap stripItems) with hs
  -- the outgoing boundaries of the strips of the unit
  set F : Fin (T.numOpen - 1) → CellList (dropBoundary T j) (dropBoundary T j) := fun i =>
    [.disc [(2 * (2 * i.val + 1), some (T.src (dropSlot j i))),
        (2 * (2 * i.val + 2), some (T.tgt (dropSlot j i)))],
      if i = o' then .edge 5 (2 * (2 * i.val + 1)) else .openOut i (2 * (2 * i.val + 1)),
      .openIn i (2 * (2 * i.val + 2))] with hF
  have hroute : (unitCell T j).filterMap
      (routeItem (routeTable (fun _ => none) (mergeStrips T j m h)) s) =
        [.disc [(0, some (T.src j))], .edge 3 0] ++ (List.finRange _).flatMap F := by
    have hnj : j ∉ (mergeStrips T j m h).map (·.1) := by
      simpa [mergeStrips] using fun x _ => dropSlot_ne j x
    simp only [unitCell, unitStrips, List.flatMap_map, stripItems, List.filterMap_append,
      List.filterMap_flatMap]
    refine congrArg₂ (· ++ ·) ?_ (List.flatMap_congr fun i _ => ?_)
    · simp [routeItem, glueLeftItem, routeTable_of_notMem hkeys hnj, hsj]
    · by_cases hi : i = o'
      · have hn : dropSlot j i ∉ (mergeStrips T j m h).map (·.1) := by
          simp only [mergeStrips, List.map_map, List.mem_map, List.mem_filter]
          rintro ⟨x, ⟨-, hx⟩, e⟩
          exact of_decide_eq_true hx ((dropSlot_injective j e).trans hi)
        have hm' : dropSlot j i = m := by rw [hi, ho', dropSlot_undropSlot]
        rw [hm'] at hn
        simp [hF, if_pos hi, routeItem, glueLeftItem, routeTable_of_notMem hkeys hn,
          hm', hsm]
      · have := routeTable_of_mem hkeys
          (z := (dropSlot j i, i, 2 * i.val + 3, 2 * i.val + 4))
          (List.mem_map.2 ⟨i, List.mem_filter.2 ⟨List.mem_finRange i, by simpa using hi⟩, rfl⟩)
        simp [hF, if_neg hi, routeItem, glueLeftItem, this]
  rw [hroute] at e₀ h₀
  simp only [glueRightItem, List.filterMap_cons, List.filterMap_nil, List.map_cons, List.map_nil,
    Prod.map, id, List.cons_append, List.nil_append] at e₀ h₀
  obtain ⟨e₁, h₁⟩ := chainClass_absorb_unit_openOut (K := K) (d := d) [] [] _ h₀
  simp only [List.nil_append] at e₁ h₁
  -- the strip at the merge
  obtain ⟨A, B, hAB⟩ := List.append_of_mem (List.mem_finRange o')
  have hsplit : (List.finRange (T.numOpen - 1)).flatMap F =
      (A.flatMap F ++ [.disc [(2 * (2 * o'.val + 1), some (T.src (dropSlot j o'))),
          (2 * (2 * o'.val + 2), some (T.tgt (dropSlot j o')))]]) ++
        .edge 5 (2 * (2 * o'.val + 1)) :: (.openIn o' (2 * (2 * o'.val + 2)) :: B.flatMap F) := by
    simp [hAB, hF]
  rw [hsplit] at e₁ h₁ e₀
  obtain ⟨e₂, h₂⟩ := chainClass_absorb_strip (K := K) (d := d) [] _ _ h₁
  have hlist : (A.flatMap F ++ [.disc [(2 * (2 * o'.val + 1), some (T.src (dropSlot j o'))),
        (2 * (2 * o'.val + 2), some (T.tgt (dropSlot j o')))]]) ++
      .openOut o' (2 * (2 * o'.val + 1)) :: (.openIn o' (2 * (2 * o'.val + 2)) :: B.flatMap F) =
      ((List.finRange (T.numOpen - 1)).map fun i =>
        ((i, i, 2 * (2 * i.val + 1), 2 * (2 * i.val + 2)) :
          Strip (dropBoundary T j) (dropBoundary T j))).flatMap stripItems := by
    have hnd : (List.finRange (T.numOpen - 1)).Nodup := List.nodup_finRange _
    rw [hAB, List.nodup_append, List.nodup_cons] at hnd
    have hA : ∀ i ∈ A, i ≠ o' := fun i hi e => hnd.2.2 i hi o' List.mem_cons_self e
    have hB : ∀ i ∈ B, i ≠ o' := fun i hi e => hnd.2.1.1 (e ▸ hi)
    simp only [List.flatMap_map, hAB, List.flatMap_append, List.flatMap_cons, stripItems,
      List.append_assoc, List.cons_append, List.nil_append]
    refine congrArg₂ (· ++ ·) (List.flatMap_congr fun i hi => by simp [hF, hA i hi])
      (congrArg (List.cons _) (congrArg (List.cons _) (congrArg (List.cons _)
        (List.flatMap_congr fun i hi => by simp [hF, hB i hi]))))
  simp only [List.nil_append] at e₂ h₂
  rw [hlist] at e₂ h₂
  exact e₀.trans (e₁.trans (e₂.trans (chainClass_strips_eq_relabelling rfl _ _ h₂)))

variable {k : Fin T.numOpen}

/-- A unit passes through the merge of another unit that does not involve it. -/
theorem exists_openGlue_unitCell_mergeCell (hT : T.numClosed = 0) (hj : T.src j = T.tgt j)
    (hm : T.src m = T.tgt m) (hmk : T.src k = T.tgt m) (hkm : k ≠ m) (hjm : j ≠ m)
    (hjk : j ≠ k) :
    ∃ l' : CellList (dropBoundary T j) (dropBoundary (dropBoundary T m) (undropSlot m j hjm)),
      l'.IsNodal ∧
      chainClass K d (openGlue (unitCell T j) (mergeCell T m k hkm)) =
        chainClass K d (openGlue l' (unitCell (dropBoundary T m) (undropSlot m j hjm))) := by
  have hu := isNodal_unitCell j hT hj
  have hr := isNodal_mergeCell m k hkm hT hm hmk
  obtain ⟨e₀, h₀⟩ := chainClass_openGlue_strips (K := K) (d := d)
    (X := ([.disc [(0, some (T.src m)), (1, some (T.tgt m)), (2, some (T.tgt k))],
      .openOut (undropSlot m k hkm) 0, .openIn m 1, .openIn k 2] : CellList T (dropBoundary T m)))
    (S := mergeStrips T m k hkm) hT hu hr
  have hkeys : ((mergeStrips T m k hkm).map (·.1)).Nodup := by
    simp only [mergeStrips, List.map_map]
    exact ((List.nodup_finRange _).filter _).map (dropSlot_injective m)
  set o := undropSlot m j hjm with ho
  have hrt : routeTable (fun _ => none) (mergeStrips T m k hkm) j = some o := by
    have := routeTable_of_mem hkeys (z := (dropSlot m o, o, 2 * o.val + 3, 2 * o.val + 4))
      (List.mem_map.2 ⟨o, List.mem_filter.2 ⟨List.mem_finRange _, ?_⟩, rfl⟩)
    · simpa [ho, dropSlot_undropSlot] using this
    · simp only [decide_not, Bool.not_eq_true', decide_eq_false_iff_not, ho]
      intro e
      exact hjk (by simpa [dropSlot_undropSlot] using congrArg (dropSlot m) e)
  set s := inSlot ([.disc [(0, some (T.src m)), (1, some (T.tgt m)), (2, some (T.tgt k))],
      .openOut (undropSlot m k hkm) 0, .openIn m 1, .openIn k 2] ++
    (mergeStrips T m k hkm).flatMap stripItems) with hs
  have hhead : (unitCell T j).filterMap
      (routeItem (routeTable (fun _ => none) (mergeStrips T m k hkm)) s) =
      [.disc [(0, some (T.src j))], .openOut o 0] ++ ((unitStrips T j).flatMap stripItems).filterMap
        (routeItem (routeTable (fun _ => none) (mergeStrips T m k hkm)) s) := by
    simp [unitCell, routeItem, glueLeftItem, hrt]
  rw [hhead] at e₀ h₀
  simp only [List.cons_append, List.nil_append] at h₀
  obtain ⟨l', hl', e⟩ := exists_openGlue_unitCell (K := K) (d := d) rfl rfl h₀
  exact ⟨l', hl', e₀.trans e⟩

/-- **The exchange law**: a unit followed by the idempotent of another unit, whose successor it is
not, factors through itself. -/
theorem exists_exchange (hT : T.numClosed = 0) (hj : T.src j = T.tgt j)
    (hm : T.src m = T.tgt m) (hmk : T.src k = T.tgt m) (hkm : k ≠ m) (hjm : j ≠ m)
    (hjk : j ≠ k) :
    ∃ ψ : CellList (dropBoundary T j) (dropBoundary T j), ψ.IsNodal ∧
      chainClass K d (openGlue (openGlue (unitCell T j) (mergeCell T m k hkm)) (unitCell T m)) =
        chainClass K d (openGlue ψ (unitCell T j)) := by
  have hu := isNodal_unitCell j hT hj
  have hr := isNodal_mergeCell m k hkm hT hm hmk
  have hum := isNodal_unitCell m hT hm
  obtain ⟨l', hl', e₁⟩ := exists_openGlue_unitCell_mergeCell (K := K) (d := d) hT hj hm hmk hkm
    hjm hjk
  have hj' : (dropBoundary T m).src (undropSlot m j hjm) =
      (dropBoundary T m).tgt (undropSlot m j hjm) := by
    simp [dropSlot_undropSlot, hj]
  have huo := isNodal_unitCell (T := dropBoundary T m) (undropSlot m j hjm) rfl hj'
  have h₁ := hu.openGlue hT hr
  have h₂ := hl'.openGlue rfl huo
  have e₂ := chainClass_openGlue_congr_left (K := K) (d := d) rfl h₁ h₂ hum e₁
  have e₃ := chainClass_openGlue_assoc K d rfl rfl hl' huo hum
  obtain ⟨e₄, h₄⟩ := chainClass_openGlue_unitCell (K := K) (d := d) hT hm huo
  obtain ⟨A, B, hAB⟩ : ∃ A B : CellList (dropBoundary (dropBoundary T m) (undropSlot m j hjm)) T,
      insertUnit m (unitCell (dropBoundary T m) (undropSlot m j hjm)) =
        A ++ .disc [(0, some (T.src j))] :: .openOut j 0 :: B :=
    ⟨[.disc [(1, some (T.src m))], .openOut m 1],
      ((unitStrips (dropBoundary T m) (undropSlot m j hjm)).flatMap stripItems).map (insertItem m),
      by
        simp [insertUnit, unitCell, insertItem, dropSlot_undropSlot]⟩
  rw [hAB] at e₄ h₄
  obtain ⟨l'', hl'', e₅⟩ := exists_openGlue_unitCell (K := K) (d := d) rfl hT h₄
  refine ⟨openGlue l' l'', hl'.openGlue rfl hl'', ?_⟩
  rw [e₂, e₃, chainClass_openGlue_assoc K d rfl rfl hl' hl'' hu]
  exact chainClass_openGlue_congr_right (K := K) (d := d) rfl hl' (huo.openGlue rfl hum)
    (hl''.openGlue rfl hu) (e₄.trans e₅)

end ChainFactorization
