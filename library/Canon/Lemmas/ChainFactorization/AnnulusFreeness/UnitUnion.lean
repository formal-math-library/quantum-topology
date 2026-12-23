/-
Idempotents of units beside identities.
-/
import Canon.Lemmas.ChainFactorization.AnnulusFreeness.UnitLaws
import Canon.Lemmas.ChainFactorization.CellularUnion.Identifications

/-!
# Idempotents of units beside identities

The merge of an interval `j` into `m` followed by the unit at `j` has a normal shape: a disc with
one slot, a disc with three and strips.  Its union with an identity, with both boundaries renamed,
has the same shape, so idempotents of units are kept by unions.

* `ChainFactorization.CellList.idemShape`: the shape.
* `ChainFactorization.chainClass_idemShape_congr`: independence of slots and of the order.
* `ChainFactorization.chainClass_idemCell_union`: union with an identity on the right.
* `ChainFactorization.chainClass_idemCell_union'`: union with an identity on the left.
-/

universe w u

namespace ChainFactorization

open CellList

variable {K : Type w} [CommRing K] {L : Type u} {d : ℤ} {α β : OpenClosedBoundary L}
  {T T' T'' : OpenClosedBoundary L}

/-- A disc with two slots may be turned in any list. -/
theorem chainClass_turn (pre post : CellList α β) (p q : ℕ) (la lb : Option L) :
    chainClass K d (pre ++ .disc [(p, la), (q, lb)] :: post) =
      chainClass K d (pre ++ .disc [(q, lb), (p, la)] :: post) := by
  by_cases h : CellList.IsNodal (pre ++ .disc [(p, la), (q, lb)] :: post)
  · exact (chainClass_turn_strip pre post p q la lb h).1
  · rw [chainClass_eq_zero h, chainClass_eq_zero fun h' =>
      h (chainClass_turn_strip (K := K) (d := d) pre post q p lb la h').2]

/-- Blocks of degree zero may be listed in any order. -/
theorem chainClass_flatMap_perm {ι : Type*} (f : ι → CellList α β) (hf : ∀ i, (f i).degree d = 0)
    {l l' : List ι} (h : l.Perm l') : ∀ pre : CellList α β,
      chainClass K d (pre ++ l.flatMap f) = chainClass K d (pre ++ l'.flatMap f) := by
  induction h with
  | nil => exact fun _ => rfl
  | cons a _ ih =>
    intro pre
    simpa [List.append_assoc] using ih (pre ++ f a)
  | swap a b l =>
    intro pre
    simpa [List.append_assoc] using chainClass_move_block pre (f b) (f a) (l.flatMap f) (hf b)
  | trans _ _ ih ih' => exact fun pre => (ih pre).trans (ih' pre)

/-- Strips with the outgoing slot first have the chain of those with the incoming slot first. -/
theorem chainClass_flatMap_turn {ι : Type*} (i : ι → Fin α.numOpen) (o : ι → Fin β.numOpen)
    (p q : ι → ℕ) (lp lq : ι → Option L) : ∀ (l : List ι) (pre : CellList α β),
      chainClass K d (pre ++ l.flatMap fun z =>
          [.disc [(q z, lq z), (p z, lp z)], .openOut (o z) (p z), .openIn (i z) (q z)]) =
        chainClass K d (pre ++ l.flatMap fun z =>
          [.disc [(p z, lp z), (q z, lq z)], .openOut (o z) (p z), .openIn (i z) (q z)])
  | [], pre => by simp
  | z :: l, pre => by
    have e := chainClass_flatMap_turn i o p q lp lq l
      (pre ++ [.disc [(p z, lp z), (q z, lq z)], .openOut (o z) (p z), .openIn (i z) (q z)])
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.append_assoc] at e ⊢
    exact (chainClass_turn pre _ _ _ _ _).trans e

namespace CellList

/-- The shape of the idempotent of a unit at `j` with successor `m`: a disc with one slot at `j`,
a disc with three at `m` and strips at the other intervals. -/
def idemShape (j m : Fin T.numOpen) (s : Fin 4 → ℕ) (p q : Fin T.numOpen → ℕ)
    (os : List (Fin T.numOpen)) : CellList T T :=
  [.disc [(s 0, some (T.src j))], .openOut j (s 0),
      .disc [(s 1, some (T.src j)), (s 2, some (T.tgt j)), (s 3, some (T.tgt m))],
      .openOut m (s 1), .openIn j (s 2), .openIn m (s 3)] ++
    os.flatMap fun o => stripItems (o, o, p o, q o)

/-- The intervals beside a unit and the one after it. -/
def otherSlots (j m : Fin T.numOpen) : List (Fin T.numOpen) :=
  (List.finRange T.numOpen).filter fun o => decide (o ≠ j ∧ o ≠ m)

/-- The idempotent of a unit on standard slots. -/
def idemCell (j m : Fin T.numOpen) : CellList T T :=
  idemShape j m Fin.val (fun o => 2 * o.val + 4) (fun o => 2 * o.val + 5) (otherSlots j m)

end CellList

variable {j m : Fin T.numOpen}

/-- The chain of the shape depends neither on the slots nor on the order of the strips. -/
theorem chainClass_idemShape_congr (j m : Fin T.numOpen) {s : Fin 4 → ℕ}
    {p q : Fin T.numOpen → ℕ} {os : List (Fin T.numOpen)}
    (h : Function.Injective (Sum.elim s (Sum.elim p q))) (hos : os.Perm (otherSlots j m)) :
    chainClass K d (idemShape j m s p q os) = chainClass K d (idemCell j m) := by
  have h' : Function.Injective (Sum.elim (Fin.val : Fin 4 → ℕ) (Sum.elim
      (fun o : Fin T.numOpen => 2 * o.val + 4) fun o : Fin T.numOpen => 2 * o.val + 5)) := by
    rintro (a | a | a) (b | b | b) e <;> simp only [Sum.elim_inl, Sum.elim_inr] at e <;>
      first
      | (obtain rfl : a = b := Fin.ext (by omega); rfl)
      | (exfalso; omega)
  let ι := Fin 4 ⊕ Fin T.numOpen ⊕ Fin T.numOpen
  obtain ⟨σ, hσ⟩ := exists_perm_of_injective _ _ (h.comp (Fintype.equivFin ι).symm.injective)
    (h'.comp (Fintype.equivFin ι).symm.injective)
  have key : ∀ x : ι, σ (Sum.elim s (Sum.elim p q) x) = Sum.elim _ (Sum.elim _ _) x := fun x => by
    simpa using hσ (Fintype.equivFin ι x)
  refine (chainClass_flatMap_perm (fun o => stripItems (o, o, p o, q o)) (fun o => by
    simp [stripItems, CellList.degree, CellItem.degree, CellItem.cellDim, CellItem.detCount])
    hos _).trans ?_
  rw [← chainClass_map_mapSlots σ]
  refine congrArg _ ?_
  have hs : ∀ i, σ (s i) = i.val := fun i => key (.inl i)
  have hp : ∀ o, σ (p o) = 2 * o.val + 4 := fun o => key (.inr (.inl o))
  have hq : ∀ o, σ (q o) = 2 * o.val + 5 := fun o => key (.inr (.inr o))
  simp [idemCell, idemShape, stripItems, List.map_flatMap, CellItem.mapSlots, hs, hp, hq]

/-- **A merge followed by its unit** is the idempotent shape. -/
theorem chainClass_openGlue_mergeCell_unitCell (hT : T.numClosed = 0) (h : m ≠ j)
    (hj : T.src j = T.tgt j) (hm : T.src m = T.tgt j) :
    chainClass K d (openGlue (mergeCell T j m h) (unitCell T j)) =
      chainClass K d (idemCell j m) := by
  obtain ⟨e, -⟩ := chainClass_openGlue_unitCell (K := K) (d := d) hT hj
    (isNodal_mergeCell j m h hT hj hm)
  let s : Fin 4 → ℕ := ![1, 0, 2, 4]
  let p : Fin T.numOpen → ℕ := fun o =>
    if ho : o = j then 4 * T.numOpen + 6 else 2 * (2 * (undropSlot j o ho).val + 3)
  let q : Fin T.numOpen → ℕ := fun o =>
    if ho : o = j then 4 * T.numOpen + 8 else 2 * (2 * (undropSlot j o ho).val + 4)
  have hinj : Function.Injective (Sum.elim s (Sum.elim p q)) := by
    have hu : ∀ (a b : Fin T.numOpen) (ha : a ≠ j) (hb : b ≠ j),
        (undropSlot j a ha).val = (undropSlot j b hb).val → a = b := fun a b ha hb e => by
      have := congrArg (dropSlot j) (Fin.ext e)
      rwa [dropSlot_undropSlot, dropSlot_undropSlot] at this
    rintro (a | a | a) (b | b | b) e <;> simp only [Sum.elim_inl, Sum.elim_inr, s, p, q] at e <;>
      try split_ifs at e
    all_goals first
      | (fin_cases a <;> fin_cases b <;> simp at e ⊢)
      | (fin_cases a <;> simp at e <;> omega)
      | (fin_cases b <;> simp at e <;> omega)
      | (exfalso; omega)
      | (subst_vars; rfl)
      | (obtain rfl := hu a b ‹_› ‹_› (by omega); rfl)
  have hperm : (((List.finRange (T.numOpen - 1)).filter fun o => decide (o ≠ undropSlot j m h)).map
      (dropSlot j)).Perm (otherSlots j m) := by
    refine (List.perm_ext_iff_of_nodup (((List.nodup_finRange _).filter _).map
      (dropSlot_injective j)) ((List.nodup_finRange _).filter _)).2 fun o => ?_
    simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    refine ⟨?_, fun ⟨h₁, h₂⟩ => ⟨undropSlot j o h₁, fun e => h₂ ?_, dropSlot_undropSlot _ _ _⟩⟩
    · rintro ⟨i, hi, rfl⟩
      refine ⟨dropSlot_ne j i, fun e => hi ?_⟩
      subst e
      exact (undropSlot_dropSlot j i).symm
    · rw [← dropSlot_undropSlot j o h₁, e, dropSlot_undropSlot]
  refine e.trans (Eq.trans (congrArg _ ?_) (chainClass_idemShape_congr j m hinj hperm))
  simp [insertUnit, mergeCell, mergeStrips, idemShape, stripItems, insertItem, s, p, q,
    List.flatMap_map, List.map_flatMap, dropSlot_undropSlot, dropSlot_ne, undropSlot_dropSlot,
    Prod.map]

/-- **An idempotent of a unit beside an identity**, both boundaries renamed. -/
theorem chainClass_idemCell_union (hT' : T'.numClosed = 0) (e : BoundaryIso (T.union T') T'') :
    chainClass K d (((idemCell j m).disjointUnion
        (relabelling T' T' (Equiv.refl _) (Equiv.refl _))).reindex e e) =
      chainClass K d (idemCell
        (e.intervals (Fin.castAdd _ j)) (e.intervals (Fin.castAdd _ m))) := by
  let P : Fin T''.numOpen → ℕ := fun o => Fin.addCases (fun o => 2 * (2 * o.val + 4))
    (fun o => 2 * (2 * (2 * o.val + 1)) + 1) (e.intervals.symm o : Fin (T.numOpen + T'.numOpen))
  let Q : Fin T''.numOpen → ℕ := fun o => Fin.addCases (fun o => 2 * (2 * o.val + 5))
    (fun o => 2 * (2 * (2 * o.val)) + 1) (e.intervals.symm o : Fin (T.numOpen + T'.numOpen))
  let os : List (Fin T''.numOpen) :=
    (otherSlots j m).map (fun o => e.intervals (Fin.castAdd _ o)) ++
    (List.finRange T'.numOpen).map fun o => e.intervals (Fin.natAdd _ o)
  have hPl : ∀ o : Fin T.numOpen, P (e.intervals (Fin.castAdd _ o)) = 2 * (2 * o.val + 4) :=
    fun o => (congrArg (Fin.addCases (fun o : Fin T.numOpen => 2 * (2 * o.val + 4))
      fun o : Fin T'.numOpen => 2 * (2 * (2 * o.val + 1)) + 1)
        (e.intervals.symm_apply_apply _)).trans (Fin.addCases_left _)
  have hPr : ∀ o : Fin T'.numOpen,
      P (e.intervals (Fin.natAdd _ o)) = 2 * (2 * (2 * o.val + 1)) + 1 :=
    fun o => (congrArg (Fin.addCases (fun o : Fin T.numOpen => 2 * (2 * o.val + 4))
      fun o : Fin T'.numOpen => 2 * (2 * (2 * o.val + 1)) + 1)
        (e.intervals.symm_apply_apply _)).trans (Fin.addCases_right _)
  have hQl : ∀ o : Fin T.numOpen, Q (e.intervals (Fin.castAdd _ o)) = 2 * (2 * o.val + 5) :=
    fun o => (congrArg (Fin.addCases (fun o : Fin T.numOpen => 2 * (2 * o.val + 5))
      fun o : Fin T'.numOpen => 2 * (2 * (2 * o.val)) + 1)
        (e.intervals.symm_apply_apply _)).trans (Fin.addCases_left _)
  have hQr : ∀ o : Fin T'.numOpen, Q (e.intervals (Fin.natAdd _ o)) = 2 * (2 * (2 * o.val)) + 1 :=
    fun o => (congrArg (Fin.addCases (fun o : Fin T.numOpen => 2 * (2 * o.val + 5))
      fun o : Fin T'.numOpen => 2 * (2 * (2 * o.val)) + 1)
        (e.intervals.symm_apply_apply _)).trans (Fin.addCases_right _)
  have hs : ∀ o : Fin T.numOpen, T''.src (e.intervals (Fin.castAdd _ o)) = T.src o ∧
      T''.tgt (e.intervals (Fin.castAdd _ o)) = T.tgt o := fun o =>
    ⟨(e.src_eq _).trans (Fin.append_left _ _ o), (e.tgt_eq _).trans (Fin.append_left _ _ o)⟩
  have hs' : ∀ o : Fin T'.numOpen, T''.src (e.intervals (Fin.natAdd _ o)) = T'.src o ∧
      T''.tgt (e.intervals (Fin.natAdd _ o)) = T'.tgt o := fun o =>
    ⟨(e.src_eq _).trans (Fin.append_right _ _ o), (e.tgt_eq _).trans (Fin.append_right _ _ o)⟩
  have hinj : Function.Injective (Sum.elim (fun i : Fin 4 => 2 * i.val) (Sum.elim P Q)) := by
    have hsplit : ∀ o : Fin T''.numOpen, (∃ i, o = e.intervals (Fin.castAdd _ i)) ∨
        ∃ i, o = e.intervals (Fin.natAdd _ i) := fun o => by
      obtain ⟨x, rfl⟩ := e.intervals.surjective o
      induction x using Fin.addCases with
      | left i => exact Or.inl ⟨i, rfl⟩
      | right i => exact Or.inr ⟨i, rfl⟩
    rintro (a | a | a) (b | b | b) h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
    all_goals
      try rcases hsplit a with ⟨a, rfl⟩ | ⟨a, rfl⟩
    all_goals
      try rcases hsplit b with ⟨b, rfl⟩ | ⟨b, rfl⟩
    all_goals
      try simp only [hPl, hPr, hQl, hQr] at h
    all_goals
      first
      | (obtain rfl : a = b := Fin.ext (by omega); rfl)
      | (exfalso; omega)
  have hperm : os.Perm (otherSlots (e.intervals (Fin.castAdd _ j))
      (e.intervals (Fin.castAdd _ m))) := by
    refine (List.perm_ext_iff_of_nodup ?_ ((List.nodup_finRange _).filter _)).2 fun o => ?_
    · refine List.Nodup.append (((List.nodup_finRange _).filter _).map
        (e.intervals.injective.comp (Fin.castAdd_injective _ _)))
        ((List.nodup_finRange _).map (e.intervals.injective.comp (Fin.natAdd_injective _ _))) ?_
      intro o h h'
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 h
      obtain ⟨b, -, hb⟩ := List.mem_map.1 h'
      have := congrArg Fin.val (e.intervals.injective hb)
      simp at this
      omega
    · obtain ⟨x, rfl⟩ := e.intervals.surjective o
      have hl : ∀ a b : Fin T.numOpen, e.intervals (Fin.castAdd _ a) =
          e.intervals (Fin.castAdd _ b) ↔ a = b := fun a b =>
        ⟨fun h => Fin.castAdd_injective _ _ (e.intervals.injective h), fun h => h ▸ rfl⟩
      have hr : ∀ a b : Fin T'.numOpen, e.intervals (Fin.natAdd _ a) =
          e.intervals (Fin.natAdd _ b) ↔ a = b := fun a b =>
        ⟨fun h => Fin.natAdd_injective _ _ (e.intervals.injective h), fun h => h ▸ rfl⟩
      have hne : ∀ (a : Fin T.numOpen) (b : Fin T'.numOpen),
          e.intervals (Fin.castAdd _ a) ≠ e.intervals (Fin.natAdd _ b) := fun a b h => by
        have := congrArg Fin.val (e.intervals.injective h)
        simp at this
        omega
      induction x using Fin.addCases with
      | left i => simp [os, otherSlots, hl, fun a => (hne i a).symm]
      | right i => simp [os, otherSlots, hr, hne, fun a => (hne a i).symm]
  refine Eq.trans ?_ (chainClass_idemShape_congr _ _ hinj hperm)
  -- turn the strips of the identity
  let head : CellList T'' T'' := (([.disc [(0, some (T.src j))], .openOut j 0,
      .disc [(1, some (T.src j)), (2, some (T.tgt j)), (3, some (T.tgt m))],
      .openOut m 1, .openIn j 2, .openIn m 3] : CellList T T).map
        (leftItem T T T' T')).map (CellItem.transport id e.closed e.closed e.intervals e.intervals)
  let strips : CellList T'' T'' := (otherSlots j m).flatMap fun o =>
    stripItems (e.intervals (Fin.castAdd _ o), e.intervals (Fin.castAdd _ o),
      P (e.intervals (Fin.castAdd _ o)), Q (e.intervals (Fin.castAdd _ o)))
  have hnil : List.finRange T'.numClosed = [] := by rw [List.finRange_eq_nil_iff]; exact hT'
  have hu : ((idemCell j m).disjointUnion
      (relabelling T' T' (Equiv.refl _) (Equiv.refl _))).reindex e e = (head ++ strips) ++
        (List.finRange T'.numOpen).flatMap fun o =>
          [.disc [(2 * (2 * (2 * o.val)) + 1, some (T'.tgt o)),
              (2 * (2 * (2 * o.val + 1)) + 1, some (T'.src o))],
            .openOut (e.intervals (Fin.natAdd _ o)) (2 * (2 * (2 * o.val + 1)) + 1),
            .openIn (e.intervals (Fin.natAdd _ o)) (2 * (2 * (2 * o.val)) + 1)] := by
    simp only [idemCell, idemShape, disjointUnion_eq, relabelling, hnil, List.flatMap_nil,
      List.append_nil, reindex, List.map_append, List.map_flatMap, head, strips]
    simp [stripItems, leftItem, rightItem, CellItem.transport, hPl, hQl, hs, Prod.map]
  rw [hu, chainClass_flatMap_turn (fun o => e.intervals (Fin.natAdd _ o))
    (fun o => e.intervals (Fin.natAdd _ o)) (fun o => 2 * (2 * (2 * o.val + 1)) + 1)
    (fun o => 2 * (2 * (2 * o.val)) + 1) (fun o => some (T'.src o)) (fun o => some (T'.tgt o))]
  refine congrArg _ ?_
  simp [idemShape, os, head, strips, stripItems, List.flatMap_map, leftItem, CellItem.transport,
    hPl, hQl, hPr, hQr, hs, hs', Prod.map]

/-- An idempotent of a unit beside an identity on the left. -/
theorem chainClass_idemCell_union' (hT' : T'.numClosed = 0) (e : BoundaryIso (T'.union T) T'') :
    chainClass K d (((relabelling T' T' (Equiv.refl _) (Equiv.refl _)).disjointUnion
        (idemCell j m)).reindex e e) =
      chainClass K d (idemCell (e.intervals (Fin.natAdd _ j)) (e.intervals (Fin.natAdd _ m))) := by
  have hswap := chainClass_reindex_swap (K := K) (d := d) (idemCell j m)
    (relabelling T' T' (Equiv.refl _) (Equiv.refl _))
  rw [degree_relabelling, mul_zero, Int.negOnePow_zero, Units.val_one, Int.cast_one] at hswap
  have h := chainClass_reindex_congr e e hswap
  rw [reindex_reindex, chains_one_smul] at h
  rw [← h, chainClass_idemCell_union hT' _]
  congr 2 <;> exact congrArg e.intervals (finAddFlip_apply_castAdd _ _)

end ChainFactorization
