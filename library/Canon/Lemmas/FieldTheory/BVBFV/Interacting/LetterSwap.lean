/-
Exchanging two neighbouring letters of the word of one composite variable.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.Relettering

/-!
# Exchanging two letters

The list with two neighbouring letters exchanged in the word of one composite variable has the
same vertices; exchanging the two insertions is a relettering, of sign that of exchanging two
inserted fields.

## Main definitions

* `BVBFV.letterSwap`: the relettering.

## Main results

* `BVBFV.letterSwap_sign`: its sign.
* `BVBFV.feynmanState_letterSwap`: the states on the two lists differ by it.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

section Generic

variable {α : Type*}

/-- Two neighbours in the list of all indices. -/
theorem finRange_eq_append_pair {N : ℕ} (i : ℕ) (h : i + 1 < N) :
    List.finRange N = (List.finRange N).take i ++
      ⟨i, by omega⟩ :: ⟨i + 1, h⟩ :: (List.finRange N).drop (i + 2) := by
  conv_lhs => rw [← List.take_append_drop i (List.finRange N),
    List.drop_eq_getElem_cons (by simp; omega), List.drop_eq_getElem_cons (by simp; omega)]
  simp

/-- The word with two letters exchanged, read in exchanged places. -/
theorem getElem_swap_append (u v : List α) (a b : α) (i : Fin (u ++ a :: b :: v).length)
    (j : ℕ) (hj : j < (u ++ b :: a :: v).length)
    (hij : j = if i.1 = u.length then u.length + 1 else
      if i.1 = u.length + 1 then u.length else i.1) :
    (u ++ b :: a :: v)[j]'hj = (u ++ a :: b :: v).get i := by
  subst hij
  obtain ⟨i, hi⟩ := i
  simp only [List.get_eq_getElem]
  rcases lt_trichotomy i u.length with h | h | h
  · have h1 : i ≠ u.length := by omega
    have h2 : i ≠ u.length + 1 := by omega
    simp [h1, h2, List.getElem_append_left h]
  · subst h
    simp [List.getElem_append_right]
  · obtain ⟨d, rfl⟩ : ∃ d, i = u.length + 1 + d := ⟨i - (u.length + 1), by omega⟩
    rcases d with _ | d
    · simp [List.getElem_append_right]
    · have h1 : u.length + 1 + (d + 1) ≠ u.length := by omega
      have h2 : u.length + 1 + (d + 1) ≠ u.length + 1 := by omega
      simp only [h1, h2, if_false]
      rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      simp [show u.length + 1 + (d + 1) - u.length = d + 1 + 1 by omega]

/-- An entry exchanged in a list. -/
theorem get_append_cons_cast (pre post : List α) (x x' : α)
    (h : (pre ++ x' :: post).length = (pre ++ x :: post).length)
    (c : Fin (pre ++ x :: post).length) :
    (pre ++ x' :: post).get (Fin.cast h.symm c) =
      if c.1 = pre.length then x' else (pre ++ x :: post).get c := by
  obtain ⟨c, hc⟩ := c
  simp only [List.get_eq_getElem, Fin.cast_mk]
  rcases lt_trichotomy c pre.length with hlt | rfl | hgt
  · simp [hlt.ne, List.getElem_append_left hlt]
  · simp
  · obtain ⟨d, rfl⟩ : ∃ d, c = pre.length + 1 + d := ⟨c - (pre.length + 1), by omega⟩
    rw [if_neg (by omega), List.getElem_append_right (by omega),
      List.getElem_append_right (by omega)]
    simp [show pre.length + 1 + d - pre.length = d + 1 by omega]

end Generic

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N} {k : ℕ} (τ : Fin k → V.Monomial)
  (pre post : List (G.variables ι).Point) (inA : Bool) (u v : List ι) (a b : ι) (q : ℕ)
  (α : sideForms n N (bif inA then G.aPart else G.aPartᶜ) q)

variable (G) in
/-- A composite variable of the word `u a b v`. -/
abbrev pairPoint : (G.variables ι).Point :=
  ⟨Sum.inr (inA, ⟨u ++ a :: b :: v, List.append_ne_nil_of_right_ne_nil u
    (List.cons_ne_nil a _)⟩, q), α⟩

variable (G) in
/-- A list with a composite variable of the word `u a b v`. -/
abbrev pairList : List (G.variables ι).Point :=
  pre ++ pairPoint G inA u v a b q α :: post

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The two lists have one length. -/
theorem length_pairPoint : (pairList G pre post inA u v b a q α).length =
    (pairList G pre post inA u v a b q α).length := by simp

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The two lists have their boundary vertices at the same positions. -/
theorem boundaryPositions_pairPoint :
    boundaryPositions G (pairList G pre post inA u v b a q α) = (boundaryPositions G
        (pairList G pre post inA u v a b q α)).map
      (Fin.cast (length_pairPoint pre post inA u v a b q α).symm) := by
  have h : List.finRange (pairList G pre post inA u v b a q α).length = (List.finRange
      (pairList G pre post inA u v a b q α).length).map
      (Fin.cast (length_pairPoint pre post inA u v a b q α).symm) := by
    apply List.ext_getElem <;> simp
  unfold boundaryPositions
  rw [h, List.filter_map]
  congr 1
  refine List.filter_congr fun c _ => ?_
  simp only [Function.comp_apply, get_append_cons_cast pre post (pairPoint G inA u v a b q α)
    (pairPoint G inA u v b a q α) (length_pairPoint pre post inA u v a b q α) c]
  split
  · rename_i hc
    obtain ⟨c, hc'⟩ := c
    subst hc
    simp [CompositeIndex.block?]
  · rfl

/-- The vertex is the one of the exchanged word. -/
abbrev IsSwapVertex (c : Fin (boundaryCount G (pairList G pre post inA u v a b q α))) : Prop :=
  ((boundaryPositions G (pairList G pre post inA u v a b q α)).get c).1 = pre.length

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The words at the exchanged vertex and elsewhere. -/
theorem blockAt_pairPoint (c : Fin (boundaryCount G (pairList G pre post inA u v a b q α))) :
    blockAt G (pairList G pre post inA u v b a q α)
      (Fin.cast (boundaryCount_relabel (boundaryPositions_pairPoint pre post inA u v a b q α)).symm
        c) =
      if IsSwapVertex pre post inA u v a b q α c then (inA, u ++ b :: a :: v)
      else blockAt G (pairList G pre post inA u v a b q α) c := by
  refine (congrArg (fun d => (CompositeIndex.block? ((pairList G pre post inA u v b a q α).get
      d).1).getD (true, []))
    (boundaryPositions_get_relabel (boundaryPositions_pairPoint pre post inA u v a b q α) c)).trans
        ?_
  rw [get_append_cons_cast pre post (pairPoint G inA u v a b q α)
    (pairPoint G inA u v b a q α) (length_pairPoint pre post inA u v a b q α)]
  split <;> rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The word at the exchanged vertex. -/
theorem blockAt_of_isSwapVertex {c : Fin (boundaryCount G (pairList G pre post inA u v a b q α))}
    (h : IsSwapVertex pre post inA u v a b q α c) :
    blockAt G (pairList G pre post inA u v a b q α) c = (inA, u ++ a :: b :: v) := by
  unfold blockAt
  rw [show (pairList G pre post inA u v a b q α).get ((boundaryPositions G
      (pairList G pre post inA u v a b q α)).get c) = pairPoint G inA u v a b q α by
    rw [List.get_eq_getElem, List.getElem_of_eq rfl]
    simp only [show ((boundaryPositions G (pairList G pre post inA u v a b q α)).get c).1 =
        pre.length from h]
    simp]
  rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The words have one length. -/
theorem length_blockAt_pairPoint
    (c : Fin (boundaryCount G (pairList G pre post inA u v a b q α))) :
    (blockAt G (pairList G pre post inA u v b a q α)
      (Fin.cast (boundaryCount_relabel (boundaryPositions_pairPoint pre post inA u v a b q α)).symm
        c)).2.length = (blockAt G (pairList G pre post inA u v a b q α) c).2.length := by
  rw [blockAt_pairPoint]
  split
  · rename_i h
    rw [blockAt_of_isSwapVertex pre post inA u v a b q α h]
    simp
  · rfl

/-- The exchange of the two places at one vertex. -/
def vertexSwap (c : Fin (boundaryCount G (pairList G pre post inA u v a b q α))) :
    Equiv.Perm (Fin (blockAt G (pairList G pre post inA u v a b q α) c).2.length) :=
  if h : IsSwapVertex pre post inA u v a b q α c then
    Equiv.swap ⟨u.length, by rw [blockAt_of_isSwapVertex pre post inA u v a b q α h]; simp⟩
      ⟨u.length + 1, by rw [blockAt_of_isSwapVertex pre post inA u v a b q α h]; simp⟩
  else Equiv.refl _

/-- The correspondence of the insertions. -/
def insertionSwap : HalfEdge V G τ (pairList G pre post inA u v a b q α) ≃ HalfEdge V G τ
    (pairList G pre post inA u v b a q α) :=
  Equiv.sumCongr (Equiv.refl _)
    (Equiv.sigmaCongr
      (finCongr (boundaryCount_relabel
        (boundaryPositions_pairPoint pre post inA u v a b q α)).symm) fun c =>
      (vertexSwap pre post inA u v a b q α c).trans
        (finCongr (length_blockAt_pairPoint pre post inA u v a b q α c).symm))

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The correspondence keeps the fields. -/
theorem field_insertionSwap (h : HalfEdge V G τ (pairList G pre post inA u v a b q α)) :
    (insertionSwap τ pre post inA u v a b q α h).field = h.field := by
  rcases h with g | ⟨c, p⟩
  · rfl
  · have key : ∀ (z z' : Bool × List ι) (i : Fin z.2.length) (i' : Fin z'.2.length),
        z'.1 = z.1 → z'.2.get i' = z.2.get i →
        (if z'.1 then Sum.inr (z'.2.get i') else Sum.inl (z'.2.get i') : ι ⊕ ι) =
          if z.1 then Sum.inr (z.2.get i) else Sum.inl (z.2.get i) := by
      intro z z' i i' h1 h2; rw [h1, h2]
    have hget : ∀ (z w : Bool × List ι) (e : z = w) (i : Fin z.2.length),
        z.2.get i = w.2.get (Fin.cast (by rw [e]) i) := by
      intro z w e i; subst e; rfl
    have hinA : (blockAt G (pairList G pre post inA u v b a q α) (Fin.cast (boundaryCount_relabel
        (boundaryPositions_pairPoint pre post inA u v a b q α)).symm c)).1 =
          (blockAt G (pairList G pre post inA u v a b q α) c).1 := by
      rw [blockAt_pairPoint]
      split
      · rename_i hc; rw [blockAt_of_isSwapVertex pre post inA u v a b q α hc]
      · rfl
    refine key (blockAt G (pairList G pre post inA u v a b q α) c) (blockAt G
        (pairList G pre post inA u v b a q α) (Fin.cast (boundaryCount_relabel
        (boundaryPositions_pairPoint pre post inA u v a b q α)).symm c)) p
      (Fin.cast (length_blockAt_pairPoint pre post inA u v a b q α c).symm
        (vertexSwap pre post inA u v a b q α c p)) hinA ?_
    have hb' := blockAt_pairPoint pre post inA u v a b q α c
    by_cases hc : IsSwapVertex pre post inA u v a b q α c
    · rw [if_pos hc] at hb'
      rw [hget _ _ hb', hget _ _ (blockAt_of_isSwapVertex pre post inA u v a b q α hc)]
      refine getElem_swap_append u v a b _ _ _ ?_
      simp only [Fin.val_cast, vertexSwap, dif_pos hc, Equiv.swap_apply_def, Fin.ext_iff]
      split_ifs <;> rfl
    · rw [if_neg hc] at hb'
      rw [hget _ _ hb']
      refine congrArg _ (Fin.ext ?_)
      simp [vertexSwap, dif_neg hc]

/-- **Exchanging two letters** as a relettering. -/
def letterSwap : Relettering V G τ (pairList G pre post inA u v a b q α)
    (pairList G pre post inA u v b a q α) where
  count_eq := boundaryCount_relabel (boundaryPositions_pairPoint pre post inA u v a b q α)
  length_eq := length_pairPoint pre post inA u v a b q α
  position_eq c :=
    boundaryPositions_get_relabel (boundaryPositions_pairPoint pre post inA u v a b q α) c
  residual_eq c hc := by
    rw [get_append_cons_cast pre post (pairPoint G inA u v a b q α)
      (pairPoint G inA u v b a q α) (length_pairPoint pre post inA u v a b q α), if_neg]
    intro he
    obtain ⟨c, hc'⟩ := c
    subst he
    simp [CompositeIndex.block?] at hc
  residual_iff c hc := by
    rw [get_append_cons_cast pre post (pairPoint G inA u v a b q α)
      (pairPoint G inA u v b a q α) (length_pairPoint pre post inA u v a b q α)] at hc
    split at hc
    · simp [CompositeIndex.block?] at hc
    · exact hc
  degree_eq c := by
    rw [get_append_cons_cast pre post (pairPoint G inA u v a b q α)
      (pairPoint G inA u v b a q α) (length_pairPoint pre post inA u v a b q α)]
    split
    · rename_i he
      obtain ⟨c, hc'⟩ := c
      subst he
      simp only [List.get_eq_getElem, List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem_cons_zero]
      show compositeDegree n inA _ - (q : ℤ) = compositeDegree n inA _ - (q : ℤ)
      simp
    · rfl
  form_eq c y := by
    rw [boundaryPositions_get_relabel (boundaryPositions_pairPoint pre post inA u v a b q α) c]
    generalize (boundaryPositions G (pairList G pre post inA u v a b q α)).get c = d
    unfold boundaryForm
    rw [get_append_cons_cast pre post (pairPoint G inA u v a b q α)
      (pairPoint G inA u v b a q α) (length_pairPoint pre post inA u v a b q α)]
    by_cases he : d.1 = pre.length
    · obtain ⟨d, hd'⟩ := d
      subst he
      simp
    · simp only [if_neg he]
  inA_eq c := by
    rw [blockAt_pairPoint]
    split
    · rename_i h; rw [blockAt_of_isSwapVertex pre post inA u v a b q α h]
    · rfl
  wordLength_eq c := length_blockAt_pairPoint pre post inA u v a b q α c
  insertion := insertionSwap τ pre post inA u v a b q α
  insertion_inl _ := rfl
  insertion_inr _ := ⟨_, rfl⟩
  field_eq := field_insertionSwap τ pre post inA u v a b q α

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The two exchanged insertions at the exchanged vertex. -/
theorem actionSlots_letterSwap :
    ∃ (A B : List (GraphSlot V G τ (pairList G pre post inA u v a b q α)))
      (h₀ h₁ : HalfEdge V G τ (pairList G pre post inA u v a b q α)),
      h₀ ≠ h₁ ∧ fieldDegree n h₀.field = (if inA then (n : ℤ) - 1 else 1) ∧
      fieldDegree n h₁.field = (if inA then (n : ℤ) - 1 else 1) ∧
      actionSlots V G τ (pairList G pre post inA u v a b q α) =
        A ++ Sum.inr h₀ :: Sum.inr h₁ :: B ∧
      (actionSlots V G τ (pairList G pre post inA u v b a q α)).map
          (letterSwap τ pre post inA u v a b q α).slotMap.symm =
        A ++ Sum.inr h₁ :: Sum.inr h₀ :: B := by
  set R := letterSwap τ pre post inA u v a b q α with hR
  -- the exchanged vertex
  have hmem : (⟨pre.length, by simp⟩ : Fin (pairList G pre post inA u v a b q α).length) ∈
      boundaryPositions G (pairList G pre post inA u v a b q α) :=
    List.mem_filter.mpr ⟨List.mem_finRange _, by simp [CompositeIndex.block?]⟩
  obtain ⟨c₀, hc₀⟩ := List.get_of_mem hmem
  change Fin (boundaryCount G (pairList G pre post inA u v a b q α)) at c₀
  have hsv : IsSwapVertex pre post inA u v a b q α c₀ := congrArg Fin.val hc₀
  have hsv' : ∀ c, IsSwapVertex pre post inA u v a b q α c → c = c₀ := fun c h =>
    List.nodup_iff_injective_get.1 ((List.nodup_finRange _).filter _)
      (Fin.ext (h.trans hsv.symm))
  have hblock := blockAt_of_isSwapVertex pre post inA u v a b q α hsv
  have hlen : u.length + 1 < (blockAt G (pairList G pre post inA u v a b q α) c₀).2.length := by
    rw [hblock]; simp
  obtain ⟨C, D, hCD⟩ := List.append_of_mem (List.mem_finRange c₀)
  have hnd : (C ++ c₀ :: D).Nodup := hCD ▸ List.nodup_finRange _
  set h₀ : HalfEdge V G τ (pairList G pre post inA u v a b q α) :=
    Sum.inr ⟨c₀, ⟨u.length, by omega⟩⟩ with h₀_def
  set h₁ : HalfEdge V G τ (pairList G pre post inA u v a b q α) :=
    Sum.inr ⟨c₀, ⟨u.length + 1, hlen⟩⟩ with h₁_def
  let blk : Fin (boundaryCount G (pairList G pre post inA u v a b q α)) →
      List (GraphSlot V G τ (pairList G pre post inA u v a b q α)) := fun c =>
    Sum.inl (Sum.inr c) ::
      (boundaryInsertions V G τ (pairList G pre post inA u v a b q α) c).map Sum.inr
  let bulk : List (GraphSlot V G τ (pairList G pre post inA u v a b q α)) :=
    (List.finRange k).flatMap fun w => Sum.inl (Sum.inl w) ::
      (bulkInsertions V G τ (pairList G pre post inA u v a b q α) w).map Sum.inr
  set I := List.finRange (blockAt G (pairList G pre post inA u v a b q α) c₀).2.length
  refine ⟨bulk ++ C.flatMap blk ++ Sum.inl (Sum.inr c₀) ::
      (I.take u.length).map (fun p => Sum.inr (Sum.inr ⟨c₀, p⟩)),
    (I.drop (u.length + 2)).map (fun p => Sum.inr (Sum.inr ⟨c₀, p⟩)) ++ D.flatMap blk, h₀, h₁,
    by simp [h₀_def, h₁_def], ?_, ?_, ?_, ?_⟩
  · simp only [h₀_def, HalfEdge.field, hblock]
    cases inA <;> simp [fieldDegree]
  · simp only [h₁_def, HalfEdge.field, hblock]
    cases inA <;> simp [fieldDegree]
  · show bulk ++ (List.finRange (boundaryCount G (pairList G pre post inA u v a b q α))).flatMap
      blk = _
    rw [hCD, List.flatMap_append, List.flatMap_cons]
    conv_lhs =>
      simp only [blk, boundaryInsertions]
      rw [finRange_eq_append_pair u.length hlen]
    simp [h₀_def, h₁_def, blk, I, boundaryInsertions, List.append_assoc, Function.comp_def]
  · have hfin : List.finRange (boundaryCount G (pairList G pre post inA u v b a q α)) =
      (List.finRange (boundaryCount G (pairList G pre post inA u v a b q α))).map
        (Fin.cast R.count_eq.symm) := by
      apply List.ext_getElem <;> simp [R.count_eq]
    have hblk : ∀ c, (Sum.inl (Sum.inr (Fin.cast R.count_eq.symm c)) ::
        (boundaryInsertions V G τ (pairList G pre post inA u v b a q α) (Fin.cast R.count_eq.symm
            c)).map Sum.inr).map
          R.slotMap.symm =
        Sum.inl (Sum.inr c) :: ((List.finRange (blockAt G (pairList G pre post inA u v a b q α)
            c).2.length).map fun p =>
          Sum.inr (Sum.inr ⟨c, vertexSwap pre post inA u v a b q α c p⟩)) := by
      intro c
      have hf : List.finRange (blockAt G (pairList G pre post inA u v b a q α) (Fin.cast
          R.count_eq.symm c)).2.length =
          (List.finRange (blockAt G (pairList G pre post inA u v a b q α) c).2.length).map
            (Fin.cast (R.wordLength_eq c).symm) := by
        apply List.ext_getElem <;> simp [R.wordLength_eq c]
      simp only [boundaryInsertions, List.map_cons, List.map_map]
      rw [hf, List.map_map]
      refine congrArg₂ List.cons (R.slotMap.symm_apply_eq.2 rfl) (List.map_congr_left fun p _ => ?_)
      refine R.slotMap.symm_apply_eq.2 (congrArg (Sum.inr ∘ Sum.inr) (Sigma.ext rfl (heq_of_eq ?_)))
      refine Fin.ext ?_
      show p.1 = ((vertexSwap pre post inA u v a b q α c)
        ((vertexSwap pre post inA u v a b q α c) p)).1
      by_cases hc : IsSwapVertex pre post inA u v a b q α c
      · simp [vertexSwap, dif_pos hc]
      · simp [vertexSwap, dif_neg hc]
    have hblk' : ∀ c ∈ C ++ D, (Sum.inl (Sum.inr (Fin.cast R.count_eq.symm c)) ::
        (boundaryInsertions V G τ (pairList G pre post inA u v b a q α) (Fin.cast R.count_eq.symm
            c)).map Sum.inr).map
          R.slotMap.symm = blk c := by
      intro c hc
      rw [hblk]
      have hne : ¬ IsSwapVertex pre post inA u v a b q α c := fun h => by
        have := hsv' c h
        subst this
        exact (List.nodup_cons.1 (List.nodup_middle.1 hnd)).1 hc
      simp [blk, boundaryInsertions, vertexSwap, dif_neg hne]
    have hbulk : ((List.finRange k).flatMap fun w =>
        (Sum.inl (Sum.inl w) : GraphSlot V G τ (pairList G pre post inA u v b a q α)) ::
          (bulkInsertions V G τ (pairList G pre post inA u v b a q α) w).map Sum.inr).map
            R.slotMap.symm = bulk := by
      simp only [List.map_flatMap, bulk, List.map_cons, bulkInsertions, List.map_map]
      exact List.flatMap_congr fun v _ => congrArg₂ List.cons (R.slotMap.symm_apply_eq.2 rfl)
        (List.map_congr_left fun p _ => R.slotMap.symm_apply_eq.2 rfl)
    unfold actionSlots
    rw [List.map_append, hbulk, hfin, List.flatMap_map, List.map_flatMap, hCD, List.flatMap_append,
      List.flatMap_cons, List.flatMap_congr (g := blk) (fun c hc => hblk' c (by simp [hc])),
      List.flatMap_congr (g := blk) (fun c hc => hblk' c (by simp [hc])), hblk c₀,
      finRange_eq_append_pair u.length hlen]
    have hfix : ∀ p ∈ I.take u.length ++ I.drop (u.length + 2),
        vertexSwap pre post inA u v a b q α c₀ p = p := by
      intro p hp
      simp only [vertexSwap, dif_pos hsv]
      have hpn := List.nodup_finRange (blockAt G (pairList G pre post inA u v a b q α) c₀).2.length
      rw [finRange_eq_append_pair u.length hlen] at hpn
      refine Equiv.swap_apply_of_ne_of_ne ?_ ?_ <;> rintro rfl <;>
        simp [List.nodup_append, List.nodup_cons, I] at hp hpn <;> grind
    have h01 : vertexSwap pre post inA u v a b q α c₀ ⟨u.length, by omega⟩ =
        ⟨u.length + 1, hlen⟩ := by
      simp [vertexSwap, dif_pos hsv]
    have h10 : vertexSwap pre post inA u v a b q α c₀ ⟨u.length + 1, hlen⟩ =
        ⟨u.length, by omega⟩ := by
      simp [vertexSwap, dif_pos hsv]
    simp only [List.map_append, List.map_cons, h01, h10, List.append_assoc, List.cons_append,
      h₀_def, h₁_def]
    rw [List.map_congr_left (l := I.take u.length)
        (g := fun p => Sum.inr (Sum.inr ⟨c₀, p⟩)) fun p hp => by
          rw [hfix p (List.mem_append_left _ hp)],
      List.map_congr_left (l := I.drop (u.length + 2))
        (g := fun p => Sum.inr (Sum.inr ⟨c₀, p⟩)) fun p hp => by
          rw [hfix p (List.mem_append_right _ hp)]]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The sign of exchanging two letters.** -/
theorem letterSwap_sign
    {P : HalfEdge V G τ (pairList G pre post inA u v a b q α) →
      HalfEdge V G τ (pairList G pre post inA u v a b q α) ⊕
        Fin (pairList G pre post inA u v a b q α).length}
    (hP : IsGraph V G τ (pairList G pre post inA u v a b q α) P) :
    (letterSwap τ pre post inA u v a b q α).sign P =
      ((if inA then (n : ℤ) - 1 else 1) * (if inA then (n : ℤ) - 1 else 1)).negOnePow := by
  obtain ⟨A, B, h₀, h₁, hne, hd₀, hd₁, hA, hA'⟩ :=
    actionSlots_letterSwap τ pre post inA u v a b q α
  set R := letterSwap τ pre post inA u v a b q α
  have hdeg : ∀ s : GraphSlot V G τ (pairList G pre post inA u v b a q α), slotItemDegree s =
      slotItemDegree (R.slotMap.symm s) := by
    intro s
    obtain ⟨s, rfl⟩ := R.slotMap.surjective s
    rw [Equiv.symm_apply_apply]
    rcases s with (v | c) | h
    · rfl
    · show compositeDegree n (blockAt G (pairList G pre post inA u v b a q α) (Fin.cast
        R.count_eq.symm c)).1
          (blockAt G (pairList G pre post inA u v b a q α) (Fin.cast R.count_eq.symm c)).2.length =
              compositeDegree n _ _
      rw [R.inA_eq, R.wordLength_eq]
    · show fieldDegree n _ = fieldDegree n _
      rw [R.field_eq]
  have hk : slotKey (HalfEdge.rank P) (Sum.inr h₀) ≠ slotKey (HalfEdge.rank P) (Sum.inr h₁) := by
    intro he
    have hnd : ((actionSlots V G τ (pairList G pre post inA u v a b q α)).map (slotKey
        (HalfEdge.rank P))).Nodup :=
      ((flatMap_slotBlock_perm hP).map _).nodup_iff.1
        (List.pairwise_map.2 ((pairwise_slotKey_rank hP).imp ne_of_lt))
    rw [hA] at hnd
    simp [List.nodup_append, he] at hnd
  have hmap : keyed slotItemDegree (slotKey (HalfEdge.rank P) ∘ R.slotMap.symm)
      (actionSlots V G τ (pairList G pre post inA u v b a q α)) = keyed slotItemDegree (slotKey
          (HalfEdge.rank P))
        ((actionSlots V G τ (pairList G pre post inA u v b a q α)).map R.slotMap.symm) := by
    simp only [keyed, List.map_map]
    exact List.map_congr_left fun s _ => Prod.ext (hdeg s) rfl
  rw [Relettering.sign, hmap, hA', hA]
  simp only [keyed, List.map_append, List.map_cons]
  rw [sortingSign_swap_adjacent _ _ (by exact hk.symm), mul_assoc, Int.units_mul_self, mul_one,
    show slotItemDegree (Sum.inr h₁ : GraphSlot V G τ (pairList G pre post inA u v a b q α)) =
        fieldDegree n h₁.field from rfl,
    show slotItemDegree (Sum.inr h₀ : GraphSlot V G τ (pairList G pre post inA u v a b q α)) =
        fieldDegree n h₀.field from rfl,
    hd₀, hd₁]

variable [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]
  (oM : Manifold.Orientation (𝓡∂ (n + 1)) M) (oN : Manifold.Orientation (𝓡 n) N)

omit τ in
open Classical in
/-- **The state on a list with two letters exchanged.** -/
theorem feynmanState_letterSwap (hdeg : ∀ r, G.deg r ≤ n + 1) :
    feynmanState V G oM oN (pairList G pre post inA u v b a q α) =
      koszulSign StateRing (if inA then (n : ℤ) - 1 else 1) (if inA then (n : ℤ) - 1 else 1) *
        feynmanState V G oM oN (pairList G pre post inA u v a b q α) := by
  ext1 K
  set d : ℤ := if inA then (n : ℤ) - 1 else 1
  have hcoe : ∀ (z : ℤ) (F : StateRing), PowerSeries.coeff K ((z : StateRing) * F) =
      (z : LaurentPolynomial ℂ) * PowerSeries.coeff K F := fun z F => by
    rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]
  rw [koszulSign, hcoe]
  simp only [feynmanState, PowerSeries.coeff_mk]
  rw [mul_smul_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun τ _ => ?_
  set R := letterSwap τ pre post inA u v a b q α
  rw [Finset.mul_sum]
  refine (Finset.sum_equiv R.graphMap (fun P => by simp [R.isGraph_graphMap]) fun P hP => ?_).symm
  have hP := (Finset.mem_filter.1 hP).2
  rw [R.graphWeight_graphMap hP hdeg oM oN, letterSwap_sign τ pre post inA u v a b q α hP]
  simp [signValue, d]

end BVBFV
