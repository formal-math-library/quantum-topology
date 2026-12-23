/-
The boundary of the generator at one circle.
-/
import Canon.Lemmas.ChainFactorization.AnnulusFreeness.BlockCell
import Canon.Lemmas.ChainFactorization.ClosedSector.AnnulusBoundary

/-!
# The boundary of the generator of a cyclic word

The boundary of the generator of a word at one circle is the signed sum, over the indices of the
cyclic bar differential, of a block disc followed by the generator of the shorter word.

* `ChainFactorization.CellList.blockTerm`: the composite of one block.
* `ChainFactorization.CellList.chainClass_degeneration_genCell`: one block.
* `ChainFactorization.CellList.boundarySum_genCell_circle`: the boundary.
-/

universe w u

namespace ChainFactorization.CellList

variable (K : Type w) [CommRing K] {L : Type u} (d : ℤ)

/-- The word left when the block of `s` letters from position `i` leaves: its last letter stays. -/
abbrev blockWord (v : List L) (i s : ℕ) : List L := v.take i ++ v.drop (i + s - 1)

/-- The intervals of the word `u`, rotated by `j`. -/
abbrev blockSlots (u : List L) (j : ℕ) : List (Fin (circleTarget u).numOpen) :=
  (List.finRange (circleTarget u).numOpen).rotate (u.length - j)

/-- The disc of the block of `s` letters from position `i` of the word rotated by `j`, beside
strips at the other letters. -/
def blockDisc (u : List L) (s i j : ℕ)
    (h : i < (blockWord (u.rotate (u.length - j)) i s).length) :
    CellList (circleTarget u) (circleTarget (blockWord (u.rotate (u.length - j)) i s)) :=
  blockCell (circleSlot _ ⟨i, h⟩) (((blockSlots u j).drop i).take s)
    (((blockSlots u j).take i ++ (blockSlots u j).drop (i + s)).zip
      ((List.finRange (circleTarget (blockWord (u.rotate (u.length - j)) i s)).numOpen).filter
        fun o => decide (o ≠ circleSlot _ ⟨i, h⟩)))

/-- That disc followed by the generator of the shorter word. -/
noncomputable def blockTerm (u : List L) (s i j : ℕ) :
    SurfaceChains K d (circleTarget u) (circleBoundary L) :=
  if h : i < (blockWord (u.rotate (u.length - j)) i s).length then
    glueSum K d (blockDisc u s i j h) (genCell (circleWord _))
  else 0

/-- A cut of a word is listed among its cuts. -/
theorem mem_cuts_append {E : Type*} (P B R : List E) : (P, B, R) ∈ cuts (P ++ B ++ R) := by
  refine List.mem_flatMap.2 ⟨P.length, List.mem_range.2 (by simp),
    List.mem_map.2 ⟨B.length, List.mem_range.2 (by simp; omega), ?_⟩⟩
  simp [List.append_assoc, List.drop_append]

open ClosedSector in
/-- Each index of the cyclic bar differential gives a degeneration of the annulus. -/
theorem exists_mem_splitTerms {W CI OI OO : Type} (c : W) (x : List (ℕ × Option L)) {s i j : ℕ}
    (hs : 2 ≤ s) (hi : i + s ≤ x.length) (hj : j < x.length)
    (hc : CyclicBar.collapse i s j = 0) :
    ∃ e : ℤ, (e, degeneration c (x.rotate (x.length - j)) i s) ∈
      (CellItem.annulus c x : CellItem L W CI OI OO).splitTerms d := by
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · have hjs : j < s := by simp only [CyclicBar.collapse] at hc; split_ifs at hc <;> omega
    obtain ⟨P, M, R, rfl, hP, hR, hPne⟩ : ∃ P M R, x = P ++ M ++ R ∧ P.length = s - j ∧
        R.length = j ∧ P ≠ [] := by
      refine ⟨x.take (s - j), (x.drop (s - j)).take (x.length - s), x.drop (x.length - j),
        ?_, by simp; omega, by simp; omega, ?_⟩
      · conv_lhs => rw [← List.take_append_drop (x.length - j) x]
        rw [show x.length - j = s - j + (x.length - s) by omega, List.take_add]
      · simp only [ne_eq, List.take_eq_nil_iff]
        rintro (h | h)
        · omega
        · simp [h] at hj
    refine ⟨(P.length : ℤ) * (M.length + R.length + 1) + R.length, List.mem_append_right _
      (List.mem_filterMap.2 ⟨(P, M, R), mem_cuts_append P M R, ?_⟩)⟩
    have hrot : (P ++ M ++ R).rotate ((P ++ M ++ R).length - j) = R ++ P ++ M := by
      rw [show (P ++ M ++ R).length - j = (P ++ M).length by simp; omega,
        List.rotate_append_length_eq, List.append_assoc]
    have hRP : (R ++ P).length = s := by simp; omega
    have hP₂ : P ≠ [] ∧ 2 ≤ P.length + R.length := ⟨hPne, by omega⟩
    simp only [if_pos hP₂, degeneration,
      stayWord, leaveWord, hrot, List.take_zero, List.drop_zero, List.nil_append, if_true,
      Nat.zero_add, ← hRP, List.take_left, List.drop_left, CellItem.lastBrane_append hPne]
    rw [List.append_assoc R P M, CellItem.lastBrane_append (u := R) (v := P ++ M) (by simp [hPne])]
  · have hj0 : j = 0 := by simp only [CyclicBar.collapse] at hc; split_ifs at hc <;> omega
    subst hj0
    refine ⟨((x.take i).length : ℤ) +
        ((x.drop i).take s).length * ((x.drop (i + s)).length + 1),
      List.mem_append_left _ (List.mem_filterMap.2
        ⟨(x.take i, (x.drop i).take s, x.drop (i + s)), ?_, ?_⟩)⟩
    · have h := mem_cuts_append (x.take i) ((x.drop i).take s) (x.drop (i + s))
      rwa [← List.take_add, List.take_append_drop] at h
    · have h₁ : x.take i ≠ [] ∧ 2 ≤ ((x.drop i).take s).length := by
        refine ⟨fun h => ?_, by simp; omega⟩
        have := congrArg List.length h
        simp only [List.length_take, List.length_nil] at this
        omega
      simp only [if_pos h₁, degeneration, stayWord, leaveWord, CellItem.splitWord, Nat.sub_zero,
        List.rotate_length, if_neg (show i ≠ 0 by omega)]

variable {α β : OpenClosedBoundary L}

/-- Boundary items have no degenerations. -/
theorem splitList_map_openIn {ι : Type*} (f : ι → Fin α.numOpen) (g : ι → ℕ) (S : List ι) :
    splitList d (S.map fun k =>
      (CellItem.openIn (f k) (g k) :
        CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen))) =
      [] := by
  induction S with
  | nil => rfl
  | cons a S ih => simp [splitList, CellItem.splitTerms, ih]

/-- The generator of a word at one circle, with its slots moved up by two. -/
theorem map_mapSlots_genCell_circle (u : List L) :
    (genCell (circleWord u)).map (CellItem.mapSlots (· + 2)) =
      CellItem.annulus 0 ((List.finRange (circleTarget u).numOpen).map fun o : Fin _ =>
        (o.val + 2, some ((circleTarget u).tgt o))) ::
      (List.finRange (circleTarget u).numOpen).map fun o => .openIn o (o.val + 2) := by
  rw [finRange_circleTarget]
  simp [genCell, genAnnuli, genStrips, CellItem.mapSlots, circleSlot, Function.comp_def,
    show List.finRange 1 = [0] from rfl]

open ClosedSector in
/-- **One block**: its disc is a surface, and the degeneration is that disc followed by the
generator of the shorter word. -/
theorem chainClass_degeneration_genCell (u : List L) {s i j : ℕ} (hs : 2 ≤ s)
    (hi : i + s ≤ u.length) (hj : j < u.length) (hc : CyclicBar.collapse i s j = 0)
    (hlen : i < (blockWord (u.rotate (u.length - j)) i s).length) :
    (blockDisc u s i j hlen).IsNodal ∧
      chainClass K d ((degeneration (0 : Fin 1) (((List.finRange (circleTarget u).numOpen).map
          fun o : Fin _ => (o.val + 2, some ((circleTarget u).tgt o))).rotate
            (u.length - j)) i s : CellList (circleTarget u) (circleBoundary L)) ++
          (List.finRange (circleTarget u).numOpen).map fun o => .openIn o (o.val + 2)) =
        glueSum K d (blockDisc u s i j hlen) (genCell (circleWord _)) := by
  set α := circleTarget u with hα
  set ins : CellList α (circleBoundary L) :=
    (List.finRange α.numOpen).map fun o => .openIn o (o.val + 2) with hins
  set x : List (ℕ × Option L) :=
    (List.finRange α.numOpen).map fun o : Fin _ => (o.val + 2, some (α.tgt o)) with hx
  have hxlen : x.length = u.length := by simp [hx, hα]
  -- the degeneration is a term of the boundary, hence a surface
  have hsurf : CellList.IsNodal ((degeneration (0 : Fin 1) (x.rotate (u.length - j)) i s :
      CellList α (circleBoundary L)) ++ ins) := by
    have hne : ∀ c, circleWord u c ≠ [] := fun _ => List.ne_nil_of_length_pos
      (show 0 < u.length by omega)
    obtain ⟨e, he⟩ := exists_mem_splitTerms (CI := Fin α.numClosed) (OI := Fin α.numOpen)
      (OO := Fin (circleBoundary L).numOpen) d (0 : Fin 1) x hs (hxlen.symm ▸ hi)
      (hxlen.symm ▸ hj) hc
    rw [hxlen] at he
    refine (isNodal_boundaryTerms d (isNodal_genCell (circleWord u) hne)
      (t := (e, _)) ?_).1
    rw [boundaryTerms, map_mapSlots_genCell_circle, splitList]
    exact List.mem_append_left _ (List.mem_map.2 ⟨_, he, rfl⟩)
  set R := blockSlots u j with hR
  set G : Fin α.numOpen → ℕ × Option L := fun o => (o.val + 2, some (α.tgt o)) with hG
  have hrot : x.rotate (u.length - j) = R.map G := by rw [hR, List.map_rotate]
  have hRlen : R.length = u.length := by simp [hR]
  have hRt : R.map α.tgt = u.rotate (u.length - j) := by
    rw [hR, blockSlots, List.map_rotate]
    refine congrArg (List.rotate · _) ?_
    have e := congrArg (List.map α.tgt) (finRange_circleTarget u)
    rw [List.map_map] at e
    refine e.trans (List.ext_getElem (by simp) fun k h _ => ?_)
    simp only [List.getElem_map, Function.comp_apply, List.getElem_finRange]
    change Sum.elim _ _ ((cutSlot _ (circleWord u)).symm (circleSlot u _)) = _
    simp [circleSlot]
  obtain ⟨B', b₀, hB⟩ : ∃ B' b₀, (R.drop i).take s = B' ++ [b₀] :=
    (List.eq_nil_or_concat _).resolve_left (List.ne_nil_of_length_pos (by simp [hRlen]; omega))
      |>.imp fun B' ⟨b₀, h⟩ => ⟨b₀, h.trans (List.concat_eq_append ..)⟩
  have hstay : stayWord (R.map G) i s =
      (R.take i).map G ++ (0, some (α.tgt b₀)) :: (R.drop (i + s)).map G := by
    simp [stayWord, ← List.map_drop, ← List.map_take, hB, lastBrane, hG]
  have hword : blockWord (u.rotate (u.length - j)) i s =
      (R.take i).map α.tgt ++ α.tgt b₀ :: (R.drop (i + s)).map α.tgt := by
    have hd : R.drop (i + s - 1) = b₀ :: R.drop (i + s) := by
      have hB' : B'.length = s - 1 := by
        have := congrArg List.length hB
        simp at this
        omega
      have hsplit : R.drop i = B' ++ (b₀ :: R.drop (i + s)) := by
        conv_lhs => rw [← List.take_append_drop s (R.drop i), hB, List.drop_drop]
        simp
      have := congrArg (List.drop (s - 1)) hsplit
      rwa [List.drop_drop, ← hB', List.drop_left, hB',
        show i + (s - 1) = i + s - 1 by omega] at this
    rw [← hRt, blockWord, ← List.map_take, ← List.map_drop, hd, List.map_cons]
  have hperm : (R.take i ++ (R.drop i).take s ++ R.drop (i + s)).Perm
      (List.finRange α.numOpen) := by
    rw [← List.take_add, List.take_append_drop]
    exact List.rotate_perm _ _
  have hdeg : (degeneration (0 : Fin 1) (x.rotate (u.length - j)) i s :
      CellList α (circleBoundary L)) ++ ins =
      [.annulus 0 ((R.take i).map G ++ (0, some (α.tgt b₀)) :: (R.drop (i + s)).map G),
        .disc (((R.drop i).take s).map G ++
          [(1, lastBrane (if i = 0 then R.map G else (R.map G).take i))]), .edge 0 1] ++ ins := by
    rw [hrot, degeneration, hstay, leaveWord]
    simp only [List.map_take, List.map_drop]
  rw [hdeg] at hsurf ⊢
  exact (chainClass_block_leaves (K := K) (d := d) rfl (R.take i) ((R.drop i).take s)
    (R.drop (i + s)) hperm _ _ _ hword (circleSlot _ ⟨i, hlen⟩)
    (by simp [val_circleSlot, hRlen]; omega) hsurf)

open ClosedSector in
/-- **The boundary of the generator of a word at one circle.** -/
theorem boundarySum_genCell_circle (u : List L) :
    boundarySum K d (genCell (circleWord u)) =
      ∑ s ∈ Finset.Icc 2 u.length,
        ∑ p ∈ (Finset.range (u.length + 1) ×ˢ Finset.range u.length).filter
          (fun p => p.1 + s ≤ u.length ∧ CyclicBar.collapse p.1 s p.2 = 0),
          (((blockExponent u.length s p.1 p.2).negOnePow : ℤ) : K) •
            blockTerm K d u s p.1 p.2 := by
  set α := circleTarget u with hα
  set ins : CellList α (circleBoundary L) :=
    (List.finRange α.numOpen).map fun o => .openIn o (o.val + 2) with hins
  set x : List (ℕ × Option L) :=
    (List.finRange α.numOpen).map fun o : Fin _ => (o.val + 2, some (α.tgt o)) with hx
  have hxlen : x.length = u.length := by simp [hx, hα]
  have hb : boundarySum K d (genCell (circleWord u)) =
      signedSum K (fun t => chainClass K d (t ++ ins))
        ((CellItem.annulus (0 : Fin 1) x : CellItem L _ _ _ _).splitTerms d) := by
    rw [boundarySum, boundaryTerms, map_mapSlots_genCell_circle, splitList,
      splitList_map_openIn, List.map_nil, List.append_nil]
    simp only [signedSum, List.map_map, Function.comp_def]
    rfl
  rw [hb, signedSum_splitTerms_annulus (K := K), hxlen]
  refine Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨i, j⟩ := p
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hs hp
  obtain ⟨⟨-, hj⟩, hi, hc⟩ := hp
  have hlen : i < (blockWord (u.rotate (u.length - j)) i s).length := by simp; omega
  rw [blockTerm, dif_pos hlen]
  exact congrArg (_ • ·) (chainClass_degeneration_genCell K d u hs.1 hi hj hc hlen).2

end ChainFactorization.CellList
