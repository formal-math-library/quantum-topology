/-
The designed grid of the oriented smoothing with a set of blocks deleted.
-/
import Canon.Lemmas.Dowlin.MergeBlocks
import Canon.Lemmas.Dowlin.MergePotential

/-!
# Deleting blocks of the designed grid

Deleting some blocks of the designed grid with the marks of the oriented smoothing, one after the
other, multiplies the weights of merged cells and gives the centres the weight `-2`.  The lines
away from the deleted blocks keep their products, those merged at a block become `-2` times the
two variables outside it, and the potential and the products of the defects and totals of the
deleted blocks add up to zero (`Grid.BraidGrid.IsMergedVertex`).

## Main declarations

* `Grid.BraidGrid.defectForm`, `Grid.BraidGrid.totalForm`, `Grid.BraidGrid.vertexPairs`: the pairs
  of deleted blocks.
* `Grid.BraidGrid.IsMergedVertex`, `Grid.BraidGrid.isMergedVertex_nil`,
  `Grid.BraidGrid.IsMergedVertex.delete`.
-/

open Finset Function MvPolynomial Dowlin

namespace Grid

namespace BraidGrid

variable {m : ℕ} (w : List (Fin (m - 1) × Bool))

/-- The first scalar split off by a deleted block: its defect. -/
noncomputable def defectForm (t : Fin w.length) : MvPolynomial (Fin (size w)) ℚ :=
  MvPolynomial.X (colIdx w (.step t (hi w t))) + MvPolynomial.X (colIdx w (.step t (lo w t))) -
    MvPolynomial.X (colW w t) - MvPolynomial.X (colE w t)

/-- The second scalar split off by a deleted block: its total. -/
noncomputable def totalForm (t : Fin w.length) : MvPolynomial (Fin (size w)) ℚ :=
  MvPolynomial.X (colIdx w (.step t (hi w t))) + MvPolynomial.X (colIdx w (.step t (lo w t))) +
    MvPolynomial.X (colW w t) + MvPolynomial.X (colE w t)

/-- The defect of a block is the first scalar of its pair. -/
theorem blockDefect_blockGrid (hm : 0 < m) (t : Fin w.length) :
    (blockGrid w ℚ hm).blockDefect t = defectForm w t := by
  rw [BlockGrid.blockDefect, upperRow_blockGrid, lowerRow_blockGrid, leftCol_blockGrid,
    rightCol_blockGrid, defectForm]

/-- The total of a block is the second scalar of its pair. -/
theorem blockTotal_blockGrid (hm : 0 < m) (t : Fin w.length) :
    (blockGrid w ℚ hm).blockTotal t = totalForm w t := by
  rw [BlockGrid.blockTotal, upperRow_blockGrid, lowerRow_blockGrid, leftCol_blockGrid,
    rightCol_blockGrid, totalForm]

/-- The pairs of the blocks of a list. -/
noncomputable def vertexPairs (ts : List (Fin w.length)) :
    List (MvPolynomial (Fin (size w)) ℚ × MvPolynomial (Fin (size w)) ℚ × ℤ) :=
  ts.map fun t => (defectForm w t, totalForm w t, 1)

/-- The two marked cells in a row of an oriented block. -/
theorem markWeight_mul_row (t : Fin w.length) (u : Bool) :
    (diagram w (oriented w)).markWeight ℚ (colW w t, rowIdx w (.block t u)) *
        (diagram w (oriented w)).markWeight ℚ (colE w t, rowIdx w (.block t u)) =
      MvPolynomial.X (colIdx w (.exit t (!(sgn w t ^^ u)))) +
        MvPolynomial.X (colIdx w (.step t (side w t u))) := by
  simp only [colW, colE, markWeight_block]
  cases sgn w t <;> cases u <;> simp

/-- The two marked cells in a column of an oriented block. -/
theorem markWeight_mul_col (t : Fin w.length) (e : Bool) :
    (diagram w (oriented w)).markWeight ℚ (colIdx w (.exit t e), rowS w t) *
        (diagram w (oriented w)).markWeight ℚ (colIdx w (.exit t e), rowN w t) =
      MvPolynomial.X (colIdx w (.exit t e)) +
        MvPolynomial.X (colIdx w (.step t (side w t (!(sgn w t ^^ e))))) := by
  simp only [rowS, rowN, markWeight_block]
  cases sgn w t <;> cases e <;> simp

/-- The product of the weights in a row of an oriented block. -/
theorem prod_markWeight_block_row (t : Fin w.length) (u : Bool) :
    ∏ x, (diagram w (oriented w)).markWeight ℚ (x, rowIdx w (.block t u)) =
      MvPolynomial.X (colIdx w (.step t (side w t u))) *
        ((diagram w (oriented w)).markWeight ℚ (colW w t, rowIdx w (.block t u)) *
          (diagram w (oriented w)).markWeight ℚ (colE w t, rowIdx w (.block t u))) := by
  have hO : (diagram w (oriented w)).O (colIdx w (.step t (side w t u))) = rowIdx w (.block t u) :=
    ((Equiv.symm_apply_eq _).1 (symm_O_block w (oriented w) t u)).symm
  have hX : (diagram w (oriented w)).X.symm (rowIdx w (.block t u)) =
      colIdx w (.exit t (!(sgn w t ^^ u))) := by
    rw [Equiv.symm_apply_eq, diagram_X]
    simp [rowX, oriented]
  rw [markWeight_mul_row, ← hO, Diagram.prod_markWeight_row, hO, hX]

/-- The product of the weights in a column of an oriented block. -/
theorem prod_markWeight_block_col (t : Fin w.length) (e : Bool) :
    ∏ y, (diagram w (oriented w)).markWeight ℚ (colIdx w (.exit t e), y) =
      MvPolynomial.X (colIdx w (.exit t e)) *
        ((diagram w (oriented w)).markWeight ℚ (colIdx w (.exit t e), rowS w t) *
          (diagram w (oriented w)).markWeight ℚ (colIdx w (.exit t e), rowN w t)) := by
  rw [markWeight_mul_col, Diagram.prod_markWeight_col, diagram_X]
  congr 2
  rw [show rowX w (oriented w) (.exit t e) = .block t (!(sgn w t ^^ e)) by simp [rowX, oriented],
    symm_O_block]

/-- The lines of an oriented block give the product of its pair when it is deleted. -/
theorem sum_prod_markWeight_block (t : Fin w.length) :
    ∏ x, (diagram w (oriented w)).markWeight ℚ (x, rowS w t) +
        ∏ x, (diagram w (oriented w)).markWeight ℚ (x, rowN w t) -
        ∏ y, (diagram w (oriented w)).markWeight ℚ (colW w t, y) -
        ∏ y, (diagram w (oriented w)).markWeight ℚ (colE w t, y) +
        2 * (MvPolynomial.X (colIdx w (.step t (lo w t))) *
            MvPolynomial.X (colIdx w (.step t (hi w t))) -
          MvPolynomial.X (colW w t) * MvPolynomial.X (colE w t)) =
      defectForm w t * totalForm w t := by
  simp only [rowS, rowN, colW, colE, defectForm, totalForm]
  rw [prod_markWeight_block_row, prod_markWeight_block_row, prod_markWeight_block_col,
    prod_markWeight_block_col, markWeight_mul_row, markWeight_mul_row, markWeight_mul_col,
    markWeight_mul_col]
  cases sgn w t <;>
    simp only [side, Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, if_false, if_true] <;>
    ring

/-- The designed grid of the oriented smoothing with the blocks of `ts` deleted: weights and
degrees of a smaller grid and the lines into which those of the designed grid are merged. -/
structure IsMergedVertex (ts : List (Fin w.length)) {n : ℕ}
    (W : Fin n × Fin n → MvPolynomial (Fin (size w)) ℚ) (d : Fin n × Fin n → ℕ)
    (col row : Fin (size w) → Fin n) : Prop where
  /-- The degrees are crossingless. -/
  crossingless : IsCrossingless d
  /-- The weights have the degrees of their cells. -/
  isHomogeneous : ∀ p, (W p).IsHomogeneous (d p)
  /-- The weights of degree zero are units. -/
  isUnit : ∀ p, d p = 0 → IsUnit (W p)
  /-- Every deleted block takes one row and one column. -/
  add_length : n + ts.length = size w
  /-- No block is deleted twice. -/
  nodup : ts.Nodup
  /-- Every column comes from one of the designed grid. -/
  col_surjective : Surjective col
  /-- Every row comes from one of the designed grid. -/
  row_surjective : Surjective row
  /-- Columns away from the deleted blocks are not merged. -/
  col_inj : ∀ x x', (∀ t ∈ ts, x ∉ pointCols (blockPoint w t)) → col x' = col x → x' = x
  /-- Rows away from the deleted blocks are not merged. -/
  row_inj : ∀ y y', (∀ t ∈ ts, y ∉ pointRows (blockPoint w t)) → row y' = row y → y' = y
  /-- The other blocks turn. -/
  turn : ∀ t, t ∉ ts →
    IsTurn d (col (colW w t)) (col (colE w t)) (row (rowS w t)) (row (rowN w t))
  /-- Cells away from the deleted blocks keep their weights. -/
  weight_eq : ∀ x y, (∀ t ∈ ts, x ∉ pointCols (blockPoint w t)) →
    (∀ t ∈ ts, y ∉ pointRows (blockPoint w t)) →
    W (col x, row y) = (diagram w (oriented w)).markWeight ℚ (x, y)
  /-- Rows away from the deleted blocks keep their products. -/
  row_prod : ∀ y, (∀ t ∈ ts, y ∉ pointRows (blockPoint w t)) →
    ∏ x, W (x, row y) = ∏ x, (diagram w (oriented w)).markWeight ℚ (x, y)
  /-- Columns away from the deleted blocks keep their products. -/
  col_prod : ∀ x, (∀ t ∈ ts, x ∉ pointCols (blockPoint w t)) →
    ∏ y, W (col x, y) = ∏ y, (diagram w (oriented w)).markWeight ℚ (x, y)
  /-- The row merged from those of a deleted block. -/
  row_prod_deleted : ∀ t ∈ ts, ∀ u, ∏ x, W (x, row (rowIdx w (.block t u))) =
    -2 * (MvPolynomial.X (colIdx w (.step t (lo w t))) *
      MvPolynomial.X (colIdx w (.step t (hi w t))))
  /-- The column merged from those of a deleted block. -/
  col_prod_deleted : ∀ t ∈ ts, ∀ e, ∏ y, W (col (colIdx w (.exit t e)), y) =
    -2 * (MvPolynomial.X (colW w t) * MvPolynomial.X (colE w t))
  /-- The potential and the products of the pairs add up to zero. -/
  potential_add : potential W + ((vertexPairs w ts).map fun p => p.1 * p.2.1).sum = 0

/-- **Nothing deleted**: the marks of the oriented smoothing. -/
theorem isMergedVertex_nil : IsMergedVertex w [] ((diagram w (oriented w)).markWeight ℚ)
    (diagram w (oriented w)).markDegree id id where
  crossingless := isCrossingless_markDegree w
  isHomogeneous p := by
    simpa [Diagram.markDegree, eq_comm] using
      Diagram.isHomogeneous_markWeight (k := ℚ) (diagram w (oriented w)) p
  isUnit p hp := by
    simp only [Diagram.markDegree, add_eq_zero, ite_eq_right_iff, one_ne_zero, imp_false] at hp
    rw [Diagram.markWeight_of_ne _ (Ne.symm hp.1) (Ne.symm hp.2)]
    exact isUnit_one
  add_length := rfl
  nodup := List.nodup_nil
  col_surjective := surjective_id
  row_surjective := surjective_id
  col_inj _ _ _ h := h
  row_inj _ _ _ h := h
  turn t _ := isTurn_markDegree w _ t
  weight_eq _ _ _ _ := rfl
  row_prod _ _ := rfl
  col_prod _ _ := rfl
  row_prod_deleted := by simp
  col_prod_deleted := by simp
  potential_add := by simp [vertexPairs, Diagram.potential_markWeight]

variable {w}

/-- A row of one block lies at no other block. -/
theorem rowIdx_block_notMem_of_notMem {ts : List (Fin w.length)} {t : Fin w.length} (ht : t ∉ ts)
    (u : Bool) : ∀ t' ∈ ts, rowIdx w (.block t u) ∉ pointRows (blockPoint w t') :=
  fun _ ht' h =>
  disjoint_left.1 (disjoint_pointRows_blockPoint w fun e => ht (by rw [← e]; exact ht')) h
    ((mem_pointRows_blockPoint w).2 ⟨u, rfl⟩)

/-- A column of one block lies at no other block. -/
theorem colIdx_exit_notMem_of_notMem {ts : List (Fin w.length)} {t : Fin w.length} (ht : t ∉ ts)
    (e : Bool) : ∀ t' ∈ ts, colIdx w (.exit t e) ∉ pointCols (blockPoint w t') :=
  fun _ ht' h =>
  disjoint_left.1 (disjoint_pointCols_blockPoint w fun e => ht (by rw [← e]; exact ht')) h
    ((mem_pointCols_blockPoint w).2 ⟨e, rfl⟩)

namespace IsMergedVertex

section Delete

variable {ts : List (Fin w.length)} {n : ℕ}
  {W : Fin (n + 1) × Fin (n + 1) → MvPolynomial (Fin (size w)) ℚ}
  {d : Fin (n + 1) × Fin (n + 1) → ℕ} {col row : Fin (size w) → Fin (n + 1)}
  (h : IsMergedVertex w ts W d col row) {t : Fin w.length} (ht : t ∉ ts) {a b : Fin n}
  (ha : col (colE w t) = a.succ) (hb : row (rowN w t) = b.succ)

include h ht ha hb

/-- The four lines of the block to be deleted. -/
theorem lines_eq : col (colW w t) = a.castSucc ∧ row (rowS w t) = b.castSucc := by
  have h1 := (h.turn t ht).west
  have h2 := (h.turn t ht).south
  rw [ha] at h1
  rw [hb] at h2
  simp only [Fin.val_succ, Nat.add_right_cancel_iff] at h1 h2
  exact ⟨Fin.ext h1, Fin.ext h2⟩

/-- The rows of the designed grid over the merged ones are those of the block. -/
theorem row_away {y : Fin (size w)} (hy : y ∉ pointRows (blockPoint w t)) :
    row y ≠ b.castSucc ∧ row y ≠ b.succ := by
  obtain ⟨-, hS⟩ := h.lines_eq ht ha hb
  constructor <;> intro e
  · exact hy (h.row_inj _ y (rowIdx_block_notMem_of_notMem ht false) (e.trans hS.symm) ▸
      (mem_pointRows_blockPoint w).2 ⟨false, rfl⟩)
  · exact hy (h.row_inj _ y (rowIdx_block_notMem_of_notMem ht true) (e.trans hb.symm) ▸
      (mem_pointRows_blockPoint w).2 ⟨true, rfl⟩)

/-- The columns of the designed grid over the merged ones are those of the block. -/
theorem col_away {x : Fin (size w)} (hx : x ∉ pointCols (blockPoint w t)) :
    col x ≠ a.castSucc ∧ col x ≠ a.succ := by
  obtain ⟨hW, -⟩ := h.lines_eq ht ha hb
  constructor <;> intro e
  · exact hx (h.col_inj _ x (colIdx_exit_notMem_of_notMem ht false) (e.trans hW.symm) ▸
      (mem_pointCols_blockPoint w).2 ⟨false, rfl⟩)
  · exact hx (h.col_inj _ x (colIdx_exit_notMem_of_notMem ht true) (e.trans ha.symm) ▸
      (mem_pointCols_blockPoint w).2 ⟨true, rfl⟩)

/-- The row of a block outside it. -/
theorem rowProd_block (u : Bool) :
    rowProd (a.succ, b.succ) W (row (rowIdx w (.block t u))) =
      MvPolynomial.X (colIdx w (.step t (side w t u))) := by
  obtain ⟨hW, hS⟩ := h.lines_eq ht ha hb
  have hu : row (rowIdx w (.block t u)) = b.castSucc ∨ row (rowIdx w (.block t u)) = b.succ := by
    cases u <;> [exact Or.inl hS; exact Or.inr hb]
  have key := rowProd_mul_block (a := a) W hu
  have eW := h.weight_eq (colW w t) (rowIdx w (.block t u))
    (colIdx_exit_notMem_of_notMem ht false) (rowIdx_block_notMem_of_notMem ht u)
  have eE := h.weight_eq (colE w t) (rowIdx w (.block t u))
    (colIdx_exit_notMem_of_notMem ht true) (rowIdx_block_notMem_of_notMem ht u)
  rw [hW] at eW
  rw [ha] at eE
  rw [h.row_prod _ (rowIdx_block_notMem_of_notMem ht u), prod_markWeight_block_row, eW, eE] at key
  refine mul_right_cancel₀ ?_ key
  exact mul_ne_zero (Diagram.markWeight_ne_zero _ _) (Diagram.markWeight_ne_zero _ _)

/-- The column of a block outside it. -/
theorem colProd_block (e : Bool) :
    colProd (a.succ, b.succ) W (col (colIdx w (.exit t e))) =
      MvPolynomial.X (colIdx w (.exit t e)) := by
  obtain ⟨hW, hS⟩ := h.lines_eq ht ha hb
  have he : col (colIdx w (.exit t e)) = a.castSucc ∨ col (colIdx w (.exit t e)) = a.succ := by
    cases e <;> [exact Or.inl hW; exact Or.inr ha]
  have key := colProd_mul_block (b := b) W he
  have eS := h.weight_eq (colIdx w (.exit t e)) (rowS w t)
    (colIdx_exit_notMem_of_notMem ht e) (rowIdx_block_notMem_of_notMem ht false)
  have eN := h.weight_eq (colIdx w (.exit t e)) (rowN w t)
    (colIdx_exit_notMem_of_notMem ht e) (rowIdx_block_notMem_of_notMem ht true)
  rw [hS] at eS
  rw [hb] at eN
  rw [h.col_prod _ (colIdx_exit_notMem_of_notMem ht e), prod_markWeight_block_col, eS, eN] at key
  refine mul_right_cancel₀ ?_ key
  exact mul_ne_zero (Diagram.markWeight_ne_zero _ _) (Diagram.markWeight_ne_zero _ _)

/-- The products of the four lines outside the block. -/
theorem rowProd_colProd_block : rowProd (a.succ, b.succ) W b.castSucc =
      MvPolynomial.X (colIdx w (.step t (lo w t))) ∧
    rowProd (a.succ, b.succ) W b.succ = MvPolynomial.X (colIdx w (.step t (hi w t))) ∧
    colProd (a.succ, b.succ) W a.castSucc = MvPolynomial.X (colW w t) ∧
    colProd (a.succ, b.succ) W a.succ = MvPolynomial.X (colE w t) := by
  obtain ⟨hW, hS⟩ := h.lines_eq ht ha hb
  have h1 := h.rowProd_block ht ha hb false
  have h2 := h.rowProd_block ht ha hb true
  have h3 := h.colProd_block ht ha hb false
  have h4 := h.colProd_block ht ha hb true
  rw [← rowS, hS, side, if_neg Bool.false_ne_true] at h1
  rw [← rowN, hb, side, if_pos rfl] at h2
  rw [← colW, hW] at h3
  rw [← colE, ha] at h4
  exact ⟨h1, h2, h3, h4⟩

/-- **Deleting one more block.** -/
theorem delete : IsMergedVertex w (t :: ts) (update (mergeWeight a b W) (a, b) (-2))
    (mergeDegree a b d) (a.predAbove ∘ col) (b.predAbove ∘ row) := by
  obtain ⟨hW, hS⟩ := h.lines_eq ht ha hb
  obtain ⟨pS, pN, pW, pE⟩ := h.rowProd_colProd_block ht ha hb
  have hturn : IsTurn d a.castSucc a.succ b.castSucc b.succ := by
    have := h.turn t ht
    rwa [hW, hS, ha, hb] at this
  have hcentre : mergeDegree a b d (a, b) = 0 := sum_eq_zero fun p hp => if_pos
    ⟨(predAbove_eq_self_iff a _).1 (congrArg Prod.fst (mem_filter.1 hp).2),
      (predAbove_eq_self_iff b _).1 (congrArg Prod.snd (mem_filter.1 hp).2)⟩
  have h2 : (-2 : MvPolynomial (Fin (size w)) ℚ) = MvPolynomial.C (-2) := by
    rw [map_neg, map_ofNat]
  refine
    { crossingless := h.crossingless.mergeDegree hturn
      isHomogeneous := fun q => ?_
      isUnit := fun q hq => ?_
      add_length := by have := h.add_length; rw [List.length_cons]; omega
      nodup := List.nodup_cons.2 ⟨ht, h.nodup⟩
      col_surjective := (Fin.predAbove_surjective a).comp h.col_surjective
      row_surjective := (Fin.predAbove_surjective b).comp h.row_surjective
      col_inj := fun x x' hx e => h.col_inj x x' (fun s hs => hx s (List.mem_cons_of_mem _ hs))
        (eq_of_predAbove_eq_of_ne e (e.trans_ne
          (predAbove_ne_of_ne (h.col_away ht ha hb (hx t List.mem_cons_self)))))
      row_inj := fun y y' hy e => h.row_inj y y' (fun s hs => hy s (List.mem_cons_of_mem _ hs))
        (eq_of_predAbove_eq_of_ne e (e.trans_ne
          (predAbove_ne_of_ne (h.row_away ht ha hb (hy t List.mem_cons_self)))))
      turn := fun s hs => ?_
      weight_eq := fun x y hx hy => ?_
      row_prod := fun y hy => ?_
      col_prod := fun x hx => ?_
      row_prod_deleted := fun s hs u => ?_
      col_prod_deleted := fun s hs e => ?_
      potential_add := ?_ }
  · by_cases hq : q = (a, b)
    · subst hq
      rw [update_self, hcentre, h2]
      exact isHomogeneous_C _ _
    · rw [update_of_ne hq]
      refine IsHomogeneous.prod _ _ _ fun p _ => ?_
      rw [offBlock_succ_apply]
      split_ifs
      · exact isHomogeneous_one _ _
      · exact h.isHomogeneous p
  · by_cases hab : q = (a, b)
    · subst hab
      rw [update_self, h2]
      exact (Ne.isUnit (by norm_num)).map MvPolynomial.C
    · rw [update_of_ne hab]
      refine IsUnit.prod_iff.2 fun p hp => ?_
      have hp0 := sum_eq_zero_iff.1 hq p hp
      rw [offBlock_succ_apply]
      split_ifs at hp0 ⊢
      · exact isUnit_one
      · exact h.isUnit p hp0
  · have hne : s ≠ t := fun e => hs (by simp [e])
    have hs' : s ∉ ts := fun e => hs (List.mem_cons_of_mem _ e)
    exact (h.turn s hs').mergeDegree
      (h.col_away ht ha hb (colIdx_exit_notMem_of_notMem (ts := [t]) (by simpa using hne) false t
        List.mem_cons_self))
      (h.col_away ht ha hb (colIdx_exit_notMem_of_notMem (ts := [t]) (by simpa using hne) true t
        List.mem_cons_self))
      (h.row_away ht ha hb (rowIdx_block_notMem_of_notMem (ts := [t]) (by simpa using hne) false t
        List.mem_cons_self))
      (h.row_away ht ha hb (rowIdx_block_notMem_of_notMem (ts := [t]) (by simpa using hne) true t
        List.mem_cons_self))
  · rw [Function.comp_apply, Function.comp_apply,
      update_mergeWeight_of_ne W (-2) (p := (col x, row y))
        (h.col_away ht ha hb (hx t List.mem_cons_self))
        (h.row_away ht ha hb (hy t List.mem_cons_self))]
    exact h.weight_eq x y (fun s hs => hx s (List.mem_cons_of_mem _ hs))
      fun s hs => hy s (List.mem_cons_of_mem _ hs)
  · rw [Function.comp_apply, prod_update_mergeWeight_row W (-2)
      (h.row_away ht ha hb (hy t List.mem_cons_self))]
    exact h.row_prod y fun s hs => hy s (List.mem_cons_of_mem _ hs)
  · rw [Function.comp_apply, prod_update_mergeWeight_col W (-2)
      (h.col_away ht ha hb (hx t List.mem_cons_self))]
    exact h.col_prod x fun s hs => hx s (List.mem_cons_of_mem _ hs)
  · rw [Function.comp_apply]
    by_cases hst : s = t
    · subst hst
      have hu : b.predAbove (row (rowIdx w (.block s u))) = b := by
        refine (predAbove_eq_self_iff b _).2 ?_
        cases u <;> [exact Or.inl hS; exact Or.inr hb]
      rw [hu, prod_update_mergeWeight_row_self, pS, pN]
    · rw [prod_update_mergeWeight_row W (-2) (h.row_away ht ha hb
        (rowIdx_block_notMem_of_notMem (ts := [t]) (by simpa using hst) u t List.mem_cons_self))]
      exact h.row_prod_deleted s ((List.mem_cons.1 hs).resolve_left hst) u
  · rw [Function.comp_apply]
    by_cases hst : s = t
    · subst hst
      have hu : a.predAbove (col (colIdx w (.exit s e))) = a := by
        refine (predAbove_eq_self_iff a _).2 ?_
        cases e <;> [exact Or.inl hW; exact Or.inr ha]
      rw [hu, prod_update_mergeWeight_col_self, pW, pE]
    · rw [prod_update_mergeWeight_col W (-2) (h.col_away ht ha hb
        (colIdx_exit_notMem_of_notMem (ts := [t]) (by simpa using hst) e t List.mem_cons_self))]
      exact h.col_prod_deleted s ((List.mem_cons.1 hs).resolve_left hst) e
  · have hpot := potential_update_mergeWeight (a := a) (b := b) W (-2)
    rw [pS, pN, pW, pE, ← hW, ← hS, ← ha, ← hb] at hpot
    rw [h.row_prod (rowS w t) (rowIdx_block_notMem_of_notMem ht false),
      h.row_prod (rowN w t) (rowIdx_block_notMem_of_notMem ht true),
      h.col_prod (colW w t) (colIdx_exit_notMem_of_notMem ht false),
      h.col_prod (colE w t) (colIdx_exit_notMem_of_notMem ht true)] at hpot
    have hbl := sum_prod_markWeight_block w t
    have hold := h.potential_add
    simp only [vertexPairs, List.map_cons, List.sum_cons] at hold ⊢
    linear_combination hold - hpot - hbl

end Delete
end IsMergedVertex

end BraidGrid

end Grid
