/-
The family of weighted grids of the designed grid of a braid word.
-/
import Canon.Lemmas.Dowlin.BlockGrid
import Canon.Lemmas.Dowlin.DesignedGrid
import Canon.Lemmas.Dowlin.Family.Iterate
import Canon.Lemmas.Dowlin.TildeEndgame

/-!
# The designed grid as a grid with blocks

The lattice point in the middle of the block of a letter, with the `O` weights in the four lines
through the block, makes the designed grid of a braid word a weighted grid with blocks,
`Grid.BraidGrid.blockGrid`.  Its family takes the weights of the marks of
`Grid.BraidGrid.diagram w r` at the choice saying where the `X`s of each block sit and the values
half the slopes of the opposite choices (`Grid.BraidGrid.weightAt_blockGrid`): these are the
points at which the maps between the two choices of a block are evaluated.

## Main declarations

* `Grid.BraidGrid.blockPoint`, `Grid.BraidGrid.blockGrid`.
* `Grid.BraidGrid.upperRow_blockGrid` and its three companions: the four lines of a block.
* `Grid.BraidGrid.weightAt_blockGrid`, `Grid.BraidGrid.map_family_blockGrid`: the values of the
  family are those of the weights of the marks.
* `Dowlin.BlockGrid.totalOmega_family`, `Grid.BraidGrid.totalOmega_family_blockGrid`: the
  resolved family is a complex.
-/

open Finset Dowlin Grid
open MvPolynomial (X)

namespace Dowlin.BlockGrid

/-- The square of the resolution at all blocks is the potential at the values half the slopes of
the opposite choices, for every choice. -/
theorem totalOmega_family {A : Type*} [CommRing A] [Invertible (2 : A)] {n m : ℕ}
    (G : BlockGrid A n m) (S : SignAssignment n) (c : Fin m → Bool) :
    (G.family S).totalOmega ⅟2 =
      potential (G.weightAt (RingHom.id A) G.mid c fun t => ⅟2 * G.slope t (!c t)) := by
  rw [potential_weightAt]
  simp only [RingHom.id_apply]
  show G.potentialZero G.mid + ∑ t, ⅟2 * G.slope t true * G.slope t false = _
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  cases c t <;> simp [mul_assoc, mul_comm (G.slope t true)]

end Dowlin.BlockGrid

namespace Grid

/-- The circle before the next one. -/
theorem predCircle_eq_of_val_succ {n : ℕ} {i j : Fin n} (h : i.val = j.val + 1) :
    predCircle i = j := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := i.isLt; omega⟩
  rw [predCircle, Equiv.symm_apply_eq]
  refine Fin.ext ?_
  rw [coe_finRotate_of_ne_last fun hl => ?_, h]
  rw [hl, Fin.val_last] at h
  have := i.isLt
  omega

namespace BraidGrid

variable {m : ℕ} (w : List (Fin (m - 1) × Bool))

/-- The lattice point in the middle of the block of a letter, named by its north-east cell. -/
def blockPoint (t : Fin w.length) : Fin (size w) × Fin (size w) := (colE w t, rowN w t)

/-- The column before the right one of a block is the left one. -/
theorem predCircle_colE (t : Fin w.length) : predCircle (colE w t) = colW w t :=
  predCircle_eq_of_val_succ (colE_val w t)

/-- The row before the upper one of a block is the lower one. -/
theorem predCircle_rowN (t : Fin w.length) : predCircle (rowN w t) = rowS w t :=
  predCircle_eq_of_val_succ (rowN_val w t)

/-- The columns at a block point. -/
theorem mem_pointCols_blockPoint {t : Fin w.length} {i : Fin (size w)} :
    i ∈ pointCols (blockPoint w t) ↔ ∃ e, i = colIdx w (.exit t e) := by
  simp [pointCols, blockPoint, predCircle_colE]
  simp [colE, colW, or_comm]

/-- The rows at a block point. -/
theorem mem_pointRows_blockPoint {t : Fin w.length} {i : Fin (size w)} :
    i ∈ pointRows (blockPoint w t) ↔ ∃ u, i = rowIdx w (.block t u) := by
  simp [pointRows, blockPoint, predCircle_rowN]
  simp [rowN, rowS, or_comm]

/-- A column lies at one block at most. -/
theorem disjoint_pointCols_blockPoint {t t' : Fin w.length} (h : t ≠ t') :
    Disjoint (pointCols (blockPoint w t)) (pointCols (blockPoint w t')) := by
  refine disjoint_left.2 fun i hi hi' => ?_
  obtain ⟨e, rfl⟩ := (mem_pointCols_blockPoint w).1 hi
  obtain ⟨e', he⟩ := (mem_pointCols_blockPoint w).1 hi'
  exact h (Col.exit.inj ((colIdx w).injective he)).1

/-- A row lies at one block at most. -/
theorem disjoint_pointRows_blockPoint {t t' : Fin w.length} (h : t ≠ t') :
    Disjoint (pointRows (blockPoint w t)) (pointRows (blockPoint w t')) := by
  refine disjoint_left.2 fun i hi hi' => ?_
  obtain ⟨u, rfl⟩ := (mem_pointRows_blockPoint w).1 hi
  obtain ⟨u', hu⟩ := (mem_pointRows_blockPoint w).1 hi'
  exact h (Row.block.inj ((rowIdx w).injective hu)).1

/-- The `O` of a column of a block is outside its rows. -/
theorem diagram_O_exit_notMem (r : Fin w.length → Bool) (t : Fin w.length) (e : Bool) :
    (diagram w r).O (colIdx w (.exit t e)) ∉ pointRows (blockPoint w t) := fun h => by
  obtain ⟨u, hu⟩ := (mem_pointRows_blockPoint w).1 h
  rw [diagram_O] at hu
  simpa [rowO] using (rowIdx w).injective hu

/-- The column of the `O` of a row of a block is the step at its side. -/
theorem symm_O_block (r : Fin w.length → Bool) (t : Fin w.length) (u : Bool) :
    (diagram w r).O.symm (rowIdx w (.block t u)) = colIdx w (.step t (side w t u)) := by
  rw [Equiv.symm_apply_eq, diagram_O]
  exact congrArg _ (rowO_colO w (.block t u)).symm

/-- Outside the blocks the marks do not depend on the choices. -/
theorem diagram_X_eq_of_notMem (r r' : Fin w.length → Bool) {c : Col w} {i : Fin (size w)}
    (h : ∀ t, colIdx w c ∈ pointCols (blockPoint w t) → i ∉ pointRows (blockPoint w t))
    (hi : i = (diagram w r).X (colIdx w c)) : i = (diagram w r').X (colIdx w c) := by
  rcases c with k | ⟨t, k⟩ | ⟨t, e⟩ | k
  · rw [hi, diagram_X, diagram_X]; rfl
  · rw [hi, diagram_X, diagram_X]; rfl
  · exact absurd ((mem_pointRows_blockPoint w).2 ⟨_, hi.trans (diagram_X w r _)⟩)
      (h t ((mem_pointCols_blockPoint w).2 ⟨e, rfl⟩))
  · rw [hi, diagram_X, diagram_X]; rfl

/-- An `X` of a block is at one of its rows. -/
theorem diagram_X_exit_mem (r : Fin w.length → Bool) (t : Fin w.length) (e : Bool) :
    (diagram w r).X (colIdx w (.exit t e)) ∈ pointRows (blockPoint w t) :=
  (mem_pointRows_blockPoint w).2 ⟨_, diagram_X w r _⟩

/-- The column of an `X` in a row of a block is at the block. -/
theorem mem_pointCols_of_diagram_X (r : Fin w.length → Bool) (t : Fin w.length) {i : Fin (size w)}
    (h : (diagram w r).X i ∈ pointRows (blockPoint w t)) : i ∈ pointCols (blockPoint w t) := by
  obtain ⟨u, hu⟩ := (mem_pointRows_blockPoint w).1 h
  refine (mem_pointCols_blockPoint w).2 ⟨(sgn w t ^^ r t) ^^ u, (diagram w r).X.injective ?_⟩
  rw [hu, diagram_X]
  exact congrArg _ (rowX_colX w r (.block t u)).symm

variable (k : Type*) [CommRing k]

/-- The weights of the marks outside the blocks, one on the cells of the blocks. -/
noncomputable def outsideWeight (p : Fin (size w) × Fin (size w)) :
    MvPolynomial (Fin (size w)) k :=
  if ∃ t, p.1 ∈ pointCols (blockPoint w t) ∧ p.2 ∈ pointRows (blockPoint w t) then 1
  else (diagram w fun _ => false).markWeight k p

/-- The weight of a cell of a block. -/
theorem outsideWeight_of_mem {p : Fin (size w) × Fin (size w)} {t : Fin w.length}
    (h₁ : p.1 ∈ pointCols (blockPoint w t)) (h₂ : p.2 ∈ pointRows (blockPoint w t)) :
    outsideWeight w k p = 1 := if_pos ⟨t, h₁, h₂⟩

/-- Outside the blocks the weights are those of the marks, whatever the choices. -/
theorem outsideWeight_of_notMem (r : Fin w.length → Bool) {p : Fin (size w) × Fin (size w)}
    (h : ¬∃ t, p.1 ∈ pointCols (blockPoint w t) ∧ p.2 ∈ pointRows (blockPoint w t)) :
    outsideWeight w k p = (diagram w r).markWeight k p := by
  rw [outsideWeight, if_neg h]
  obtain ⟨a, i⟩ := p
  obtain ⟨c, rfl⟩ := (colIdx w).surjective a
  have h' : ∀ t, colIdx w c ∈ pointCols (blockPoint w t) → i ∉ pointRows (blockPoint w t) :=
    fun t ht hi => h ⟨t, ht, hi⟩
  have hX : ∀ r r' : Fin w.length → Bool,
      i = (diagram w r).X (colIdx w c) → i = (diagram w r').X (colIdx w c) :=
    fun r r' => diagram_X_eq_of_notMem w r r' h'
  exact if_congr Iff.rfl rfl (if_congr ⟨hX _ r, hX r _⟩ rfl rfl)

/-- **The designed grid as a grid with blocks.** -/
noncomputable def blockGrid (hm : 0 < m) :
    BlockGrid (MvPolynomial (Fin (size w)) k) (size w) w.length where
  point := blockPoint w
  weight := outsideWeight w k
  two_le := by unfold size; omega
  rows_disjoint _ _ h := disjoint_pointRows_blockPoint w h
  cols_disjoint _ _ h := disjoint_pointCols_blockPoint w h
  weight_block t := by
    funext p
    unfold offBlock
    split_ifs with hp
    · refine (if_pos ⟨t, ?_⟩).symm
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> simp [pointCols, pointRows]
    · rfl

variable (hm : 0 < m)

/-- The one weight in a row of a block outside it is the variable of its `O`. -/
theorem prod_row_outsideWeight (t : Fin w.length) (u : Bool) :
    ∏ a, outsideWeight w k (a, rowIdx w (.block t u)) = X (colIdx w (.step t (side w t u))) := by
  have hu : rowIdx w (.block t u) ∈ pointRows (blockPoint w t) :=
    (mem_pointRows_blockPoint w).2 ⟨u, rfl⟩
  rw [Fintype.prod_eq_single (colIdx w (.step t (side w t u)))]
  · rw [outsideWeight_of_notMem w k (fun _ => false), ← symm_O_block w (fun _ => false) t u]
    · conv_lhs => rw [← (diagram w fun _ => false).O.apply_symm_apply (rowIdx w (.block t u))]
      rw [Equiv.symm_apply_apply]
      exact Diagram.markWeight_O _ _
    · rintro ⟨t', ht', -⟩
      obtain ⟨e, he⟩ := (mem_pointCols_blockPoint w).1 ht'
      simpa using (colIdx w).injective he
  · intro a ha
    by_cases hc : a ∈ pointCols (blockPoint w t)
    · exact outsideWeight_of_mem w k hc hu
    have hno : ¬∃ t', a ∈ pointCols (blockPoint w t') ∧
        rowIdx w (.block t u) ∈ pointRows (blockPoint w t') := fun ⟨t', h₁, h₂⟩ =>
      disjoint_left.1 (disjoint_pointRows_blockPoint w fun h : t' = t => hc (h ▸ h₁)) h₂ hu
    rw [outsideWeight_of_notMem w k (fun _ => false) hno]
    refine Diagram.markWeight_of_ne _ (fun h => ha ?_) fun h : rowIdx w (.block t u) = _ => hc ?_
    · rw [← symm_O_block w (fun _ => false) t u]
      exact ((diagram w fun _ => false).O.symm_apply_eq.2 h).symm
    · exact mem_pointCols_of_diagram_X w _ t (h ▸ hu)

/-- The one weight in a column of a block outside it is the variable of the column. -/
theorem prod_col_outsideWeight (t : Fin w.length) (e : Bool) :
    ∏ i, outsideWeight w k (colIdx w (.exit t e), i) = X (colIdx w (.exit t e)) := by
  have he : colIdx w (.exit t e) ∈ pointCols (blockPoint w t) :=
    (mem_pointCols_blockPoint w).2 ⟨e, rfl⟩
  rw [Fintype.prod_eq_single ((diagram w fun _ => false).O (colIdx w (.exit t e)))]
  · rw [outsideWeight_of_notMem w k (fun _ => false)]
    · exact Diagram.markWeight_O _ _
    · rintro ⟨t', h₁, h₂⟩
      rcases eq_or_ne t' t with rfl | hne
      · exact diagram_O_exit_notMem w _ t' e h₂
      · exact disjoint_left.1 (disjoint_pointCols_blockPoint w hne) h₁ he
  · intro i hi
    by_cases hr : i ∈ pointRows (blockPoint w t)
    · exact outsideWeight_of_mem w k he hr
    have hno : ¬∃ t', colIdx w (.exit t e) ∈ pointCols (blockPoint w t') ∧
        i ∈ pointRows (blockPoint w t') := fun ⟨t', h₁, h₂⟩ =>
      disjoint_left.1 (disjoint_pointCols_blockPoint w fun h : t' = t => hr (h ▸ h₂)) h₁ he
    rw [outsideWeight_of_notMem w k (fun _ => false) hno]
    exact Diagram.markWeight_of_ne _ hi fun h : i = _ => hr (h ▸ diagram_X_exit_mem w _ t e)

/-- The upper row of a block: the variable of the `O` of the upper strand. -/
theorem upperRow_blockGrid (t : Fin w.length) :
    (blockGrid w k hm).upperRow t = X (colIdx w (.step t (hi w t))) :=
  prod_row_outsideWeight w k t true

/-- The lower row of a block: the variable of the `O` of the lower strand. -/
theorem lowerRow_blockGrid (t : Fin w.length) :
    (blockGrid w k hm).lowerRow t = X (colIdx w (.step t (lo w t))) := by
  rw [BlockGrid.lowerRow]
  show ∏ x, outsideWeight w k (x, predCircle (rowN w t)) = _
  rw [predCircle_rowN]
  exact prod_row_outsideWeight w k t false

/-- The left column of a block: its own variable. -/
theorem leftCol_blockGrid (t : Fin w.length) :
    (blockGrid w k hm).leftCol t = X (colW w t) := by
  rw [BlockGrid.leftCol]
  show ∏ y, outsideWeight w k (predCircle (colE w t), y) = _
  rw [predCircle_colE]
  exact prod_col_outsideWeight w k t false

/-- The right column of a block: its own variable. -/
theorem rightCol_blockGrid (t : Fin w.length) :
    (blockGrid w k hm).rightCol t = X (colE w t) :=
  prod_col_outsideWeight w k t true

/-- The weights of the marks of a block. -/
theorem markWeight_block (r : Fin w.length → Bool) (t : Fin w.length) (e u : Bool) :
    (diagram w r).markWeight k (colIdx w (.exit t e), rowIdx w (.block t u)) =
      if u = ((sgn w t ^^ r t) ^^ e) then
        X (colIdx w (.exit t e)) + X (colIdx w (.step t (side w t u))) else 1 := by
  have hO : rowIdx w (.block t u) ≠ (diagram w r).O (colIdx w (.exit t e)) := fun h =>
    diagram_O_exit_notMem w r t e ((mem_pointRows_blockPoint w).2 ⟨u, h.symm⟩)
  split_ifs with hu
  · subst hu
    have hX : (diagram w r).X (colIdx w (.exit t e)) =
        rowIdx w (.block t ((sgn w t ^^ r t) ^^ e)) := by rw [diagram_X, rowX]
    rw [← hX, Diagram.markWeight_X, hX, symm_O_block]
  · refine Diagram.markWeight_of_ne _ hO fun h => hu ?_
    rw [diagram_X] at h
    exact (Row.block.inj ((rowIdx w).injective h)).2

variable [Invertible (2 : MvPolynomial (Fin (size w)) k)]

/-- **The values of the family are the weights of the marks.**  For the choice `c t` at which the
`X`s of the block `t` in `diagram w r` sit and the value half the slope of the other choice, every
`X` gets the sum of the variable of its column and of the `O` of its row. -/
theorem weightAt_blockGrid (r : Fin w.length → Bool) :
    (blockGrid w k hm).weightAt (RingHom.id _) (blockGrid w k hm).mid
        (fun t => sgn w t ^^ r t)
        (fun t => ⅟2 * (blockGrid w k hm).slope t (!(sgn w t ^^ r t))) =
      (diagram w r).markWeight k := by
  set G := blockGrid w k hm with hG
  funext p
  obtain ⟨a, i⟩ := p
  simp only [BlockGrid.weightAt, Pi.mul_apply, Function.comp_apply, RingHom.id_apply,
    Finset.prod_apply]
  show outsideWeight w k (a, i) * _ = _
  by_cases h : ∃ t, a ∈ pointCols (blockPoint w t) ∧ i ∈ pointRows (blockPoint w t)
  · obtain ⟨t, ha, hi⟩ := h
    rw [outsideWeight_of_mem w k ha hi, one_mul, Fintype.prod_eq_single t fun t' hne => ?_]
    · obtain ⟨e, rfl⟩ := (mem_pointCols_blockPoint w).1 ha
      obtain ⟨u, rfl⟩ := (mem_pointRows_blockPoint w).1 hi
      show cornerWeight (colE w t, rowN w t) _ _ = _
      rw [markWeight_block]
      simp only [cornerWeight, predCircle_colE, predCircle_rowN]
      simp only [colE, colW, rowN, rowS,
        Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq, Col.exit.injEq, Row.block.injEq, true_and,
        BlockGrid.choiceValues, BlockGrid.mid, BlockGrid.slope, hG, upperRow_blockGrid,
        lowerRow_blockGrid, leftCol_blockGrid, rightCol_blockGrid]
      generalize (sgn w t ^^ r t) = b
      cases b <;> cases e <;> cases u <;>
        simp only [side, Bool.not_true, Bool.not_false, cond_true,
          cond_false, Bool.false_eq_true, Bool.true_eq_false, if_true, if_false, and_self,
          and_false, false_and, Bool.bne_true, Bool.bne_false] <;>
        first
        | rfl
        | (rw [← mul_add, invOf_mul_eq_iff_eq_mul_left]; ring)
        | (rw [← mul_sub, invOf_mul_eq_iff_eq_mul_left]; ring)
    · have hd : a ∉ pointCols (blockPoint w t') := fun h' =>
        disjoint_left.1 (disjoint_pointCols_blockPoint w hne) h' ha
      simp only [pointCols, mem_insert, mem_singleton, not_or] at hd
      show cornerWeight (blockPoint w t') _ _ = _
      simp [cornerWeight, Prod.ext_iff, hd.1, hd.2]
  · rw [outsideWeight_of_notMem w k r h, Finset.prod_eq_one fun t _ => ?_, mul_one]
    have hd : a ∈ pointCols (blockPoint w t) → i ∉ pointRows (blockPoint w t) :=
      fun ha hi => h ⟨t, ha, hi⟩
    simp only [pointCols, pointRows, mem_insert, mem_singleton, not_or] at hd
    show cornerWeight (blockPoint w t) _ _ = _
    unfold cornerWeight
    split_ifs with h1 h2 h3 h4
    all_goals first
      | rfl
      | (simp only [Prod.ext_iff] at *; grind)

/-- **The evaluated family** is the weighted complex of the marks. -/
theorem map_family_blockGrid (S : SignAssignment (size w)) (r : Fin w.length → Bool) :
    (((blockGrid w k hm).family S).mat fun t => sgn w t ^^ r t).map
        (MvPolynomial.eval fun t =>
          ⅟2 * (blockGrid w k hm).slope t (!(sgn w t ^^ r t))) =
      weightedMatrix S ((diagram w r).markWeight k) := by
  rw [BlockGrid.map_family_mat, ← weightAt_blockGrid w k hm r]
  congr 2
  · exact RingHom.ext fun a => MvPolynomial.eval_C a
  · funext t
    exact MvPolynomial.eval_X _

/-- The resolution at all blocks has square zero. -/
theorem totalOmega_family_blockGrid (S : SignAssignment (size w)) :
    ((blockGrid w k hm).family S).totalOmega ⅟2 = 0 := by
  rw [BlockGrid.totalOmega_family _ S fun t => sgn w t ^^ false, weightAt_blockGrid w k hm,
    Diagram.potential_markWeight]

end BraidGrid

end Grid
