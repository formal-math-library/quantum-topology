/-
Deleting a lattice point from a weighted grid complex.
-/
import Canon.Lemmas.Dowlin.BlockCells
import Canon.Lemmas.Grid.StabilizationThrough
import Mathlib.Tactic.Module

/-!
# Deleting a lattice point

Let `(c.succ, j.succ)` be a lattice point of the grid of size `n + 1`, and give the four cells
around it the weight one.  On the states through the point, the count of the rectangles that
contain none of the four cells, minus `t` times the composite of the counts of the rectangles
with the point as upper right corner, inside the lower side and as upper left corner, is the
weighted boundary of the grid of size `n` with the two lines through the point deleted: a cell of
the small grid has as weight the product of the weights of the cells it is merged from, and the
cell at the point has the weight `t`.

## Main declarations

* `Grid.mergeWeight`: the weights of the merged cells.
* `Grid.insertState`: the inclusion of the states through the point.
* `Grid.blockCount_comp_insertState`: the deletion of a lattice point.
-/

open Finset

namespace Grid

variable {n : ℕ} {A : Type*} [CommRing A]

/-- The circle before `i.succ`. -/
theorem predCircle_succ (i : Fin n) : predCircle i.succ = i.castSucc :=
  ((finRotate (n + 1)).symm_apply_eq).2 (by rw [finRotate_apply, Fin.coeSucc_eq_succ])

/-- The four cells around `(c.succ, j.succ)`: north-east, south-west, north-west, south-east. -/
theorem blockMult_succ (c j : Fin n) (C : Fin (n + 1) × Fin (n + 1) → ℤ) :
    blockMult (c.succ, j.succ) C = (C (c.succ, j.succ), C (c.castSucc, j.castSucc),
      C (c.castSucc, j.succ), C (c.succ, j.castSucc)) := by
  simp [blockMult, predCircle_succ]

/-- The weight of a merged cell: the product of the weights of the cells merged into it, with
the four cells at the deleted point left out. -/
def mergeWeight (c j : Fin n) (w : Fin (n + 1) × Fin (n + 1) → A) (q : Fin n × Fin n) : A :=
  ∏ p ∈ univ.filter (fun p : Fin (n + 1) × Fin (n + 1) =>
    (c.predAbove p.1, j.predAbove p.2) = q), offBlock w (c.succ, j.succ) p

variable (A) in
/-- The inclusion of the states of the small grid as the states through the point. -/
noncomputable def insertState (c j : Fin n) :
    (Equiv.Perm (Fin n) →₀ A) →ₗ[A] (Equiv.Perm (Fin (n + 1)) →₀ A) :=
  Finsupp.lmapDomain A A (insertPoint c.succ j.succ)

/-- A count of rectangles on a state, as a sum over their two columns. -/
theorem rectCount_single_columns (S : SignAssignment n) (f : EmptyRectB n → A)
    (x : Equiv.Perm (Fin n)) (g : Fin n → Fin n → A)
    (hg : ∀ a b hab h, f (EmptyRectB.ofCols x a b hab h) = g a b) :
    rectCount S f (Finsupp.single x 1) =
      ∑ a, ∑ b, Finsupp.single (x * Equiv.swap a b) (colSign A S.sign x a b * g a b) := by
  have h := EmptyRectB.sum_filter_src x (fun _ => True)
    (fun r => (S.sign r : ℤ) • Finsupp.single r.tgt (f r)) (fun _ _ => True)
    (fun a b => Finsupp.single (x * Equiv.swap a b) (colSign A S.sign x a b * g a b))
    (fun _ _ _ _ => Iff.rfl) (fun a b hab he => by
      rw [hg, colSign_ofCols A S.sign x a b hab he, Finsupp.smul_single, zsmul_eq_mul]
      rfl)
  simp only [and_true] at h
  rw [rectCount_single, h]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  split_ifs with hab
  · rfl
  · rw [colSign, dif_neg hab, zero_mul, Finsupp.single_zero]

/-- A column of the large grid lies over the column it is merged into. -/
theorem eq_succAbove_predAbove (c : Fin n) (i : Fin (n + 1)) :
    i = c.succ.succAbove (c.predAbove i) ∨ (i = c.succ ∧ c.predAbove i = c) := by
  induction i using Fin.succAboveCases c.succ with
  | x => exact Or.inr ⟨rfl, by simp⟩
  | p i =>
    left
    congr 1
    rcases le_or_gt i c with h | h
    · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.2 h),
        Fin.predAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.2 h)]
      simp
    · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.succ_le_castSucc_iff.2 h),
        Fin.predAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.2 h.le)]
      simp

/-- Only the two columns at the deleted line are merged into the column `c`. -/
theorem eq_of_predAbove_eq {c : Fin n} {i : Fin (n + 1)} (h : c.predAbove i = c) :
    i = c.castSucc ∨ i = c.succ := by
  rcases eq_succAbove_predAbove c i with e | ⟨e, -⟩
  · left
    rw [e, h, Fin.succAbove_succ_self]
  · exact Or.inr e

/-- The centre is merged from the four cells of the block, so its weight is one. -/
theorem mergeWeight_self (c j : Fin n) (w : Fin (n + 1) × Fin (n + 1) → A) :
    mergeWeight c j w (c, j) = 1 := by
  refine prod_eq_one fun p hp => ?_
  simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq] at hp
  obtain ⟨i, k⟩ := p
  refine if_pos ?_
  rcases eq_of_predAbove_eq hp.1 with rfl | rfl <;>
    rcases eq_of_predAbove_eq hp.2 with rfl | rfl <;> simp [predCircle_succ]

/-- The weight of a chain of the small grid, read on the cells that are merged. -/
theorem cellWeight_mergeWeight (c j : Fin n) (w : Fin (n + 1) × Fin (n + 1) → A)
    (C : Fin n × Fin n → ℤ) :
    cellWeight (offBlock w (c.succ, j.succ)) (fun p => C (c.predAbove p.1, j.predAbove p.2)) =
      cellWeight (mergeWeight c j w) C := by
  rw [cellWeight, cellWeight,
    ← prod_fiberwise univ (fun p : Fin (n + 1) × Fin (n + 1) => (c.predAbove p.1, j.predAbove p.2))]
  refine prod_congr rfl fun q _ => ?_
  rw [mergeWeight, ← prod_pow]
  exact prod_congr rfl fun p hp => by rw [(mem_filter.1 hp).2]

/-- Changing the weight of the centre multiplies by a power of the new weight. -/
theorem cellWeight_update {w : Fin n × Fin n → A} {q : Fin n × Fin n} (hw : w q = 1) (t : A)
    (C : Fin n × Fin n → ℤ) :
    cellWeight (Function.update w q t) C = t ^ (C q).toNat * cellWeight w C := by
  have h : Function.update w q t = (Function.update 1 q t : Fin n × Fin n → A) * w := by
    funext p
    rcases eq_or_ne p q with rfl | hp
    · simp [hw]
    · simp [Function.update_of_ne hp]
  rw [h, cellWeight_mul]
  congr 1
  rw [cellWeight, Fintype.prod_eq_single q fun p hp => by simp [Function.update_of_ne hp]]
  simp

/-- The chain of a rectangle built from its columns. -/
theorem chain_ofCols_eq (x : Equiv.Perm (Fin n)) (a b : Fin n) (hab : a ≠ b)
    (h : EmptyAt x a b) :
    (EmptyRectB.ofCols x a b hab h).rect.chain = Function.uncurry (colChain x a b) :=
  funext fun q => RectB.chain_apply _ q

/-- The chain of a rectangle between old lines, read on merged cells. -/
theorem colChain_insertPoint_predAbove (c j : Fin n) (x : Equiv.Perm (Fin n)) (a b : Fin n) :
    Function.uncurry (colChain (insertPoint c.succ j.succ x) (c.succ.succAbove a)
        (c.succ.succAbove b)) =
      fun p => Function.uncurry (colChain x a b) (c.predAbove p.1, j.predAbove p.2) :=
  funext fun p => colChain_insertPoint x a b (eq_succAbove_predAbove c p.1)
    (eq_succAbove_predAbove j p.2)

/-- The empty rectangles away from the block, for signs that restrict along the point. -/
theorem rectCount_zero_comp_insertState {c j : Fin n} {S : SignAssignment n}
    {S' : SignAssignment (n + 1)} (hS : IsSignRestriction c.succ j.succ S.sign S'.sign)
    (w : Fin (n + 1) × Fin (n + 1) → A) :
    blockOp S' w (c.succ, j.succ) 0 ∘ₗ insertState A c j =
      insertState A c j ∘ₗ rectCount S (fun r =>
        if r.rect.chain (c, j) = 0 then cellWeight (mergeWeight c j w) r.rect.chain else 0) := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, insertState, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single]
  rw [blockOp, rectCount_single_columns S' _ _ (fun a b =>
      let C := Function.uncurry (colChain (insertPoint c.succ j.succ x) a b)
      if blockMult (c.succ, j.succ) C = 0 then cellWeight (offBlock w (c.succ, j.succ)) C else 0)
      (fun a b hab h => by rw [chain_ofCols_eq]),
    rectCount_single_columns S _ x (fun a b => if colChain x a b c j = 0
      then cellWeight (mergeWeight c j w) (Function.uncurry (colChain x a b)) else 0)
      (fun a b hab h => by rw [chain_ofCols_eq]; rfl),
    Finsupp.mapDomain_finsetSum, Fin.sum_univ_succAbove _ c.succ]
  have hleft : ∀ b, colSign A S'.sign (insertPoint c.succ j.succ x) c.succ b *
      (if blockMult (c.succ, j.succ)
          (Function.uncurry (colChain (insertPoint c.succ j.succ x) c.succ b)) = 0
        then cellWeight (offBlock w (c.succ, j.succ))
          (Function.uncurry (colChain (insertPoint c.succ j.succ x) c.succ b))
        else 0) = 0 := by
    intro b
    by_cases hb : c.succ = b
    · rw [colSign, dif_neg fun h => h.1 hb, zero_mul]
    rw [if_neg, mul_zero]
    intro hk
    have h := congrArg (fun q : ℤ × ℤ × ℤ × ℤ => q.1) hk
    have hne : j.succ ≠ insertPoint c.succ j.succ x b := fun e =>
      hb ((insertPoint c.succ j.succ x).injective ((insertPoint_apply_self _ _ x).trans e))
    simp only [blockMult_succ, Function.uncurry_apply_pair, colChain, arcInd,
      insertPoint_apply_self, Prod.fst_zero] at h
    rw [if_pos (by simp only [InArc, Fin.lt_def, Fin.le_def, Fin.ext_iff, ne_eq] at *; omega),
      if_pos (by simp only [InArc, Fin.lt_def, Fin.le_def, Fin.ext_iff, ne_eq] at *; omega)] at h
    exact one_ne_zero h
  have hright : ∀ a, colSign A S'.sign (insertPoint c.succ j.succ x) a c.succ *
      (if blockMult (c.succ, j.succ)
          (Function.uncurry (colChain (insertPoint c.succ j.succ x) a c.succ)) = 0
        then cellWeight (offBlock w (c.succ, j.succ))
          (Function.uncurry (colChain (insertPoint c.succ j.succ x) a c.succ))
        else 0) = 0 := by
    intro a
    by_cases ha : a = c.succ
    · rw [colSign, dif_neg fun h => h.1 ha, zero_mul]
    rw [if_neg, mul_zero]
    intro hk
    have h := congrArg (fun q : ℤ × ℤ × ℤ × ℤ => q.2.1) hk
    have hne : insertPoint c.succ j.succ x a ≠ j.succ := fun e =>
      ha ((insertPoint c.succ j.succ x).injective (e.trans (insertPoint_apply_self _ _ x).symm))
    simp only [blockMult_succ, Function.uncurry_apply_pair, colChain, arcInd,
      insertPoint_apply_self, Prod.fst_zero, Prod.snd_zero] at h
    rw [if_pos (by simp only [InArc, Fin.lt_def, Fin.le_def, Fin.ext_iff, Fin.val_castSucc,
        Fin.val_succ, ne_eq] at *; omega),
      if_pos (by simp only [InArc, Fin.lt_def, Fin.le_def, Fin.ext_iff, Fin.val_castSucc,
        Fin.val_succ, ne_eq] at *; omega)] at h
    exact one_ne_zero h
  simp only [hleft, Finsupp.single_zero, sum_const_zero, zero_add]
  refine sum_congr rfl fun a _ => ?_
  rw [Fin.sum_univ_succAbove _ c.succ]
  simp only [hright, Finsupp.single_zero, zero_add]
  rw [Finsupp.mapDomain_finsetSum]
  refine sum_congr rfl fun b _ => ?_
  rw [Finsupp.mapDomain_single, insertPoint_mul_swap]
  congr 1
  have hin : colChain x a b c j = 0 ↔ ¬ (InArc a b c ∧ InArc (x a) (x b) j) := by
    unfold colChain arcInd
    split_ifs <;> simp_all
  have hk : blockMult (c.succ, j.succ) (Function.uncurry (colChain (insertPoint c.succ j.succ x)
      (c.succ.succAbove a) (c.succ.succAbove b))) = 0 ↔ colChain x a b c j = 0 := by
    rw [colChain_insertPoint_predAbove]
    simp [blockMult_succ, Prod.ext_iff]
  by_cases he : colChain x a b c j = 0
  · rw [if_pos (hk.2 he), if_pos he, colChain_insertPoint_predAbove,
      cellWeight_mergeWeight c j w (Function.uncurry (colChain x a b))]
    congr 1
    by_cases hR : a ≠ b ∧ EmptyAt x a b
    · exact hS.colSign_eq A x hR.1 hR.2 (emptyAt_insertPoint.2 ⟨hR.2, hin.1 he⟩)
    · rw [colSign, dif_neg, colSign, dif_neg]
      · exact hR
      · exact fun h => hR ⟨Fin.succAbove_right_injective.ne_iff.1 h.1,
          (emptyAt_insertPoint.1 h.2).1⟩
  · rw [if_neg (fun h => he (hk.1 h)), if_neg he, mul_zero, mul_zero]

/-- The count of the rectangles with the point as upper right corner, on a state through it. -/
theorem rectCount_first_single {c j : Fin n} (S' : SignAssignment (n + 1))
    (w : Fin (n + 1) × Fin (n + 1) → A) {y : Equiv.Perm (Fin (n + 1))}
    (hy : y c.succ = j.succ) :
    blockOp S' w (c.succ, j.succ) (0, 1, 0, 0) (Finsupp.single y 1) =
      ∑ a, Finsupp.single (y * Equiv.swap a c.succ) (colSign A S'.sign y a c.succ *
        cellWeight (offBlock w (c.succ, j.succ)) (Function.uncurry (colChain y a c.succ))) := by
  rw [blockOp, rectCount_single_columns S' _ y (fun a b => if b = c.succ
    then cellWeight (offBlock w (c.succ, j.succ)) (Function.uncurry (colChain y a b)) else 0) ?_]
  · refine sum_congr rfl fun a _ => ?_
    rw [sum_eq_single c.succ (fun b _ hb => by rw [if_neg hb, mul_zero, Finsupp.single_zero])
      (fun h => absurd (mem_univ _) h), if_pos rfl]
  · intro a b hab h
    rw [chain_ofCols_eq]
    refine if_congr ?_ rfl rfl
    rw [← chain_ofCols_eq y a b hab h]
    have key := (EmptyRectB.ofCols y a b hab h).rect.chain_sw_iff (u₀ := c.castSucc)
      (v₀ := c.succ) (g₀ := j.castSucc) (h₀ := j.succ) (by simp) (by simp)
    simp only [blockMult_succ, Prod.mk.injEq] at key ⊢
    constructor
    · rintro ⟨h4, h1, h3, h2⟩
      exact (key.1 ⟨h3, h4, h1, h2⟩).1
    · intro hb
      obtain ⟨h3, h4, h1, h2⟩ := key.2 ⟨hb, show y b = j.succ by rw [hb, hy]⟩
      exact ⟨h4, h1, h3, h2⟩

/-- The count of the rectangles with the point inside the lower side. -/
theorem rectCount_second_single {c j : Fin n} (S' : SignAssignment (n + 1))
    (w : Fin (n + 1) × Fin (n + 1) → A) {y : Equiv.Perm (Fin (n + 1))} {a₀ : Fin (n + 1)}
    (hy : y a₀ = j.succ) :
    blockOp S' w (c.succ, j.succ) (1, 0, 1, 0) (Finsupp.single y 1) =
      ∑ b, Finsupp.single (y * Equiv.swap a₀ b) (colSign A S'.sign y a₀ b *
        if InOpenArc a₀ b c.succ
          then cellWeight (offBlock w (c.succ, j.succ))
            (Function.uncurry (colChain y a₀ b)) else 0) := by
  rw [blockOp, rectCount_single_columns S' _ y (fun a b => if a = a₀ ∧ InOpenArc a b c.succ
    then cellWeight (offBlock w (c.succ, j.succ)) (Function.uncurry (colChain y a b)) else 0) ?_]
  · rw [sum_eq_single a₀ (fun a _ ha => sum_eq_zero fun b _ => by
      rw [if_neg fun h => ha h.1, mul_zero, Finsupp.single_zero])
      (fun h => absurd (mem_univ _) h)]
    exact sum_congr rfl fun b _ => by simp
  · intro a b hab h
    rw [chain_ofCols_eq]
    refine if_congr ?_ rfl rfl
    rw [← chain_ofCols_eq y a b hab h]
    have key := (EmptyRectB.ofCols y a b hab h).rect.chain_north_iff (u₀ := c.castSucc)
      (v₀ := c.succ) (g₀ := j.castSucc) (h₀ := j.succ) (by simp) (by simp)
    simp only [blockMult_succ, Prod.mk.injEq] at key ⊢
    constructor
    · rintro ⟨h4, h1, h3, h2⟩
      obtain ⟨k1, k2⟩ := key.1 ⟨h3, h4, h1, h2⟩
      exact ⟨y.injective ((show y a = j.succ from k1).trans hy.symm), k2⟩
    · rintro ⟨ha, hI⟩
      obtain ⟨h3, h4, h1, h2⟩ := key.2 ⟨show y a = j.succ by rw [ha, hy], hI⟩
      exact ⟨h4, h1, h3, h2⟩

/-- The count of the rectangles with the point as upper left corner. -/
theorem rectCount_third_single {c j : Fin n} (S' : SignAssignment (n + 1))
    (w : Fin (n + 1) × Fin (n + 1) → A) {y : Equiv.Perm (Fin (n + 1))} {b₀ : Fin (n + 1)}
    (hy : y b₀ = j.succ) :
    blockOp S' w (c.succ, j.succ) (0, 0, 0, 1) (Finsupp.single y 1) =
      Finsupp.single (y * Equiv.swap c.succ b₀) (colSign A S'.sign y c.succ b₀ *
        cellWeight (offBlock w (c.succ, j.succ)) (Function.uncurry (colChain y c.succ b₀))) := by
  rw [blockOp, rectCount_single_columns S' _ y (fun a b => if a = c.succ ∧ b = b₀
    then cellWeight (offBlock w (c.succ, j.succ)) (Function.uncurry (colChain y a b)) else 0) ?_]
  · rw [sum_eq_single c.succ (fun a _ ha => sum_eq_zero fun b _ => by
      rw [if_neg fun h => ha h.1, mul_zero, Finsupp.single_zero])
      (fun h => absurd (mem_univ _) h),
      sum_eq_single b₀ (fun b _ hb => by
        rw [if_neg fun h => hb h.2, mul_zero, Finsupp.single_zero])
      (fun h => absurd (mem_univ _) h)]
    simp
  · intro a b hab h
    rw [chain_ofCols_eq]
    refine if_congr ?_ rfl rfl
    rw [← chain_ofCols_eq y a b hab h]
    have key := (EmptyRectB.ofCols y a b hab h).rect.chain_se_iff (u₀ := c.castSucc)
      (v₀ := c.succ) (g₀ := j.castSucc) (h₀ := j.succ) (by simp) (by simp)
    simp only [blockMult_succ, Prod.mk.injEq] at key ⊢
    constructor
    · rintro ⟨h4, h1, h3, h2⟩
      obtain ⟨k1, k2⟩ := key.1 ⟨h3, h4, h1, h2⟩
      exact ⟨k1, y.injective ((show y b = j.succ from k2).trans hy.symm)⟩
    · rintro ⟨ha, hb⟩
      obtain ⟨h3, h4, h1, h2⟩ := key.2 ⟨ha, show y b = j.succ by rw [hb, hy]⟩
      exact ⟨h4, h1, h3, h2⟩

/-- An empty rectangle through the deleted point is minus the composite of three rectangles:
the sign, the weight and the final state. -/
theorem single_three_eq {c j : Fin n} {S : SignAssignment n} {S' : SignAssignment (n + 1)}
    (hS : IsSignRestrictionThrough c.succ j.succ S.sign S'.sign)
    (w : Fin (n + 1) × Fin (n + 1) → A) (x : Equiv.Perm (Fin n)) (a b : Fin n) :
    let y := insertPoint c.succ j.succ x
    let a' := c.succ.succAbove a
    let b' := c.succ.succAbove b
    let y₁ := y * Equiv.swap a' c.succ
    let y₂ := y₁ * Equiv.swap a' b'
    let W := fun C => cellWeight (offBlock w (c.succ, j.succ)) C
    Finsupp.single (y₂ * Equiv.swap c.succ b')
        ((colSign A S'.sign y a' c.succ * W (Function.uncurry (colChain y a' c.succ))) *
          ((colSign A S'.sign y₁ a' b' *
              if InOpenArc a' b' c.succ then W (Function.uncurry (colChain y₁ a' b')) else 0) *
            (colSign A S'.sign y₂ c.succ b' * W (Function.uncurry (colChain y₂ c.succ b'))))) =
      -Finsupp.single (insertPoint c.succ j.succ (x * Equiv.swap a b))
        (colSign A S.sign x a b * if colChain x a b c j = 1
          then cellWeight (mergeWeight c j w) (Function.uncurry (colChain x a b)) else 0) := by
  intro y a' b' y₁ y₂ W
  have hy : y c.succ = j.succ := insertPoint_apply_self _ _ x
  have ha : a' ≠ c.succ := Fin.succAbove_ne _ _
  have hb : b' ≠ c.succ := Fin.succAbove_ne _ _
  have hi := inOpenArc_insertPoint_iff (c := c) (j := j) (x := x) (a := a) (b := b)
  have h3 := emptyAt_three_iff (x := y) (β := c.succ) (α := j.succ) (c := a') (r := b') hy ha hb
  have hc := colChain_eq_one_iff x a b c j
  by_cases hR : (a ≠ b ∧ EmptyAt x a b) ∧ colChain x a b c j = 1
  · obtain ⟨⟨hab, he⟩, he1⟩ := hR
    obtain ⟨hβ, hα, hrest⟩ := hi.2 ⟨he, hc.1 he1⟩
    obtain ⟨e₀, -, e₁, e₂⟩ := h3.2 ⟨hβ, hα, hrest⟩
    have hsign := hS.colSign_mul A x hab he e₀ e₁ e₂
    have hchain : Function.uncurry (colChain y a' c.succ) +
        (Function.uncurry (colChain y₁ a' b') + Function.uncurry (colChain y₂ c.succ b')) =
          Function.uncurry (colChain y a' b') := by
      funext p
      rw [← add_assoc]
      exact colChain_three hy ha hb hβ hα p.1 p.2
    have hW : W (Function.uncurry (colChain y a' c.succ)) *
        (W (Function.uncurry (colChain y₁ a' b')) * W (Function.uncurry (colChain y₂ c.succ b'))) =
          cellWeight (mergeWeight c j w) (Function.uncurry (colChain x a b)) := by
      simp only [W]
      rw [← cellWeight_add (C := Function.uncurry (colChain y₁ a' b'))
          (D := Function.uncurry (colChain y₂ c.succ b')) _
          (fun p => colChain_nonneg _ _ _ _ _) (fun p => colChain_nonneg _ _ _ _ _),
        ← cellWeight_add (C := Function.uncurry (colChain y a' c.succ))
          (D := Function.uncurry (colChain y₁ a' b') + Function.uncurry (colChain y₂ c.succ b')) _
          (fun p => colChain_nonneg _ _ _ _ _)
          (fun p => add_nonneg (colChain_nonneg _ _ _ _ _) (colChain_nonneg _ _ _ _ _)),
        hchain, colChain_insertPoint_predAbove, cellWeight_mergeWeight]
    rw [if_pos hβ, if_pos he1, ← Finsupp.single_neg]
    congr 1
    · rw [insertPoint_mul_swap, mul_assoc, mul_assoc, ← mul_assoc (Equiv.swap a' c.succ),
        swap_mul_swap_mul_swap_of_ne ha hb (Fin.succAbove_right_injective.ne hab)]
    · rw [← neg_mul, ← hsign, ← hW]
      ring
  · have hzero : (colSign A S'.sign y a' c.succ * W (Function.uncurry (colChain y a' c.succ))) *
        ((colSign A S'.sign y₁ a' b' *
            if InOpenArc a' b' c.succ then W (Function.uncurry (colChain y₁ a' b')) else 0) *
          (colSign A S'.sign y₂ c.succ b' * W (Function.uncurry (colChain y₂ c.succ b')))) = 0 := by
      by_cases hI : InOpenArc a' b' c.succ
      · by_cases e₀ : a' ≠ c.succ ∧ EmptyAt y a' c.succ
        · by_cases e₁ : a' ≠ b' ∧ EmptyAt y₁ a' b'
          · by_cases e₂ : c.succ ≠ b' ∧ EmptyAt y₂ c.succ b'
            · obtain ⟨he, hin⟩ := hi.1 (h3.1 ⟨e₀.2, hI, e₁.2, e₂.2⟩)
              exact absurd ⟨⟨Fin.succAbove_right_injective.ne_iff.1 e₁.1, he⟩, hc.2 hin⟩ hR
            · rw [show colSign A S'.sign y₂ c.succ b' = 0 from dif_neg e₂]
              simp
          · rw [show colSign A S'.sign y₁ a' b' = 0 from dif_neg e₁]
            simp
        · rw [show colSign A S'.sign y a' c.succ = 0 from dif_neg e₀]
          simp
      · simp [hI]
    rw [hzero, Finsupp.single_zero]
    by_cases he1 : colChain x a b c j = 1
    · rw [show colSign A S.sign x a b = 0 from dif_neg fun h => hR ⟨h, he1⟩, zero_mul,
        Finsupp.single_zero, neg_zero]
    · rw [if_neg he1, mul_zero, Finsupp.single_zero, neg_zero]

/-- **The rectangles through the deleted point**, for signs that restrict along it. -/
theorem rectCount_three_comp_insertState {c j : Fin n} {S : SignAssignment n}
    {S' : SignAssignment (n + 1)}
    (hS : IsSignRestrictionThrough c.succ j.succ S.sign S'.sign)
    (w : Fin (n + 1) × Fin (n + 1) → A) :
    blockOp S' w (c.succ, j.succ) (0, 0, 0, 1) ∘ₗ blockOp S' w (c.succ, j.succ) (1, 0, 1, 0) ∘ₗ
        blockOp S' w (c.succ, j.succ) (0, 1, 0, 0) ∘ₗ insertState A c j =
      -(insertState A c j ∘ₗ rectCount S (fun r =>
        if r.rect.chain (c, j) = 1 then cellWeight (mergeWeight c j w) r.rect.chain else 0)) := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, LinearMap.neg_apply, Finsupp.lsingle_apply, insertState,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  rw [rectCount_first_single S' w (insertPoint_apply_self _ _ x),
    rectCount_single_columns S _ x (fun a b => if colChain x a b c j = 1
      then cellWeight (mergeWeight c j w) (Function.uncurry (colChain x a b)) else 0)
      (fun a b hab h => by rw [chain_ofCols_eq]; rfl)]
  have hsm : ∀ (z : Equiv.Perm (Fin (n + 1))) (α : A),
      Finsupp.single z α = α • Finsupp.single z 1 := fun z α => by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [map_sum, map_sum, Finsupp.mapDomain_finsetSum, ← sum_neg_distrib,
    Fin.sum_univ_succAbove _ c.succ]
  rw [show colSign A S'.sign (insertPoint c.succ j.succ x) c.succ c.succ = 0 from
    dif_neg fun h => h.1 rfl, zero_mul, Finsupp.single_zero, map_zero, map_zero, zero_add]
  refine sum_congr rfl fun a _ => ?_
  have hy₁ : (insertPoint c.succ j.succ x * Equiv.swap (c.succ.succAbove a) c.succ)
      (c.succ.succAbove a) = j.succ := by rw [mul_swap_apply_left, insertPoint_apply_self]
  rw [hsm, map_smul, map_smul, rectCount_second_single S' w hy₁, map_sum, smul_sum,
    Finsupp.mapDomain_finsetSum, ← sum_neg_distrib, Fin.sum_univ_succAbove _ c.succ]
  have hnI : ¬ InOpenArc (c.succ.succAbove a) c.succ c.succ := fun h => by
    simp only [InOpenArc, Fin.lt_def] at h
    omega
  rw [if_neg hnI, mul_zero, Finsupp.single_zero, map_zero, smul_zero, zero_add]
  refine sum_congr rfl fun b _ => ?_
  rw [hsm, map_smul, rectCount_third_single S' w (b₀ := c.succ.succAbove b)
    (by rw [mul_swap_apply_right, hy₁]), Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul,
    smul_eq_mul, Finsupp.mapDomain_single]
  exact single_three_eq hS w x a b

/-- **Deleting a lattice point.**  On the states through the point, the rectangles away from the
block minus `t` times the composite through the point are the weighted boundary of the merged
grid with the weight `t` at the centre. -/
theorem blockCount_comp_insertState {c j : Fin n} {S : SignAssignment n}
    {S' : SignAssignment (n + 1)} (hS : IsSignRestriction c.succ j.succ S.sign S'.sign)
    (hS₁ : IsSignRestrictionThrough c.succ j.succ S.sign S'.sign)
    (w : Fin (n + 1) × Fin (n + 1) → A) (t : A) :
    (blockOp S' w (c.succ, j.succ) 0 -
        t • (blockOp S' w (c.succ, j.succ) (0, 0, 0, 1) ∘ₗ
          blockOp S' w (c.succ, j.succ) (1, 0, 1, 0) ∘ₗ
            blockOp S' w (c.succ, j.succ) (0, 1, 0, 0))) ∘ₗ insertState A c j =
      insertState A c j ∘ₗ
        weightedBoundary S (Function.update (mergeWeight c j w) (c, j) t) := by
  have hsplit : (fun r : EmptyRectB n =>
      cellWeight (Function.update (mergeWeight c j w) (c, j) t) r.rect.chain) =
      (fun r => if r.rect.chain (c, j) = 0 then cellWeight (mergeWeight c j w) r.rect.chain
        else 0) +
      t • (fun r => if r.rect.chain (c, j) = 1 then cellWeight (mergeWeight c j w) r.rect.chain
        else 0) := by
    funext r
    rw [cellWeight_update (mergeWeight_self c j w)]
    rcases r.rect.chain_eq_zero_or_eq_one (c, j) with h | h <;> simp [h]
  rw [weightedBoundary, hsplit, rectCount_add, rectCount_smul, LinearMap.sub_comp,
    LinearMap.smul_comp, LinearMap.comp_assoc, LinearMap.comp_assoc,
    rectCount_three_comp_insertState hS₁, rectCount_zero_comp_insertState hS,
    LinearMap.comp_add, LinearMap.comp_smul]
  module

end Grid
