/-
Deleting a block from a weighted grid with blocks.
-/
import Canon.Lemmas.Dowlin.BlockGrid
import Canon.Lemmas.Dowlin.DeletePoint

/-!
# Deleting a block

For a weighted grid with `m + 1` blocks none of which sits on the first horizontal or vertical
circle, deleting the two lines through the block `j` gives a weighted grid with `m` blocks
(`Dowlin.BlockGrid.delete`): the weights of merged cells multiply and the centre gets the weight
`-2`.  Merging commutes with the weights of the other blocks
(`Dowlin.BlockGrid.mergeWeight_weightAt`).

## Main declarations

* `Dowlin.BlockGrid.IsInterior`, `Dowlin.BlockGrid.delete`, `Dowlin.BlockGrid.isInterior_delete`.
* `Dowlin.BlockGrid.mergeWeight_weightAt`.
-/

open Finset Function Grid

namespace Dowlin

variable {A B : Type*} [CommRing A] [CommRing B] {n m : ℕ}

/-- The circle before a circle other than the first, as a number. -/
theorem val_predCircle {i : Fin n} (h : (i : ℕ) ≠ 0) : (predCircle i : ℕ) = i - 1 := by
  have h' := coe_finRotate_eq (predCircle i)
  rw [predCircle, Equiv.apply_symm_apply] at h'
  have hi := i.isLt
  rw [predCircle]
  split_ifs at h' <;> omega

/-- The merge of two neighbouring circles, as a number. -/
theorem val_predAbove (a : Fin n) (x : Fin (n + 1)) :
    (a.predAbove x : ℕ) = if (x : ℕ) ≤ a then (x : ℕ) else x - 1 := by
  by_cases h : a.castSucc < x
  · simp only [Fin.predAbove, h, dif_pos, Fin.val_pred]
    simp only [Fin.lt_def, Fin.val_castSucc] at h
    rw [if_neg (by omega)]
  · simp only [Fin.predAbove, h, dif_neg, not_false_eq_true, Fin.coe_castPred]
    simp only [Fin.lt_def, Fin.val_castSucc] at h
    rw [if_pos (by omega)]

/-- The lattice point `z` has its four cells apart from the merged lines at `(a.succ, b.succ)`
and from the first circles. -/
structure Apart (a b : Fin n) (z : Fin (n + 1) × Fin (n + 1)) : Prop where
  col : (0 < (z.1 : ℕ) ∧ (z.1 : ℕ) < a) ∨ (a : ℕ) + 3 ≤ z.1
  row : (0 < (z.2 : ℕ) ∧ (z.2 : ℕ) < b) ∨ (b : ℕ) + 3 ≤ z.2

/-- The image of a lattice point after merging. -/
def mergePoint (a b : Fin n) (z : Fin (n + 1) × Fin (n + 1)) : Fin n × Fin n :=
  (a.predAbove z.1, b.predAbove z.2)

/-- Away from the merged lines merging commutes with stepping back. -/
theorem predCircle_predAbove {a : Fin n} {i : Fin (n + 1)}
    (h : (0 < (i : ℕ) ∧ (i : ℕ) < a) ∨ (a : ℕ) + 3 ≤ i) :
    predCircle (a.predAbove i) = a.predAbove (predCircle i) := by
  have h1 : (a.predAbove i : ℕ) ≠ 0 := by rw [val_predAbove]; split_ifs <;> omega
  apply Fin.ext
  rw [val_predCircle h1, val_predAbove, val_predAbove, val_predCircle (by omega)]
  split_ifs <;> omega

/-- Away from the merged lines merging is one to one. -/
theorem eq_of_predAbove_eq_away {a : Fin n} {i x : Fin (n + 1)}
    (h : (i : ℕ) < a ∨ (a : ℕ) + 2 ≤ i) (e : a.predAbove x = a.predAbove i) : x = i := by
  have e' := congrArg (fun y : Fin n => (y : ℕ)) e
  simp only [val_predAbove] at e'
  apply Fin.ext
  split_ifs at e' <;> omega

namespace Apart

variable {a b : Fin n} {z : Fin (n + 1) × Fin (n + 1)} (h : Apart a b z)
include h

/-- The multiplicities at the point of a chain read on merged cells. -/
theorem blockMult_merge (C : Fin n × Fin n → ℤ) :
    blockMult z (fun p => C (a.predAbove p.1, b.predAbove p.2)) =
      blockMult (mergePoint a b z) C := by
  simp only [blockMult, mergePoint, predCircle_predAbove h.col, predCircle_predAbove h.row]

/-- The weights of the point do not meet the merged block. -/
theorem offBlock_cornerWeight (v : B × B × B × B) :
    offBlock (cornerWeight z v) (a.succ, b.succ) = cornerWeight z v := by
  funext x
  simp only [offBlock, mem_insert, mem_singleton, predCircle_succ]
  split_ifs with hx
  · have hc := val_predCircle (i := z.1) (by have := h.col; omega)
    have hr := val_predCircle (i := z.2) (by have := h.row; omega)
    have hcol := h.col
    have hrow := h.row
    simp only [Prod.ext_iff, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at hx
    simp only [cornerWeight, Prod.ext_iff, Fin.ext_iff]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · rfl

/-- **Merging the weights of the point.** -/
theorem mergeWeight_cornerWeight (hn : 2 ≤ n) (v : B × B × B × B) :
    mergeWeight a b (cornerWeight z v) = cornerWeight (mergePoint a b z) v := by
  funext q
  have key := fun C => cellWeight_mergeWeight a b (cornerWeight z v) (C : Fin n × Fin n → ℤ)
  have hc : ∀ (w : Fin n × Fin n → B) (p : Fin n × Fin n),
      cellWeight w (Pi.single p 1) = w p := by
    intro w p
    rw [cellWeight, Fintype.prod_eq_single p fun x hx => by simp [hx]]
    simp
  rw [← hc (mergeWeight a b (cornerWeight z v)) q, ← hc (cornerWeight (mergePoint a b z) v) q,
    ← key, h.offBlock_cornerWeight, cellWeight_cornerWeight (by omega), h.blockMult_merge,
    cellWeight_cornerWeight hn]

end Apart

/-- Merging multiplies factor by factor. -/
theorem mergeWeight_mul (a b : Fin n) (w w' : Fin (n + 1) × Fin (n + 1) → B) :
    mergeWeight a b (w * w') = mergeWeight a b w * mergeWeight a b w' := by
  funext q
  rw [Pi.mul_apply, mergeWeight, mergeWeight, mergeWeight, ← prod_mul_distrib]
  refine prod_congr rfl fun p _ => ?_
  simp only [offBlock, Pi.mul_apply]
  split_ifs <;> simp

/-- Merging multiplies products. -/
theorem mergeWeight_prod {α : Type*} (a b : Fin n) (s : Finset α)
    (w : α → Fin (n + 1) × Fin (n + 1) → B) :
    mergeWeight a b (∏ t ∈ s, w t) = ∏ t ∈ s, mergeWeight a b (w t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    funext q
    simp [mergeWeight, offBlock]
  | insert t s ht ih => rw [prod_insert ht, prod_insert ht, mergeWeight_mul, ih]

/-- Merging the weights at the merged point itself leaves nothing. -/
theorem mergeWeight_cornerWeight_self (a b : Fin n) (v : B × B × B × B) :
    mergeWeight a b (cornerWeight (a.succ, b.succ) v) = 1 := by
  funext q
  refine prod_eq_one fun p _ => ?_
  simp only [offBlock, cornerWeight, predCircle_succ, mem_insert, mem_singleton, Prod.ext_iff]
  split_ifs <;> simp_all

namespace BlockGrid

/-- No block is on the first horizontal or vertical circle. -/
def IsInterior (G : BlockGrid A n m) : Prop :=
  ∀ t, 0 < ((G.point t).1 : ℕ) ∧ 0 < ((G.point t).2 : ℕ)

variable {G : BlockGrid A (n + 1) (m + 1)} {a b : Fin n} {j : Fin (m + 1)}
  (hj : G.point j = (a.succ, b.succ)) (hG : G.IsInterior)

include hj hG in
/-- The other blocks are apart from the deleted one. -/
theorem apart (i : Fin m) : Apart a b (G.point (j.succAbove i)) := by
  have hr := G.rows_disjoint _ j (Fin.succAbove_ne j i)
  have hc := G.cols_disjoint _ j (Fin.succAbove_ne j i)
  obtain ⟨h1, h2⟩ := hG (j.succAbove i)
  rw [hj] at hr hc
  simp only [pointRows, pointCols, disjoint_insert_left, disjoint_singleton_left, mem_insert,
    mem_singleton, Fin.ext_iff, val_predCircle h1.ne', val_predCircle h2.ne', Fin.val_succ,
    val_predCircle (show ((a.succ : Fin (n + 1)) : ℕ) ≠ 0 by simp),
    val_predCircle (show ((b.succ : Fin (n + 1)) : ℕ) ≠ 0 by simp)] at hr hc
  constructor <;> omega

/-- **Deleting the block `j`.** -/
def delete (hj : G.point j = (a.succ, b.succ)) (hG : G.IsInterior) (hn : 2 ≤ n) :
    BlockGrid A n m where
  point i := mergePoint a b (G.point (j.succAbove i))
  weight := update (mergeWeight a b G.weight) (a, b) (-2)
  two_le := hn
  rows_disjoint i i' hii := by
    have h := G.rows_disjoint _ _ ((Fin.succAbove_right_injective (p := j)).ne hii)
    have h1 := apart hj hG i
    have h2 := apart hj hG i'
    simp only [pointRows, mergePoint, predCircle_predAbove h1.row, predCircle_predAbove h2.row,
      disjoint_insert_left, disjoint_singleton_left, mem_insert, mem_singleton] at h ⊢
    have p1 := val_predCircle (i := (G.point (j.succAbove i)).2) (by have := h1.row; omega)
    have p2 := val_predCircle (i := (G.point (j.succAbove i')).2) (by have := h2.row; omega)
    have := h1.row
    have := h2.row
    simp only [Fin.ext_iff, val_predAbove] at h ⊢
    split_ifs <;> omega
  cols_disjoint i i' hii := by
    have h := G.cols_disjoint _ _ ((Fin.succAbove_right_injective (p := j)).ne hii)
    have h1 := apart hj hG i
    have h2 := apart hj hG i'
    simp only [pointCols, mergePoint, predCircle_predAbove h1.col, predCircle_predAbove h2.col,
      disjoint_insert_left, disjoint_singleton_left, mem_insert, mem_singleton] at h ⊢
    have p1 := val_predCircle (i := (G.point (j.succAbove i)).1) (by have := h1.col; omega)
    have p2 := val_predCircle (i := (G.point (j.succAbove i')).1) (by have := h2.col; omega)
    have := h1.col
    have := h2.col
    simp only [Fin.ext_iff, val_predAbove] at h ⊢
    split_ifs <;> omega
  weight_block i := by
    funext q
    have hA := apart hj hG i
    by_cases hq : q ∈ ({mergePoint a b (G.point (j.succAbove i)),
        (predCircle (mergePoint a b (G.point (j.succAbove i))).1,
          predCircle (mergePoint a b (G.point (j.succAbove i))).2),
        (predCircle (mergePoint a b (G.point (j.succAbove i))).1,
          (mergePoint a b (G.point (j.succAbove i))).2),
        ((mergePoint a b (G.point (j.succAbove i))).1,
          predCircle (mergePoint a b (G.point (j.succAbove i))).2)} : Finset (Fin n × Fin n))
    · simp only [offBlock, if_pos hq]
      set z := G.point (j.succAbove i) with hz
      have p1 := val_predCircle (i := z.1) (by have := hA.col; omega)
      have p2 := val_predCircle (i := z.2) (by have := hA.row; omega)
      have hcol := hA.col
      have hrow := hA.row
      obtain ⟨x, hx, hxq⟩ : ∃ x ∈ ({z, (predCircle z.1, predCircle z.2), (predCircle z.1, z.2),
          (z.1, predCircle z.2)} : Finset (Fin (n + 1) × Fin (n + 1))),
          mergePoint a b x = q := by
        simp only [mergePoint, predCircle_predAbove hA.col, predCircle_predAbove hA.row,
          mem_insert, mem_singleton] at hq ⊢
        rcases hq with rfl | rfl | rfl | rfl
        · exact ⟨z, .inl rfl, rfl⟩
        · exact ⟨_, .inr (.inl rfl), rfl⟩
        · exact ⟨_, .inr (.inr (.inl rfl)), rfl⟩
        · exact ⟨_, .inr (.inr (.inr rfl)), rfl⟩
      subst hxq
      have hG1 : G.weight x = 1 := by
        have := congrFun (G.weight_block (j.succAbove i)) x
        rw [offBlock, if_pos hx] at this
        exact this.symm
      simp only [mem_insert, mem_singleton, Prod.ext_iff, Fin.ext_iff] at hx
      rw [update_of_ne (by
          simp only [mergePoint, ne_eq, Prod.ext_iff, Fin.ext_iff, val_predAbove]
          split_ifs <;> omega), mergeWeight, prod_eq_one]
      intro p hp
      simp only [mem_filter, mem_univ, true_and, mergePoint, Prod.mk.injEq] at hp
      have hp1 := eq_of_predAbove_eq_away (by omega) hp.1
      have hp2 := eq_of_predAbove_eq_away (by omega) hp.2
      rw [show p = x from Prod.ext hp1 hp2, offBlock, hG1, ite_self]
    · simp [offBlock, hq]

include hj hG in
/-- The deleted grid has no block on the first circles. -/
theorem isInterior_delete (hn : 2 ≤ n) : (G.delete hj hG hn).IsInterior := by
  intro i
  have h := apart hj hG i
  have hc := h.col
  have hr := h.row
  simp only [delete, mergePoint, val_predAbove]
  split_ifs <;> omega

include hj hG in
/-- **Merging the weights of a choice gives the weights of the deleted grid.** -/
theorem mergeWeight_weightAt (hn : 2 ≤ n) (φ : A →+* B) (μ : Fin (m + 1) → A)
    (c : Fin (m + 1) → Bool) (e : Fin (m + 1) → B) :
    update (mergeWeight a b (G.weightAt φ μ c e)) (a, b) (-2) =
      (G.delete hj hG hn).weightAt φ (μ ∘ j.succAbove) (c ∘ j.succAbove) (e ∘ j.succAbove) := by
  have h2 : φ (-2) = -2 := by rw [map_neg, map_ofNat]
  have hmap : mergeWeight a b (φ ∘ G.weight) = φ ∘ mergeWeight a b G.weight := by
    funext q
    simp only [mergeWeight, comp_apply, map_prod, offBlock, apply_ite φ, map_one]
  rw [weightAt, weightAt, mergeWeight_mul, mergeWeight_prod, Fin.prod_univ_succAbove _ j, hj,
    mergeWeight_cornerWeight_self, one_mul,
    prod_congr rfl fun i _ => (apart hj hG i).mergeWeight_cornerWeight hn _, hmap]
  have hone : ∀ i : Fin m, ∀ v : B × B × B × B,
      cornerWeight (mergePoint a b (G.point (j.succAbove i))) v (a, b) = 1 := by
    intro i v
    have hA := apart hj hG i
    have p1 := val_predCircle (i := (G.point (j.succAbove i)).1) (by have := hA.col; omega)
    have hcol := hA.col
    simp only [cornerWeight, mergePoint, predCircle_predAbove hA.col, Prod.ext_iff, Fin.ext_iff,
      val_predAbove, p1]
    rw [if_neg ?_, if_neg ?_, if_neg ?_, if_neg ?_] <;> split_ifs <;> omega
  funext q
  by_cases hq : q = (a, b)
  · subst hq
    simp [delete, Finset.prod_apply, hone, h2]
  · simp [delete, hq, Finset.prod_apply]

end BlockGrid

end Dowlin
