/-
The potential and the weights of the lines after deleting a lattice point.
-/
import Canon.Lemmas.Dowlin.DeletedWeight
import Canon.Lemmas.Dowlin.GridConeDelete
import Canon.Lemmas.Dowlin.GridEval
import Canon.Lemmas.Dowlin.RelationIdeal
import Canon.Lemmas.Dowlin.TildeEndgame

/-!
# The lines and the potential after deleting a point

Merging the two rows and the two columns at a lattice point and giving the centre a weight keeps
the products of the other lines, makes the merged lines the products of the centre and the lines
outside the block, and changes the potential accordingly (`Grid.potential_update_mergeWeight`).
For a grid with blocks this is what deleting a block does to the weights at which all blocks are
evaluated (`Dowlin.BlockGrid.weightAt_delete_halfSlope`).

## Main results

* `Grid.potential_update_mergeWeight`, `Grid.mul_potentialDerivative`.
* `Grid.Diagram.prod_markWeight_row`, `Grid.Diagram.prod_markWeight_col`: the lines of the marks.
* `Dowlin.BlockGrid.weightAt_delete_halfSlope`.
-/

open Finset Function MvPolynomial Dowlin

namespace Grid

section Merge

variable {n : ℕ} {A : Type} [CommRing A]

/-- A weight times its derivative is the product of its row less that of its column. -/
theorem mul_potentialDerivative (w : Fin n × Fin n → A) (v : Fin n × Fin n) :
    w v * potentialDerivative w v = (∏ x, w (x, v.2)) - ∏ y, w (v.1, y) := by
  rw [potentialDerivative, mul_sub]
  congr 1
  · rw [← mul_prod_erase univ _ (mem_univ v.1), update_self, one_mul,
      ← mul_prod_erase univ (fun x => w (x, v.2)) (mem_univ v.1)]
    refine congrArg _ (prod_congr rfl fun x hx => update_of_ne (fun e => ?_) _ _)
    exact (mem_erase.1 hx).1 (congrArg Prod.fst e)
  · rw [← mul_prod_erase univ _ (mem_univ v.2), update_self, one_mul,
      ← mul_prod_erase univ (fun y => w (v.1, y)) (mem_univ v.2)]
    refine congrArg _ (prod_congr rfl fun y hy => update_of_ne (fun e => ?_) _ _)
    exact (mem_erase.1 hy).1 (congrArg Prod.snd e)

variable {a b : Fin n}

/-- A line away from two merged ones, in numbers. -/
theorem val_away_of_ne {i : Fin (n + 1)} (h : i ≠ b.castSucc ∧ i ≠ b.succ) :
    (i : ℕ) < b ∨ (b : ℕ) + 2 ≤ i := by
  simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h
  omega

/-- The two merged lines lie over the centre, and only they. -/
theorem predAbove_ne_of_ne {i : Fin (n + 1)} (h : i ≠ b.castSucc ∧ i ≠ b.succ) :
    b.predAbove i ≠ b :=
  fun e => ((predAbove_eq_self_iff b i).1 e).elim h.1 h.2

variable (w : Fin (n + 1) × Fin (n + 1) → A)

/-- A row of a block is the product outside it times the two cells in it. -/
theorem rowProd_mul_block {i : Fin (n + 1)} (hi : i = b.castSucc ∨ i = b.succ) :
    rowProd (a.succ, b.succ) w i * (w (a.castSucc, i) * w (a.succ, i)) = ∏ x, w (x, i) := by
  have h : ∀ x, w (x, i) = offBlock w (a.succ, b.succ) (x, i) *
      ((if x = a.castSucc then w (x, i) else 1) * if x = a.succ then w (x, i) else 1) := fun x => by
    have hne : a.castSucc ≠ a.succ := Fin.castSucc_lt_succ.ne
    rw [offBlock_succ_apply]
    by_cases h1 : x = a.castSucc
    · subst h1; simp [hi, hne]
    · by_cases h2 : x = a.succ
      · subst h2; simp [hi, hne.symm]
      · simp [h1, h2]
  rw [prod_congr rfl fun x _ => h x, prod_mul_distrib, prod_mul_distrib, prod_ite_eq', prod_ite_eq',
    if_pos (mem_univ _), if_pos (mem_univ _), rowProd]

/-- A column of a block is the product outside it times the two cells in it. -/
theorem colProd_mul_block {i : Fin (n + 1)} (hi : i = a.castSucc ∨ i = a.succ) :
    colProd (a.succ, b.succ) w i * (w (i, b.castSucc) * w (i, b.succ)) = ∏ y, w (i, y) := by
  have h : ∀ y, w (i, y) = offBlock w (a.succ, b.succ) (i, y) *
      ((if y = b.castSucc then w (i, y) else 1) * if y = b.succ then w (i, y) else 1) := fun y => by
    have hne : b.castSucc ≠ b.succ := Fin.castSucc_lt_succ.ne
    rw [offBlock_succ_apply]
    by_cases h1 : y = b.castSucc
    · subst h1; simp [hi, hne]
    · by_cases h2 : y = b.succ
      · subst h2; simp [hi, hne.symm]
      · simp [h1, h2]
  rw [prod_congr rfl fun y _ => h y, prod_mul_distrib, prod_mul_distrib, prod_ite_eq', prod_ite_eq',
    if_pos (mem_univ _), if_pos (mem_univ _), colProd]

variable (k : A)

/-- The merged row: the centre times the two rows outside the block. -/
theorem prod_update_mergeWeight_row_self :
    ∏ x, update (mergeWeight a b w) (a, b) k (x, b) =
      k * (rowProd (a.succ, b.succ) w b.castSucc * rowProd (a.succ, b.succ) w b.succ) := by
  have h : ∏ x, mergeWeight a b w (x, b) =
      rowProd (a.succ, b.succ) w b.castSucc * rowProd (a.succ, b.succ) w b.succ := by
    have hf : univ.filter (fun p : Fin (n + 1) × Fin (n + 1) => b.predAbove p.2 = b) =
        univ ×ˢ ({b.castSucc, b.succ} : Finset (Fin (n + 1))) := by
      ext p
      simp [predAbove_eq_self_iff]
    rw [rowProd, rowProd, ← prod_pair (f := fun i => ∏ z, offBlock w (a.succ, b.succ) (z, i))
      Fin.castSucc_lt_succ.ne, ← prod_product_right, ← hf,
      ← prod_fiberwise _ fun p : Fin (n + 1) × Fin (n + 1) => a.predAbove p.1]
    exact prod_congr rfl fun x _ => prod_congr
      (by ext p; simp [Prod.ext_iff, and_comm]) fun _ _ => rfl
  rw [← h, ← mul_prod_erase univ _ (mem_univ a), update_self,
    ← mul_prod_erase univ (fun x => mergeWeight a b w (x, b)) (mem_univ a), mergeWeight_self,
    one_mul]
  refine congrArg _ (prod_congr rfl fun x hx => update_of_ne (fun e => ?_) _ _)
  exact (mem_erase.1 hx).1 (congrArg Prod.fst e)

/-- The merged column: the centre times the two columns outside the block. -/
theorem prod_update_mergeWeight_col_self :
    ∏ y, update (mergeWeight a b w) (a, b) k (a, y) =
      k * (colProd (a.succ, b.succ) w a.castSucc * colProd (a.succ, b.succ) w a.succ) := by
  have h : ∏ y, mergeWeight a b w (a, y) =
      colProd (a.succ, b.succ) w a.castSucc * colProd (a.succ, b.succ) w a.succ := by
    have hf : univ.filter (fun p : Fin (n + 1) × Fin (n + 1) => a.predAbove p.1 = a) =
        ({a.castSucc, a.succ} : Finset (Fin (n + 1))) ×ˢ univ := by
      ext p
      simp [predAbove_eq_self_iff]
    rw [colProd, colProd, ← prod_pair (f := fun i => ∏ z, offBlock w (a.succ, b.succ) (i, z))
      Fin.castSucc_lt_succ.ne, ← prod_product, ← hf,
      ← prod_fiberwise _ fun p : Fin (n + 1) × Fin (n + 1) => b.predAbove p.2]
    exact prod_congr rfl fun x _ => prod_congr (by ext p; simp [Prod.ext_iff]) fun _ _ => rfl
  rw [← h, ← mul_prod_erase univ _ (mem_univ b), update_self,
    ← mul_prod_erase univ (fun y => mergeWeight a b w (a, y)) (mem_univ b), mergeWeight_self,
    one_mul]
  refine congrArg _ (prod_congr rfl fun y hy => update_of_ne (fun e => ?_) _ _)
  exact (mem_erase.1 hy).1 (congrArg Prod.snd e)

/-- A row away from the merged ones keeps its product. -/
theorem prod_update_mergeWeight_row {i : Fin (n + 1)} (hi : i ≠ b.castSucc ∧ i ≠ b.succ) :
    ∏ x, update (mergeWeight a b w) (a, b) k (x, b.predAbove i) = ∏ x, w (x, i) := by
  rw [← prod_mergeWeight_row (a := a) w (val_away_of_ne hi)]
  exact prod_congr rfl fun x _ =>
    update_of_ne (fun e => predAbove_ne_of_ne hi (congrArg Prod.snd e)) _ _

/-- A column away from the merged ones keeps its product. -/
theorem prod_update_mergeWeight_col {i : Fin (n + 1)} (hi : i ≠ a.castSucc ∧ i ≠ a.succ) :
    ∏ y, update (mergeWeight a b w) (a, b) k (a.predAbove i, y) = ∏ y, w (i, y) := by
  rw [← prod_mergeWeight_col (b := b) w (val_away_of_ne hi)]
  exact prod_congr rfl fun y _ =>
    update_of_ne (fun e => predAbove_ne_of_ne hi (congrArg Prod.fst e)) _ _

/-- A cell away from the merged lines keeps its weight. -/
theorem update_mergeWeight_of_ne {p : Fin (n + 1) × Fin (n + 1)}
    (h₁ : p.1 ≠ a.castSucc ∧ p.1 ≠ a.succ) (h₂ : p.2 ≠ b.castSucc ∧ p.2 ≠ b.succ) :
    update (mergeWeight a b w) (a, b) k (a.predAbove p.1, b.predAbove p.2) = w p := by
  rw [update_of_ne fun e => predAbove_ne_of_ne h₁ (congrArg Prod.fst e), mergeWeight,
    prod_eq_single_of_mem p (by simp) fun q hq hne => absurd ?_ hne, offBlock_succ_apply,
    if_neg fun e => e.1.elim h₁.1 h₁.2]
  obtain ⟨-, hq⟩ := mem_filter.1 hq
  exact Prod.ext (eq_of_predAbove_eq_of_ne (congrArg Prod.fst hq)
      ((congrArg Prod.fst hq).trans_ne (predAbove_ne_of_ne h₁)))
    (eq_of_predAbove_eq_of_ne (congrArg Prod.snd hq)
      ((congrArg Prod.snd hq).trans_ne (predAbove_ne_of_ne h₂)))

/-- Merging undoes leaving out the upper of the merged lines. -/
theorem predAbove_succAbove_of_succ (i : Fin n) : b.predAbove (b.succ.succAbove i) = i := by
  refine Fin.succAbove_right_injective (p := b.succ) ?_
  exact ((eq_succAbove_predAbove b _).resolve_right fun h => Fin.succAbove_ne _ _ h.1).symm

/-- A sum over the lines, with the two merged ones apart. -/
theorem sum_eq_add_sum_predAbove {f : Fin (n + 1) → A} {g : Fin n → A}
    (h : ∀ i, i ≠ b.castSucc ∧ i ≠ b.succ → g (b.predAbove i) = f i) :
    ∑ i, f i = f b.succ + f b.castSucc - g b + ∑ i, g i := by
  rw [Fin.sum_univ_succAbove f b.succ, ← add_sum_erase univ _ (mem_univ b),
    ← add_sum_erase univ g (mem_univ b), Fin.succAbove_succ_self,
    sum_congr rfl fun i hi => ?_]
  · ring
  · rw [← h (b.succ.succAbove i) ⟨fun e => ?_, Fin.succAbove_ne _ _⟩,
      predAbove_succAbove_of_succ]
    rw [← Fin.succAbove_succ_self] at e
    exact (mem_erase.1 hi).1 (Fin.succAbove_right_injective e)

/-- **The potential after deleting a point.** -/
theorem potential_update_mergeWeight :
    potential w = potential (update (mergeWeight a b w) (a, b) k) +
      (∏ x, w (x, b.castSucc) + ∏ x, w (x, b.succ) -
        ∏ y, w (a.castSucc, y) - ∏ y, w (a.succ, y)) -
      k * (rowProd (a.succ, b.succ) w b.castSucc * rowProd (a.succ, b.succ) w b.succ -
        colProd (a.succ, b.succ) w a.castSucc * colProd (a.succ, b.succ) w a.succ) := by
  simp only [potential, sum_sub_distrib]
  rw [sum_eq_add_sum_predAbove (g := fun i => ∏ x, update (mergeWeight a b w) (a, b) k (x, i))
      fun i hi => prod_update_mergeWeight_row w k hi,
    sum_eq_add_sum_predAbove (g := fun i => ∏ y, update (mergeWeight a b w) (a, b) k (i, y))
      fun i hi => prod_update_mergeWeight_col w k hi]
  simp only [prod_update_mergeWeight_row_self, prod_update_mergeWeight_col_self]
  ring

end Merge

namespace Diagram

variable {n : ℕ} {k : Type*} [CommRing k] (G : Diagram n)

/-- The product of the weights in the row of an `O`. -/
theorem prod_markWeight_row (a : Fin n) : ∏ x, G.markWeight k (x, G.O a) =
    MvPolynomial.X a * (MvPolynomial.X (G.X.symm (G.O a)) + MvPolynomial.X a) := by
  have hX : G.X (G.X.symm (G.O a)) = G.O a := Equiv.apply_symm_apply _ _
  have hne : a ≠ G.X.symm (G.O a) := fun e => G.O_ne_X a (G.X.symm_apply_eq.1 e.symm)
  rw [Fintype.prod_eq_mul a (G.X.symm (G.O a)) hne fun x hx => G.markWeight_of_ne
    (fun e : G.O a = G.O x => hx.1 (G.O.injective e).symm)
    fun e : G.O a = G.X x => hx.2 (by rw [e, Equiv.symm_apply_apply]), markWeight_O]
  conv_lhs => rw [← hX, Equiv.symm_apply_apply, markWeight_X, hX, Equiv.symm_apply_apply]

/-- The product of the weights in a column. -/
theorem prod_markWeight_col (c : Fin n) : ∏ y, G.markWeight k (c, y) =
    MvPolynomial.X c * (MvPolynomial.X c + MvPolynomial.X (G.O.symm (G.X c))) := by
  rw [Fintype.prod_eq_mul (G.O c) (G.X c) (G.O_ne_X c)
    fun r hr => G.markWeight_of_ne hr.1 hr.2, markWeight_O, markWeight_X]

/-- The weights of the marks are not zero. -/
theorem markWeight_ne_zero [Nontrivial k] (p : Fin n × Fin n) : G.markWeight k p ≠ 0 := by
  intro h
  unfold markWeight at h
  split_ifs at h with hO hX
  · exact X_ne_zero _ h
  · have h' := congrArg (coeff (Finsupp.single p.1 1)) h
    rw [hX, coeff_add, coeff_X, if_pos rfl, coeff_X, if_neg, add_zero, coeff_zero] at h'
    · exact one_ne_zero h'
    · exact fun e => G.symm_O_X_ne p.1 (Finsupp.single_left_injective one_ne_zero e)
  · exact one_ne_zero h

end Diagram

end Grid

namespace Dowlin.BlockGrid

variable {A : Type} [CommRing A] [Invertible (2 : A)] {n k : ℕ} {G : BlockGrid A (n + 1) (k + 1)}
  {a b : Fin n} {j : Fin (k + 1)}

/-- Deleting a block merges the weights at which all blocks are evaluated: the values half the
slopes of the opposite choices. -/
theorem weightAt_delete_halfSlope (hj : G.point j = (a.succ, b.succ)) (hG : G.IsInterior)
    (hn : 2 ≤ n) (c : Fin (k + 1) → Bool) :
    (G.delete hj hG hn).weightAt (RingHom.id A) (G.delete hj hG hn).mid (c ∘ j.succAbove)
        (fun i => ⅟2 * (G.delete hj hG hn).slope i (!c (j.succAbove i))) =
      Function.update (Grid.mergeWeight a b (G.weightAt (RingHom.id A) G.mid c
        fun i => ⅟2 * G.slope i (!c i))) (a, b) (-2) := by
  rw [mergeWeight_weightAt hj hG hn]
  congr 1
  · funext i
    exact mid_delete hj hG hn i
  · funext i
    obtain ⟨h₁, h₂, h₃, h₄⟩ := lines_delete hj hG hn i
    simp only [Function.comp_apply]
    cases c (j.succAbove i) <;> simp [slope, h₁, h₂, h₃, h₄]

end Dowlin.BlockGrid
