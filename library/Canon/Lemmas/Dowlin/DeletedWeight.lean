/-
The weights after a destabilisation at a lattice point.
-/
import Canon.Lemmas.Dowlin.BlockOps
import Canon.Lemmas.Dowlin.VertexDegree
import Canon.Lemmas.Dowlin.DeletePoint
import Mathlib.Algebra.MvPolynomial.Nilpotent

/-!
# The weights after a destabilisation

At the lattice point `(c.succ, j.succ)` let the row `Grid.blockRow j up` have all its weights
outside the block invertible, with product the inverse of `zi`.  Destabilisation deletes the two
lines through the point, gives the merged cell at it the weight `Grid.cutCentre` and splits off the
pair `Grid.cutFirst`, `Grid.cutSecond`.  Everything commutes with a change of rings, and for
homogeneous weights of a grid of degrees whose row has all its degree in the block everything is
homogeneous, the merged weights for `Grid.deleteRowDegree`.

## Main declarations

* `Grid.blockRow`, `Grid.blockCol`, `Grid.cutFirst`, `Grid.cutSecond`, `Grid.cutCentre`,
  `Grid.deletedWeight`.
* `Grid.isHomogeneous_cutFirst`, `Grid.isHomogeneous_cutSecond`,
  `Grid.isHomogeneous_deletedWeight`, `Grid.isUnit_deletedWeight`.
-/

open Finset MvPolynomial

namespace Grid

variable {n : ℕ} {A : Type*} [CommRing A]

/-- The upper row of cells at `(c.succ, j.succ)` for `true`, the lower one for `false`. -/
def blockRow (j : Fin n) (up : Bool) : Fin (n + 1) :=
  cond up j.succ j.castSucc

/-- The left column of cells at `(c.succ, j.succ)` for `true`, the right one for `false`. -/
def blockCol (c : Fin n) (up : Bool) : Fin (n + 1) :=
  cond up c.castSucc c.succ

/-- The row is one of the two rows of the block. -/
theorem blockRow_eq_or (j : Fin n) (up : Bool) :
    blockRow j up = j.castSucc ∨ blockRow j up = j.succ := by
  cases up <;> simp [blockRow]

/-- Skipping one row of the block leads to the other. -/
theorem succAbove_blockRow (j : Fin n) (up : Bool) :
    (blockRow j up).succAbove j = blockRow j (!up) := by
  cases up <;> simp [blockRow]

variable (c j : Fin n) (w : Fin (n + 1) × Fin (n + 1) → A)

/-- The cells of the block are left out by `Grid.offBlock`. -/
theorem offBlock_succ_apply (p : Fin (n + 1) × Fin (n + 1)) :
    offBlock w (c.succ, j.succ) p =
      if (p.1 = c.castSucc ∨ p.1 = c.succ) ∧ (p.2 = j.castSucc ∨ p.2 = j.succ) then 1 else w p := by
  refine if_congr ?_ rfl rfl
  simp only [predCircle_succ, mem_insert, mem_singleton, Prod.ext_iff]
  tauto

variable (up : Bool) (zi : A)

/-- The scalar of degree that of the cell in the row to be deleted and the first column. -/
def cutFirst : A :=
  w (blockCol c up, blockRow j up) * rowProd (c.succ, j.succ) w (blockRow j up) -
    w (blockCol c (!up), blockRow j (!up)) * colProd (c.succ, j.succ) w (blockCol c (!up))

/-- The second scalar of the pair. -/
def cutSecond : A :=
  w (blockCol c (!up), blockRow j up) -
    w (blockCol c up, blockRow j (!up)) * zi * colProd (c.succ, j.succ) w (blockCol c up)

/-- The weight of the merged cell at the point. -/
def cutCentre : A :=
  w (blockCol c up, blockRow j (!up)) * zi * w (blockCol c (!up), blockRow j (!up))

/-- The weights of the destabilised grid. -/
def deletedWeight : Fin n × Fin n → A :=
  Function.update (mergeWeight c j w) (c, j) (cutCentre c j w up zi)

variable {B : Type*} [CommRing B] (φ : A →+* B)

/-- A change of rings commutes with `offBlock`. -/
theorem map_offBlock_succ (p : Fin (n + 1) × Fin (n + 1)) :
    φ (offBlock w (c.succ, j.succ) p) = offBlock (φ ∘ w) (c.succ, j.succ) p := by
  simp [offBlock, apply_ite φ]

/-- A change of rings commutes with the products of the rows. -/
theorem map_rowProd_succ (i : Fin (n + 1)) :
    φ (rowProd (c.succ, j.succ) w i) = rowProd (c.succ, j.succ) (φ ∘ w) i := by
  simp [rowProd, map_prod, map_offBlock_succ]

/-- A change of rings commutes with the products of the columns. -/
theorem map_colProd_succ (i : Fin (n + 1)) :
    φ (colProd (c.succ, j.succ) w i) = colProd (c.succ, j.succ) (φ ∘ w) i := by
  simp [colProd, map_prod, map_offBlock_succ]

/-- A change of rings commutes with the first scalar. -/
theorem map_cutFirst : φ (cutFirst c j w up) = cutFirst c j (φ ∘ w) up := by
  simp [cutFirst, map_rowProd_succ, map_colProd_succ]

/-- A change of rings commutes with the second scalar. -/
theorem map_cutSecond : φ (cutSecond c j w up zi) = cutSecond c j (φ ∘ w) up (φ zi) := by
  simp [cutSecond, map_colProd_succ]

/-- A change of rings commutes with the deleted weights. -/
theorem map_deletedWeight (q : Fin n × Fin n) :
    φ (deletedWeight c j w up zi q) = deletedWeight c j (φ ∘ w) up (φ zi) q := by
  by_cases h : q = (c, j)
  · subst h
    simp [deletedWeight, cutCentre]
  · simp [deletedWeight, Function.update_of_ne h, mergeWeight, map_prod, map_offBlock_succ]

variable {c j w up zi}

/-- The deleted weight away from the centre: the product of the merged cells. -/
theorem deletedWeight_of_ne {q : Fin n × Fin n} (hq : q ≠ (c, j)) :
    deletedWeight c j w up zi q = ∏ p ∈ univ.filter (fun p : Fin (n + 1) × Fin (n + 1) =>
      (c.predAbove p.1, j.predAbove p.2) = q), w p := by
  rw [deletedWeight, Function.update_of_ne hq, mergeWeight]
  refine prod_congr rfl fun p hp => ?_
  rw [offBlock_succ_apply, if_neg]
  rintro ⟨h1, h2⟩
  refine hq ((mem_filter.1 hp).2.symm.trans (Prod.ext ?_ ?_))
  · exact (predAbove_eq_self_iff c _).2 h1
  · exact (predAbove_eq_self_iff j _).2 h2

/-- The deleted weight at the centre. -/
theorem deletedWeight_self : deletedWeight c j w up zi (c, j) = cutCentre c j w up zi := by
  rw [deletedWeight, Function.update_self]

/-! ### Degrees -/

section Degree

variable {d : Fin (n + 1) × Fin (n + 1) → ℕ} (h : IsCrossingless d)
  (hr : d (c.castSucc, blockRow j up) + d (c.succ, blockRow j up) = 2)

include h in
/-- The degrees of the two cells of the row add up to two, in either order. -/
theorem add_blockCol_eq {up' : Bool} {r : Fin (n + 1)}
    (hr : d (c.castSucc, r) + d (c.succ, r) = 2) :
    d (blockCol c up', r) + d (blockCol c (!up'), r) = 2 := by
  have := h.row_sum r
  cases up' <;> simp [blockCol] <;> omega

include h hr in
/-- The weights outside the block in the deleted row are units. -/
theorem isUnit_rowProd (hu : ∀ p, d p = 0 → IsUnit (w p)) :
    IsUnit (rowProd (c.succ, j.succ) w (blockRow j up)) := by
  refine IsUnit.prod_iff.2 fun l _ => ?_
  rw [offBlock_succ_apply]
  split_ifs with hl
  · exact isUnit_one
  · refine hu _ (h.eq_zero_of_row hr (fun e => hl ⟨Or.inl e, blockRow_eq_or j up⟩)
      fun e => hl ⟨Or.inr e, blockRow_eq_or j up⟩)

variable {σ : Type*} {K : Type*} [Field K] {w : Fin (n + 1) × Fin (n + 1) → MvPolynomial σ K}
  {zi : MvPolynomial σ K}

omit [CommRing A] in
/-- A unit is a constant, homogeneous of degree zero. -/
theorem isHomogeneous_of_isUnit {z : MvPolynomial σ K} (hz : IsUnit z) : z.IsHomogeneous 0 := by
  obtain ⟨r, -, rfl⟩ := (isUnit_iff_eq_C_of_isReduced).1 hz
  exact isHomogeneous_C σ r

include h in
/-- A column, outside the block, has the degree that is left. -/
theorem isHomogeneous_colProd (hw : ∀ p, (w p).IsHomogeneous (d p)) (b : Bool) :
    ∃ k, k + (d (blockCol c b, j.castSucc) + d (blockCol c b, j.succ)) = 2 ∧
      (colProd (c.succ, j.succ) w (blockCol c b)).IsHomogeneous k := by
  refine ⟨∑ y, if y = j.castSucc ∨ y = j.succ then 0 else d (blockCol c b, y), ?_, ?_⟩
  · have hne : j.castSucc ≠ j.succ := ne_of_lt Fin.castSucc_lt_succ
    rw [← h.col_sum (blockCol c b), ← sum_pair (f := fun y => d (blockCol c b, y)) hne,
      ← sum_filter_not_add_sum_filter univ (fun y => y = j.castSucc ∨ y = j.succ) (fun y =>
        d (blockCol c b, y)), sum_filter]
    congr 1
    · exact sum_congr rfl fun y _ => by split_ifs <;> simp_all
    · refine sum_congr ?_ fun _ _ => rfl
      ext y
      simp
  · refine IsHomogeneous.prod _ _ _ fun y _ => ?_
    have hb : blockCol c b = c.castSucc ∨ blockCol c b = c.succ := by cases b <;> simp [blockCol]
    rw [offBlock_succ_apply]
    simp only [hb, true_and]
    split_ifs
    · exact isHomogeneous_one σ K
    · exact hw _

include h hr in
/-- **The first scalar is homogeneous** of the degree of the cell in the deleted row. -/
theorem isHomogeneous_cutFirst (hw : ∀ p, (w p).IsHomogeneous (d p))
    (hu : ∀ p, d p = 0 → IsUnit (w p)) :
    (cutFirst c j w up).IsHomogeneous (d (blockCol c up, blockRow j up)) := by
  obtain ⟨k, hk, hk'⟩ := isHomogeneous_colProd (c := c) (j := j) h hw (!up)
  have := add_blockCol_eq (c := c) (up' := up) h hr
  refine IsHomogeneous.sub ?_ ?_
  · simpa using (hw (blockCol c up, blockRow j up)).mul
      (isHomogeneous_of_isUnit (isUnit_rowProd h hr hu))
  · have e : d (blockCol c (!up), blockRow j (!up)) + k = d (blockCol c up, blockRow j up) := by
      cases up <;> simp [blockRow, blockCol] at * <;> omega
    exact e ▸ (hw (blockCol c (!up), blockRow j (!up))).mul hk'

include h hr in
/-- **The second scalar is homogeneous** of the complementary degree. -/
theorem isHomogeneous_cutSecond (hw : ∀ p, (w p).IsHomogeneous (d p)) (hzi : IsUnit zi) :
    (cutSecond c j w up zi).IsHomogeneous (2 - d (blockCol c up, blockRow j up)) := by
  obtain ⟨k, hk, hk'⟩ := isHomogeneous_colProd (c := c) (j := j) h hw up
  have := add_blockCol_eq (c := c) (up' := up) h hr
  refine IsHomogeneous.sub ?_ ?_
  · rw [show 2 - d (blockCol c up, blockRow j up) = d (blockCol c (!up), blockRow j up) by omega]
    exact hw _
  · have e : d (blockCol c up, blockRow j (!up)) + 0 + k =
        2 - d (blockCol c up, blockRow j up) := by
      cases up <;> simp [blockRow, blockCol] at * <;> omega
    exact e ▸ ((hw (blockCol c up, blockRow j (!up))).mul (isHomogeneous_of_isUnit hzi)).mul hk'

include h hr in
/-- **The deleted weights are homogeneous** for the merged degrees. -/
theorem isHomogeneous_deletedWeight (hw : ∀ p, (w p).IsHomogeneous (d p)) (hzi : IsUnit zi)
    (q : Fin n × Fin n) :
    (deletedWeight c j w up zi q).IsHomogeneous (deleteRowDegree c (blockRow j up) d q) := by
  rw [deleteRowDegree_apply h (blockRow_eq_or j up) hr]
  by_cases hq : q = (c, j)
  · subst hq
    rw [deletedWeight_self, sum_eq_zero, zero_add, if_pos rfl, succAbove_blockRow]
    · have e : d (blockCol c up, blockRow j (!up)) + 0 + d (blockCol c (!up), blockRow j (!up)) =
          d (c.castSucc, blockRow j (!up)) + d (c.succ, blockRow j (!up)) := by
        cases up <;> simp [blockCol, add_comm]
      exact e ▸ ((hw (blockCol c up, blockRow j (!up))).mul (isHomogeneous_of_isUnit hzi)).mul
        (hw (blockCol c (!up), blockRow j (!up)))
    · intro p hp
      simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq] at hp
      exact if_pos ⟨(predAbove_eq_self_iff c _).1 hp.1, (predAbove_eq_self_iff j _).1 hp.2⟩
  · rw [deletedWeight_of_ne hq, if_neg hq, add_zero]
    refine IsHomogeneous.prod _ _ _ fun p hp => ?_
    rw [if_neg]
    · exact hw p
    · rintro ⟨h1, h2⟩
      exact hq ((mem_filter.1 hp).2.symm.trans
        (Prod.ext ((predAbove_eq_self_iff c _).2 h1) ((predAbove_eq_self_iff j _).2 h2)))

include h hr in
/-- The deleted weights of degree zero are units. -/
theorem isUnit_deletedWeight (hu : ∀ p, d p = 0 → IsUnit (w p)) (hzi : IsUnit zi)
    (q : Fin n × Fin n) (hq : deleteRowDegree c (blockRow j up) d q = 0) :
    IsUnit (deletedWeight c j w up zi q) := by
  rw [deleteRowDegree_apply h (blockRow_eq_or j up) hr, add_eq_zero] at hq
  by_cases hc : q = (c, j)
  · subst hc
    rw [deletedWeight_self]
    have h2 := hq.2
    rw [if_pos rfl, succAbove_blockRow, add_eq_zero] at h2
    have hd : ∀ b, d (blockCol c b, blockRow j (!up)) = 0 := fun b => by
      cases b
      · exact h2.2
      · exact h2.1
    exact ((hu _ (hd up)).mul hzi).mul (hu _ (hd _))
  · rw [deletedWeight_of_ne hc]
    refine IsUnit.prod_iff.2 fun p hp => hu p ?_
    have h0 := sum_eq_zero_iff.1 hq.1 p hp
    rwa [if_neg] at h0
    rintro ⟨h1, h2⟩
    exact hc ((mem_filter.1 hp).2.symm.trans
      (Prod.ext ((predAbove_eq_self_iff c _).2 h1) ((predAbove_eq_self_iff j _).2 h2)))

end Degree

end Grid
