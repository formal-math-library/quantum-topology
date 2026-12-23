/-
The normalised grading of a grid of degrees at a block.
-/
import Canon.Lemmas.Dowlin.MergeCrossingless
import Canon.Lemmas.Dowlin.VertexDegree

/-!
# The degree normalisation at a block

A block at the lattice point `(c.succ, j.succ)` has one mark in each of its four lines, on one of
its two diagonals: `Grid.diagonalDegree c j b d` puts them south-west and north-east for
`b = false`, north-west and south-east for `b = true`.

* The grading of the second diagonal is that of the first one, plus two on the states through
  the point.
* On the states through the point, either grading is that of the grid with the point deleted
  less `Grid.offBlockCount c j d`, the number of the other marks comparable with the point, less
  two more for the first diagonal.
* A crossingless grid with a turned block has a normalisation larger by one plus this number,
  times eight, than the grid with the point deleted.

## Main declarations

* `Grid.pointIndex`, `Grid.offBlockDegree`, `Grid.diagonalDegree`, `Grid.offBlockCount`.
* `Grid.markGrading_diagonalDegree_true`, `Grid.markGrading_insertPoint_diagonalDegree`.
* `Grid.IsTurn.exists_eq_diagonalDegree`, `Grid.IsCrossingless.markOffset_mergeDegree`.
-/

open Finset Equiv

namespace Grid

variable {n : ℕ}

/-- `1` if the cell is weakly above and to the right of the lattice point, or strictly below and
to the left of it, and `0` otherwise. -/
def pointIndex (z p : Fin n × Fin n) : ℤ :=
  (if z.1 ≤ p.1 ∧ z.2 ≤ p.2 then 1 else 0) + if p.1 < z.1 ∧ p.2 < z.2 then 1 else 0

/-- The count of a state at a cell is the sum of the indices of its points. -/
theorem quadCount_eq_sum_pointIndex (x : Equiv.Perm (Fin n)) (p : Fin n × Fin n) :
    quadCount x p = ∑ i, pointIndex (i, x i) p := rfl

variable (c j : Fin n) (d : Fin (n + 1) × Fin (n + 1) → ℕ)

/-- The degrees with the four cells at the point `(c.succ, j.succ)` left out. -/
def offBlockDegree (p : Fin (n + 1) × Fin (n + 1)) : ℕ :=
  if (p.1 = c.castSucc ∨ p.1 = c.succ) ∧ (p.2 = j.castSucc ∨ p.2 = j.succ) then 0 else d p

/-- The two cells of a diagonal of the block: south-west and north-east for `false`, north-west
and south-east for `true`. -/
def diagonalCell (b : Bool) (east : Bool) : Fin (n + 1) × Fin (n + 1) :=
  (if east then c.succ else c.castSucc, if b ^^ east then j.succ else j.castSucc)

/-- The degrees `d` outside the block, with one mark on each cell of a diagonal of the block. -/
def diagonalDegree (b : Bool) (p : Fin (n + 1) × Fin (n + 1)) : ℕ :=
  offBlockDegree c j d p +
    ((if p = diagonalCell c j b false then 1 else 0) + if p = diagonalCell c j b true then 1 else 0)

/-- The number of marks outside the block comparable with its point. -/
def offBlockCount : ℤ :=
  ∑ p, (offBlockDegree c j d p : ℤ) * pointIndex (c.succ, j.succ) p

/-- The total of a function over the diagonal degrees. -/
theorem sum_diagonalDegree (b : Bool) (F : Fin (n + 1) × Fin (n + 1) → ℤ) :
    ∑ p, (diagonalDegree c j d b p : ℤ) * F p =
      ∑ p, (offBlockDegree c j d p : ℤ) * F p +
        (F (diagonalCell c j b false) + F (diagonalCell c j b true)) := by
  simp only [diagonalDegree, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, add_mul,
    ite_mul, one_mul, zero_mul, sum_add_distrib, sum_ite_eq', mem_univ, if_true]

/-- The total of a function over the merged degrees. -/
theorem sum_mergeDegree (F : Fin n × Fin n → ℤ) :
    ∑ q, (mergeDegree c j d q : ℤ) * F q =
      ∑ p, (offBlockDegree c j d p : ℤ) * F (c.predAbove p.1, j.predAbove p.2) := by
  rw [← sum_fiberwise univ (fun p : Fin (n + 1) × Fin (n + 1) =>
    (c.predAbove p.1, j.predAbove p.2))]
  refine sum_congr rfl fun q _ => ?_
  rw [mergeDegree, Nat.cast_sum, sum_mul]
  exact sum_congr rfl fun p hp => by rw [(mem_filter.1 hp).2]; rfl

/-- A point of a state with the point of the block inserted sees a cell as the old point sees
the merged cell. -/
theorem pointIndex_succAbove (i k : Fin n) (p : Fin (n + 1) × Fin (n + 1)) :
    pointIndex (c.succ.succAbove i, j.succ.succAbove k) p =
      pointIndex (i, k) (c.predAbove p.1, j.predAbove p.2) := by
  simp only [pointIndex, Fin.le_def, Fin.lt_def, val_succAbove_eq_ite, val_predAbove_eq_ite,
    Fin.val_succ]
  split_ifs <;> omega

/-- The count of a state with an inserted point. -/
theorem quadCount_insertPoint (x : Equiv.Perm (Fin n)) (p : Fin (n + 1) × Fin (n + 1)) :
    quadCount (insertPoint c.succ j.succ x) p =
      quadCount x (c.predAbove p.1, j.predAbove p.2) + pointIndex (c.succ, j.succ) p := by
  rw [quadCount_eq_sum_pointIndex, quadCount_eq_sum_pointIndex,
    Fin.sum_univ_succAbove _ c.succ, insertPoint_apply_self, add_comm]
  simp only [insertPoint_apply_succAbove, pointIndex_succAbove]

/-- The pairs of points of a state with an inserted point. -/
theorem sum_pairs_insertPoint (x : Equiv.Perm (Fin n)) :
    ∑ a, ∑ b, (if a < b ∧ insertPoint c.succ j.succ x a < insertPoint c.succ j.succ x b
        then 1 else 0 : ℤ) =
      ∑ a, ∑ b, (if a < b ∧ x a < x b then 1 else 0) + quadCount x (c, j) := by
  rw [Fin.sum_univ_succAbove _ c.succ]
  simp only [Fin.sum_univ_succAbove _ c.succ, insertPoint_apply_self, insertPoint_apply_succAbove,
    lt_irrefl, false_and, if_false, zero_add, sum_add_distrib, Fin.succAbove_lt_succAbove_iff,
    quadCount]
  have e₁ : ∀ i : Fin n, (c.succ < c.succ.succAbove i ∧ j.succ < j.succ.succAbove (x i)) ↔
      (c < i ∧ j < x i) := fun i => by
    simp only [Fin.lt_def, val_succAbove_eq_ite, Fin.val_succ]
    split_ifs <;> omega
  have e₂ : ∀ i : Fin n, (c.succ.succAbove i < c.succ ∧ j.succ.succAbove (x i) < j.succ) ↔
      (i ≤ c ∧ x i ≤ j) := fun i => by
    simp only [Fin.lt_def, Fin.le_def, val_succAbove_eq_ite, Fin.val_succ]
    split_ifs <;> omega
  simp only [e₁, e₂]
  ring

/-- **The gradings of the two diagonals.** -/
theorem markGrading_diagonalDegree_true (x : Equiv.Perm (Fin (n + 1))) :
    markGrading (diagonalDegree c j d true) x =
      markGrading (diagonalDegree c j d false) x + if x c.succ = j.succ then 2 else 0 := by
  have key : ∀ i, pointIndex (i, x i) (c.castSucc, j.castSucc) +
      pointIndex (i, x i) (c.succ, j.succ) - pointIndex (i, x i) (c.castSucc, j.succ) -
      pointIndex (i, x i) (c.succ, j.castSucc) =
        if i = c.succ then (if x c.succ = j.succ then 2 else 0) else 0 := by
    intro i
    by_cases hi : i = c.succ
    · subst hi
      simp only [pointIndex, Fin.le_def, Fin.lt_def, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
      split_ifs <;> omega
    · rw [if_neg hi]
      have hi' : (i : ℕ) ≠ c + 1 := fun e => hi (Fin.ext e)
      simp only [pointIndex, Fin.le_def, Fin.lt_def, Fin.val_succ, Fin.val_castSucc]
      split_ifs <;> omega
  have h := Finset.sum_congr rfl fun i (_ : i ∈ univ) => key i
  simp only [sum_sub_distrib, sum_add_distrib, sum_ite_eq', mem_univ, if_true,
    ← quadCount_eq_sum_pointIndex] at h
  unfold markGrading
  rw [sum_diagonalDegree, sum_diagonalDegree]
  simp only [diagonalCell, Bool.false_eq_true, if_false, if_true, Bool.false_bne, Bool.true_bne,
    Bool.not_true, Bool.not_false]
  linear_combination h

/-- **The grading on the states through the point of a block.** -/
theorem markGrading_insertPoint_diagonalDegree (b : Bool) (x : Equiv.Perm (Fin n)) :
    markGrading (diagonalDegree c j d b) (insertPoint c.succ j.succ x) =
      markGrading (mergeDegree c j d) x - offBlockCount c j d - if b then 0 else 2 := by
  unfold markGrading offBlockCount
  rw [sum_diagonalDegree, sum_mergeDegree, sum_pairs_insertPoint]
  simp only [quadCount_insertPoint, mul_add, sum_add_distrib]
  cases b <;>
    simp [diagonalCell, pointIndex, Fin.predAbove_castSucc_self, Fin.predAbove_succ_self,
      not_le.2 (Fin.castSucc_lt_succ (i := c)), not_le.2 (Fin.castSucc_lt_succ (i := j))] <;>
    ring

/-! ### The normalisation -/

/-- A function to the naturals with total one is the indicator of one point. -/
theorem exists_eq_ite_of_sum_eq_one {α : Type*} [Fintype α] [DecidableEq α] {f : α → ℕ}
    (hf : ∑ x, f x = 1) : ∃ a, ∀ x, f x = if x = a then 1 else 0 := by
  obtain ⟨a, -, ha⟩ := exists_ne_zero_of_sum_ne_zero (ne_of_eq_of_ne hf one_ne_zero)
  refine ⟨a, fun x => ?_⟩
  rw [← add_sum_erase univ f (mem_univ a)] at hf
  split_ifs with e
  · subst e
    omega
  · have := single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (mem_erase.2 ⟨e, mem_univ x⟩)
    omega

/-- The side of the mate of a mark is `1` if no mark of the line lies before it. -/
theorem sum_sideIndex_eq_one {m : ℕ} {f : Fin m → ℕ} (hf : ∑ x, f x = 2) {a : Fin m}
    (ha : f a = 1) (h : ∀ l, l < a → f l = 0) : ∑ l, (f l : ℤ) * sideIndex a l = 1 := by
  have key : ∀ l, (f l : ℤ) * sideIndex a l = f l - if l = a then 1 else 0 := by
    intro l
    rcases lt_trichotomy l a with hl | rfl | hl
    · simp [h l hl, hl.ne]
    · simp [sideIndex, ha]
    · simp [sideIndex, hl, hl.ne']
  rw [sum_congr rfl fun l _ => key l, sum_sub_distrib, sum_ite_eq', if_pos (mem_univ _),
    ← Nat.cast_sum, hf]
  norm_num

/-- The side of the mate of a mark is `-1` if no mark of the line lies after it. -/
theorem sum_sideIndex_eq_neg_one {m : ℕ} {f : Fin m → ℕ} (hf : ∑ x, f x = 2) {a : Fin m}
    (ha : f a = 1) (h : ∀ l, a < l → f l = 0) : ∑ l, (f l : ℤ) * sideIndex a l = -1 := by
  have key : ∀ l, (f l : ℤ) * sideIndex a l = -(f l : ℤ) + if l = a then 1 else 0 := by
    intro l
    rcases lt_trichotomy l a with hl | rfl | hl
    · simp [sideIndex, hl, not_lt.2 hl.le, hl.ne]
    · simp [sideIndex, ha]
    · simp [h l hl, hl.ne']
  rw [sum_congr rfl fun l _ => key l, sum_add_distrib, sum_ite_eq', if_pos (mem_univ _),
    sum_neg_distrib, ← Nat.cast_sum, hf]
  norm_num

/-- Merging two neighbouring lines keeps the sides of the others. -/
theorem sideIndex_predAbove {x l : Fin (n + 1)}
    (h : ¬((x = c.castSucc ∨ x = c.succ) ∧ (l = c.castSucc ∨ l = c.succ))) :
    sideIndex (c.predAbove x) (c.predAbove l) = sideIndex x l := by
  simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h
  simp only [sideIndex, Fin.lt_def, val_predAbove_eq_ite]
  split_ifs <;> omega

/-- A diagonal of the degrees with a turned block. -/
theorem IsTurn.exists_eq_diagonalDegree {c j : Fin n} {d : Fin (n + 1) × Fin (n + 1) → ℕ}
    (t : IsTurn d c.castSucc c.succ j.castSucc j.succ) :
    ∃ b, d = diagonalDegree c j d b := by
  have hc : c.castSucc ≠ c.succ := (Fin.castSucc_lt_succ (i := c)).ne
  have hj : j.castSucc ≠ j.succ := (Fin.castSucc_lt_succ (i := j)).ne
  have h1 := t.lower
  have h2 := t.upper
  have h3 := t.left
  have h4 := t.right
  refine ⟨decide (d (c.castSucc, j.castSucc) = 0), funext fun ⟨x, y⟩ => ?_⟩
  rcases Nat.eq_zero_or_pos (d (c.castSucc, j.castSucc)) with h0 | h0
  · simp only [diagonalDegree, offBlockDegree, diagonalCell, h0, decide_true]
    by_cases hx : x = c.castSucc ∨ x = c.succ
    · by_cases hy : y = j.castSucc ∨ y = j.succ
      · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
          simp [hc, hj, hc.symm, hj.symm] <;> omega
      · have hy' := not_or.1 hy
        simp [hy'.1, hy'.2]
    · have hx' := not_or.1 hx
      simp [hx'.1, hx'.2]
  · simp only [diagonalDegree, offBlockDegree, diagonalCell, h0.ne', decide_false]
    by_cases hx : x = c.castSucc ∨ x = c.succ
    · by_cases hy : y = j.castSucc ∨ y = j.succ
      · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
          simp [hc, hj, hc.symm, hj.symm] <;> omega
      · have hy' := not_or.1 hy
        simp [hy'.1, hy'.2]
    · have hx' := not_or.1 hx
      simp [hx'.1, hx'.2]

/-- The stubs of a turned block: the other mark of each of its four lines. -/
structure BlockStubs (c j : Fin n) (d : Fin (n + 1) × Fin (n + 1) → ℕ)
    (xS xN yW yE : Fin (n + 1)) : Prop where
  /-- The lower row. -/
  south : ∀ l, offBlockDegree c j d (l, j.castSucc) = if l = xS then 1 else 0
  /-- The upper row. -/
  north : ∀ l, offBlockDegree c j d (l, j.succ) = if l = xN then 1 else 0
  /-- The left column. -/
  west : ∀ u, offBlockDegree c j d (c.castSucc, u) = if u = yW then 1 else 0
  /-- The right column. -/
  east : ∀ u, offBlockDegree c j d (c.succ, u) = if u = yE then 1 else 0
  /-- The stub of the lower row is on the left. -/
  south_lt : (xS : ℕ) < c
  /-- The stub of the upper row is on the left. -/
  north_lt : (xN : ℕ) < c
  /-- The stub of the left column is outside the two rows. -/
  west_ne : (yW : ℕ) ≠ j ∧ (yW : ℕ) ≠ j + 1
  /-- The stub of the right column is outside the two rows. -/
  east_ne : (yE : ℕ) ≠ j ∧ (yE : ℕ) ≠ j + 1

/-- A turned block of a grid with line totals two has stubs. -/
theorem IsTurn.exists_blockStubs {c j : Fin n} {d : Fin (n + 1) × Fin (n + 1) → ℕ}
    (h : IsCrossingless d) (t : IsTurn d c.castSucc c.succ j.castSucc j.succ) :
    ∃ xS xN yW yE, BlockStubs c j d xS xN yW yE := by
  have hrow : ∀ y, (y = j.castSucc ∨ y = j.succ) →
      ∑ l, offBlockDegree c j d (l, y) = 1 := fun y hy => by
    simp only [offBlockDegree, hy, and_true]
    exact sum_ite_eq_one (Fin.castSucc_lt_succ (i := c)).ne (h.row_sum y)
      (by rcases hy with rfl | rfl <;> [exact t.lower; exact t.upper])
  have hcol : ∀ x, (x = c.castSucc ∨ x = c.succ) →
      ∑ u, offBlockDegree c j d (x, u) = 1 := fun x hx => by
    simp only [offBlockDegree, hx, true_and]
    exact sum_ite_eq_one (Fin.castSucc_lt_succ (i := j)).ne (h.col_sum x)
      (by rcases hx with rfl | rfl <;> [exact t.left; exact t.right])
  obtain ⟨xS, hS⟩ := exists_eq_ite_of_sum_eq_one (hrow _ (Or.inl rfl))
  obtain ⟨xN, hN⟩ := exists_eq_ite_of_sum_eq_one (hrow _ (Or.inr rfl))
  obtain ⟨yW, hW⟩ := exists_eq_ite_of_sum_eq_one (hcol _ (Or.inl rfl))
  obtain ⟨yE, hE⟩ := exists_eq_ite_of_sum_eq_one (hcol _ (Or.inr rfl))
  have hlt : ∀ x y, (y = j.castSucc ∨ y = j.succ) → offBlockDegree c j d (x, y) = 1 →
      (x : ℕ) < c := fun x y hy hx => by
    simp only [offBlockDegree, hy, and_true] at hx
    split_ifs at hx with hb
    exact t.stubs x y (by omega) hy (fun e => hb (Or.inl e)) (fun e => hb (Or.inr e))
  have hne : ∀ x y, (x = c.castSucc ∨ x = c.succ) → offBlockDegree c j d (x, y) = 1 →
      (y : ℕ) ≠ j ∧ (y : ℕ) ≠ j + 1 := fun x y hx hy => by
    simp only [offBlockDegree, hx, true_and] at hy
    split_ifs at hy with hb
    simpa [Fin.ext_iff, not_or] using hb
  exact ⟨xS, xN, yW, yE, hS, hN, hW, hE, hlt xS _ (Or.inl rfl) (by simp [hS]),
    hlt xN _ (Or.inr rfl) (by simp [hN]), hne _ yW (Or.inl rfl) (by simp [hW]),
    hne _ yE (Or.inr rfl) (by simp [hE])⟩

namespace BlockStubs

variable {c j : Fin n} {d : Fin (n + 1) × Fin (n + 1) → ℕ} {xS xN yW yE : Fin (n + 1)}

/-- A function that vanishes outside the four lines sees the stubs alone. -/
theorem sum_mul (s : BlockStubs c j d xS xN yW yE) (F : Fin (n + 1) × Fin (n + 1) → ℤ)
    (hF : ∀ x y, 0 < offBlockDegree c j d (x, y) → x ≠ c.castSucc → x ≠ c.succ →
      y ≠ j.castSucc → y ≠ j.succ → F (x, y) = 0) :
    ∑ p, (offBlockDegree c j d p : ℤ) * F p =
      F (xS, j.castSucc) + F (xN, j.succ) + F (c.castSucc, yW) + F (c.succ, yE) := by
  have hS := s.south_lt
  have hN := s.north_lt
  rw [← sum_subset (subset_univ
    ({(xS, j.castSucc), (xN, j.succ), (c.castSucc, yW), (c.succ, yE)} :
      Finset (Fin (n + 1) × Fin (n + 1)))) fun ⟨x, y⟩ _ hp => ?_]
  · rw [sum_insert, sum_insert, sum_pair, s.south, s.north, s.west, s.east]
    · simp only [if_true, Nat.cast_one, one_mul]
      ring
    · simp [Fin.ext_iff]
    · simp only [mem_insert, mem_singleton, Prod.ext_iff, Fin.ext_iff, Fin.val_castSucc,
        Fin.val_succ]
      omega
    · simp only [mem_insert, mem_singleton, Prod.ext_iff, Fin.ext_iff, Fin.val_castSucc,
        Fin.val_succ]
      omega
  · simp only [mem_insert, mem_singleton, Prod.mk.injEq, not_or] at hp
    rcases Nat.eq_zero_or_pos (offBlockDegree c j d (x, y)) with h0 | h0
    · simp [h0]
    by_cases h1 : y = j.castSucc
    · subst h1
      rw [s.south] at h0
      exact absurd ⟨by_contra fun e => by simp [e] at h0, rfl⟩ hp.1
    by_cases h2 : y = j.succ
    · subst h2
      rw [s.north] at h0
      exact absurd ⟨by_contra fun e => by simp [e] at h0, rfl⟩ hp.2.1
    by_cases h3 : x = c.castSucc
    · subst h3
      rw [s.west] at h0
      exact absurd ⟨rfl, by_contra fun e => by simp [e] at h0⟩ hp.2.2.1
    by_cases h4 : x = c.succ
    · subst h4
      rw [s.east] at h0
      exact absurd ⟨rfl, by_contra fun e => by simp [e] at h0⟩ hp.2.2.2
    rw [hF x y h0 h3 h4 h1 h2, mul_zero]

end BlockStubs

variable {c j d}

/-- A row of the merged degrees, read on the large grid. -/
theorem sum_mergeDegree_row (b : Fin n) (f : Fin n → ℤ) :
    ∑ a, (mergeDegree c j d (a, b) : ℤ) * f a =
      ∑ r, if j.predAbove r = b then
        ∑ l, (offBlockDegree c j d (l, r) : ℤ) * f (c.predAbove l) else 0 := by
  have h := sum_mergeDegree c j d fun q => if q.2 = b then f q.1 else 0
  simp only [mul_ite, mul_zero, Fintype.sum_prod_type_right] at h
  rw [sum_eq_single b (fun r _ hr => by simp [hr]) (fun hb => absurd (mem_univ b) hb)] at h
  simp only [if_true] at h
  rw [h]
  exact sum_congr rfl fun r _ => by split_ifs <;> simp

/-- A column of the merged degrees, read on the large grid. -/
theorem sum_mergeDegree_col (a : Fin n) (f : Fin n → ℤ) :
    ∑ b, (mergeDegree c j d (a, b) : ℤ) * f b =
      ∑ l, if c.predAbove l = a then
        ∑ r, (offBlockDegree c j d (l, r) : ℤ) * f (j.predAbove r) else 0 := by
  have h := sum_mergeDegree c j d fun q => if q.1 = a then f q.2 else 0
  simp only [mul_ite, mul_zero, Fintype.sum_prod_type] at h
  rw [sum_eq_single a (fun r _ hr => by simp [hr]) (fun hb => absurd (mem_univ a) hb)] at h
  simp only [if_true] at h
  rw [h]
  exact sum_congr rfl fun l _ => by split_ifs <;> simp

/-- The sum over the fibre of a line that is not merged. -/
theorem sum_ite_predAbove_eq {c : Fin n} {y : Fin (n + 1)} (h₁ : y ≠ c.castSucc)
    (h₂ : y ≠ c.succ) (f : Fin (n + 1) → ℤ) :
    (∑ r, if c.predAbove r = c.predAbove y then f r else 0) = f y := by
  rw [Fintype.sum_eq_single y fun r hr => if_neg fun e => ?_, if_pos rfl]
  exact hr (eq_of_predAbove_eq_of_ne e (e ▸ fun e' =>
    ((predAbove_eq_self_iff c y).1 e').elim h₁ h₂))

/-- The sum over the fibre of the merged line. -/
theorem sum_ite_predAbove_self {c : Fin n} (f : Fin (n + 1) → ℤ) :
    (∑ r, if c.predAbove r = c then f r else 0) = f c.castSucc + f c.succ := by
  rw [Fintype.sum_eq_add c.castSucc c.succ (Fin.castSucc_lt_succ (i := c)).ne fun r hr =>
    if_neg fun e => ((predAbove_eq_self_iff c r).1 e).elim hr.1 hr.2]
  simp

/-- Away from the two merged rows the row sides change at the merged columns alone. -/
theorem rowSide_mergeDegree {x y : Fin (n + 1)} (h₁ : y ≠ j.castSucc) (h₂ : y ≠ j.succ) :
    rowSide (mergeDegree c j d) (c.predAbove x, j.predAbove y) =
      rowSide d (x, y) - (if x = c.castSucc then (d (c.succ, y) : ℤ) else 0) +
        if x = c.succ then (d (c.castSucc, y) : ℤ) else 0 := by
  rw [rowSide, sum_mergeDegree_row, sum_ite_predAbove_eq h₁ h₂, rowSide]
  have key : ∀ l, (offBlockDegree c j d (l, y) : ℤ) *
      sideIndex (c.predAbove x) (c.predAbove l) =
      (d (l, y) : ℤ) * sideIndex x l -
        (if l = c.succ then (if x = c.castSucc then (d (c.succ, y) : ℤ) else 0) else 0) +
        if l = c.castSucc then (if x = c.succ then (d (c.castSucc, y) : ℤ) else 0) else 0 := by
    intro l
    simp only [offBlockDegree, h₁, h₂, or_false, and_false, if_false]
    by_cases hb : (x = c.castSucc ∨ x = c.succ) ∧ (l = c.castSucc ∨ l = c.succ)
    · rcases hb with ⟨rfl | rfl, rfl | rfl⟩ <;>
        simp [sideIndex, Fin.ext_iff, Fin.lt_def]
    · rw [sideIndex_predAbove c hb]
      by_cases hx : x = c.castSucc ∨ x = c.succ
      · have := not_or.1 fun hl => hb ⟨hx, hl⟩
        simp [this.1, this.2]
      · simp [(not_or.1 hx).1, (not_or.1 hx).2]
  simp only [sum_congr rfl fun l _ => key l, sum_add_distrib, sum_sub_distrib, sum_ite_eq',
    mem_univ, if_true]

/-- Away from the two merged columns the column sides change at the merged rows alone. -/
theorem colSide_mergeDegree {x y : Fin (n + 1)} (h₁ : x ≠ c.castSucc) (h₂ : x ≠ c.succ) :
    colSide (mergeDegree c j d) (c.predAbove x, j.predAbove y) =
      colSide d (x, y) - (if y = j.castSucc then (d (x, j.succ) : ℤ) else 0) +
        if y = j.succ then (d (x, j.castSucc) : ℤ) else 0 := by
  rw [colSide, sum_mergeDegree_col, sum_ite_predAbove_eq h₁ h₂, colSide]
  have key : ∀ u, (offBlockDegree c j d (x, u) : ℤ) *
      sideIndex (j.predAbove y) (j.predAbove u) =
      (d (x, u) : ℤ) * sideIndex y u -
        (if u = j.succ then (if y = j.castSucc then (d (x, j.succ) : ℤ) else 0) else 0) +
        if u = j.castSucc then (if y = j.succ then (d (x, j.castSucc) : ℤ) else 0) else 0 := by
    intro u
    simp only [offBlockDegree, h₁, h₂, or_false, false_and, if_false]
    by_cases hb : (y = j.castSucc ∨ y = j.succ) ∧ (u = j.castSucc ∨ u = j.succ)
    · rcases hb with ⟨rfl | rfl, rfl | rfl⟩ <;>
        simp [sideIndex, Fin.ext_iff, Fin.lt_def]
    · rw [sideIndex_predAbove j hb]
      by_cases hy : y = j.castSucc ∨ y = j.succ
      · have := not_or.1 fun hu => hb ⟨hy, hu⟩
        simp [this.1, this.2]
      · simp [(not_or.1 hy).1, (not_or.1 hy).2]
  simp only [sum_congr rfl fun u _ => key u, sum_add_distrib, sum_sub_distrib, sum_ite_eq',
    mem_univ, if_true]

namespace BlockStubs

variable {xS xN yW yE : Fin (n + 1)}

/-- The merged degree on the left of the block in its rows. -/
theorem rowSide_mergeDegree_rows (s : BlockStubs c j d xS xN yW yE) {x : Fin (n + 1)}
    (hx : (x : ℕ) < c) :
    rowSide (mergeDegree c j d) (c.predAbove x, j) = sideIndex x xS + sideIndex x xN := by
  rw [rowSide, sum_mergeDegree_row, sum_ite_predAbove_self]
  simp only [s.south, s.north, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul,
    zero_mul, sum_ite_eq', mem_univ, if_true]
  rw [sideIndex_predAbove c, sideIndex_predAbove c] <;>
    simp [Fin.ext_iff, Nat.ne_of_lt hx, Nat.ne_of_lt (Nat.lt_succ_of_lt hx)]

/-- The merged degree in the columns of the block. -/
theorem colSide_mergeDegree_cols (s : BlockStubs c j d xS xN yW yE) {y : Fin (n + 1)}
    (hy : (y : ℕ) ≠ j ∧ (y : ℕ) ≠ j + 1) :
    colSide (mergeDegree c j d) (c, j.predAbove y) = sideIndex y yW + sideIndex y yE := by
  rw [colSide, sum_mergeDegree_col, sum_ite_predAbove_self]
  simp only [s.west, s.east, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul,
    zero_mul, sum_ite_eq', mem_univ, if_true]
  rw [sideIndex_predAbove j, sideIndex_predAbove j] <;>
    simp [Fin.ext_iff, hy.1, hy.2]

/-- The merged cells outside the four lines. -/
theorem mergeDegree_outside {x y : Fin (n + 1)} (h₁ : x ≠ c.castSucc) (h₂ : x ≠ c.succ)
    (h₃ : y ≠ j.castSucc) (h₄ : y ≠ j.succ) :
    (mergeDegree c j d (c.predAbove x, j.predAbove y) : ℤ) = offBlockDegree c j d (x, y) := by
  have h := sum_mergeDegree_row (c := c) (j := j) (d := d) (j.predAbove y)
    fun a => if a = c.predAbove x then 1 else 0
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true,
    sum_ite_predAbove_eq h₃ h₄, sum_ite_predAbove_eq h₁ h₂] at h
  exact h

/-- The merged cell of a stub of a row. -/
theorem mergeDegree_row_stub (s : BlockStubs c j d xS xN yW yE) {x : Fin (n + 1)}
    (hx : (x : ℕ) < c) :
    (mergeDegree c j d (c.predAbove x, j) : ℤ) =
      (if x = xS then 1 else 0) + if x = xN then 1 else 0 := by
  have h₁ : x ≠ c.castSucc := fun e => by simp [e] at hx
  have h₂ : x ≠ c.succ := fun e => by simp [e] at hx
  have h := sum_mergeDegree_row (c := c) (j := j) (d := d) j fun a =>
    if a = c.predAbove x then 1 else 0
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true,
    sum_ite_predAbove_self, sum_ite_predAbove_eq h₁ h₂, s.south, s.north, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero] at h
  exact h

/-- The merged cell of a stub of a column. -/
theorem mergeDegree_col_stub (s : BlockStubs c j d xS xN yW yE) {y : Fin (n + 1)}
    (hy : (y : ℕ) ≠ j ∧ (y : ℕ) ≠ j + 1) :
    (mergeDegree c j d (c, j.predAbove y) : ℤ) =
      (if y = yW then 1 else 0) + if y = yE then 1 else 0 := by
  have h₁ : y ≠ j.castSucc := fun e => by simp [e] at hy
  have h₂ : y ≠ j.succ := fun e => by simp [e] at hy
  have h := sum_mergeDegree_col (c := c) (j := j) (d := d) c fun a =>
    if a = j.predAbove y then 1 else 0
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true,
    sum_ite_predAbove_self, sum_ite_predAbove_eq h₁ h₂, s.west, s.east, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero] at h
  exact h

end BlockStubs

/-- The pairs of marks lost by merging two neighbouring rows and two neighbouring columns. -/
theorem pairIndex_sub_predAbove {p q : Fin (n + 1) × Fin (n + 1)}
    (hq : ¬((q.1 = c.castSucc ∨ q.1 = c.succ) ∧ (q.2 = j.castSucc ∨ q.2 = j.succ))) :
    pairIndex p q - pairIndex (c.predAbove p.1, j.predAbove p.2)
        (c.predAbove q.1, j.predAbove q.2) =
      (if p.1 = c.castSucc ∧ q.1 = c.succ ∧ p.2 < q.2 then 1 else 0) +
        if p.2 = j.castSucc ∧ q.2 = j.succ ∧ p.1 < q.1 then 1 else 0 := by
  simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at hq
  simp only [pairIndex, Fin.lt_def, val_predAbove_eq_ite, Fin.ext_iff,
    Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> omega

/-- A cell away from the block has the degree outside the block. -/
theorem offBlockDegree_of_not {x y : Fin (n + 1)}
    (hp : ¬((x = c.castSucc ∨ x = c.succ) ∧ (y = j.castSucc ∨ y = j.succ))) :
    offBlockDegree c j d (x, y) = d (x, y) := if_neg hp

/-- Two neighbouring lines are different. -/
theorem castSucc_ne_next (a : Fin n) : a.castSucc ≠ a.succ :=
  (Fin.castSucc_lt_succ (i := a)).ne

/-- The side of an earlier line. -/
theorem sideIndex_of_gt {m : ℕ} {i a : Fin m} (h : a < i) : sideIndex i a = -1 := by
  simp [sideIndex, not_lt.2 h.le, h]

/-- The side of a later line. -/
theorem sideIndex_of_lt {m : ℕ} {i a : Fin m} (h : i < a) : sideIndex i a = 1 := by
  simp [sideIndex, h]

/-- A line is on no side of itself. -/
theorem sideIndex_self {m : ℕ} (a : Fin m) : sideIndex a a = 0 := by
  simp [sideIndex]

namespace BlockStubs

variable {xS xN yW yE : Fin (n + 1)} {b : Bool}

/-- The degrees in the row of a stub. -/
theorem apply_south (s : BlockStubs c j d xS xN yW yE) {x : Fin (n + 1)} (h₁ : (x : ℕ) < c) :
    d (x, j.castSucc) = if x = xS then 1 else 0 := by
  rw [← offBlockDegree_of_not (c := c) (j := j) (d := d), s.south]
  simp [Fin.ext_iff, Nat.ne_of_lt h₁, Nat.ne_of_lt (Nat.lt_succ_of_lt h₁)]

/-- The degrees in the row of a stub. -/
theorem apply_north (s : BlockStubs c j d xS xN yW yE) {x : Fin (n + 1)} (h₁ : (x : ℕ) < c) :
    d (x, j.succ) = if x = xN then 1 else 0 := by
  rw [← offBlockDegree_of_not (c := c) (j := j) (d := d), s.north]
  simp [Fin.ext_iff, Nat.ne_of_lt h₁, Nat.ne_of_lt (Nat.lt_succ_of_lt h₁)]

/-- The degrees in the column of a stub. -/
theorem apply_west (s : BlockStubs c j d xS xN yW yE) {y : Fin (n + 1)}
    (h₁ : (y : ℕ) ≠ j ∧ (y : ℕ) ≠ j + 1) :
    d (c.castSucc, y) = if y = yW then 1 else 0 := by
  rw [← offBlockDegree_of_not (c := c) (j := j) (d := d), s.west]
  simp [Fin.ext_iff, h₁.1, h₁.2]

/-- The degrees in the column of a stub. -/
theorem apply_east (s : BlockStubs c j d xS xN yW yE) {y : Fin (n + 1)}
    (h₁ : (y : ℕ) ≠ j ∧ (y : ℕ) ≠ j + 1) :
    d (c.succ, y) = if y = yE then 1 else 0 := by
  rw [← offBlockDegree_of_not (c := c) (j := j) (d := d), s.east]
  simp [Fin.ext_iff, h₁.1, h₁.2]

/-- The marks of the diagonal. -/
theorem apply_diagonal (hb : d = diagonalDegree c j d b) (e : Bool) :
    d (diagonalCell c j b e) = 1 := by
  rw [hb, diagonalDegree]
  cases b <;> cases e <;>
    simp [offBlockDegree, diagonalCell, castSucc_ne_next, (castSucc_ne_next _).symm]

/-- The row sides in the lower row. -/
theorem rowSide_south (s : BlockStubs c j d xS xN yW yE) (hb : d = diagonalDegree c j d b)
    (x : Fin (n + 1)) : rowSide d (x, j.castSucc) =
      sideIndex x xS + sideIndex x (if b then c.succ else c.castSucc) := by
  conv_lhs => rw [rowSide]; rw [hb]
  cases b <;>
    simp [diagonalDegree, add_mul, sum_add_distrib, s.south, diagonalCell,
      castSucc_ne_next]

/-- The row sides in the upper row. -/
theorem rowSide_north (s : BlockStubs c j d xS xN yW yE) (hb : d = diagonalDegree c j d b)
    (x : Fin (n + 1)) : rowSide d (x, j.succ) =
      sideIndex x xN + sideIndex x (if b then c.castSucc else c.succ) := by
  conv_lhs => rw [rowSide]; rw [hb]
  cases b <;>
    simp [diagonalDegree, add_mul, sum_add_distrib, s.north, diagonalCell,
      (castSucc_ne_next _).symm]

/-- The column sides in the left column. -/
theorem colSide_west (s : BlockStubs c j d xS xN yW yE) (hb : d = diagonalDegree c j d b)
    (y : Fin (n + 1)) : colSide d (c.castSucc, y) =
      sideIndex y yW + sideIndex y (if b then j.succ else j.castSucc) := by
  conv_lhs => rw [colSide]; rw [hb]
  cases b <;>
    simp [diagonalDegree, add_mul, sum_add_distrib, s.west, diagonalCell,
      castSucc_ne_next]

/-- The column sides in the right column. -/
theorem colSide_east (s : BlockStubs c j d xS xN yW yE) (hb : d = diagonalDegree c j d b)
    (y : Fin (n + 1)) : colSide d (c.succ, y) =
      sideIndex y yE + sideIndex y (if b then j.castSucc else j.succ) := by
  conv_lhs => rw [colSide]; rw [hb]
  cases b <;>
    simp [diagonalDegree, add_mul, sum_add_distrib, s.east, diagonalCell,
      (castSucc_ne_next _).symm]

/-- Each row of the block has a mark in it. -/
theorem exists_mark_of_row (hb : d = diagonalDegree c j d b) :
    (∃ q, c.castSucc ≤ q ∧ 0 < d (q, j.castSucc)) ∧ ∃ q, c.castSucc ≤ q ∧ 0 < d (q, j.succ) := by
  have h1 := apply_diagonal hb false
  have h2 := apply_diagonal hb true
  have hc : c.castSucc ≤ c.succ := (Fin.castSucc_lt_succ (i := c)).le
  cases b <;>
    simp only [diagonalCell, Bool.false_eq_true, if_false, if_true, Bool.false_bne, Bool.true_bne,
      Bool.not_true, Bool.not_false] at h1 h2
  · exact ⟨⟨_, le_rfl, by omega⟩, ⟨_, hc, by omega⟩⟩
  · exact ⟨⟨_, hc, by omega⟩, ⟨_, le_rfl, by omega⟩⟩

/-- The mate in its column of a row stub lies on the side that crosses no row of the block. -/
theorem colSide_stub (s : BlockStubs c j d xS xN yW yE) (h : IsCrossingless d)
    (hb : d = diagonalDegree c j d b) :
    (xS < xN → colSide d (xN, j.succ) = 1) ∧ (xN < xS → colSide d (xS, j.castSucc) = -1) ∧
      (xS = xN → colSide d (xS, j.castSucc) = 1 ∧ colSide d (xN, j.succ) = -1) := by
  obtain ⟨⟨pS, hpS, hpS'⟩, pN, hpN, hpN'⟩ := exists_mark_of_row hb
  have hjj : (j.castSucc : Fin (n + 1)) < j.succ := Fin.castSucc_lt_succ
  have lS : xS < c.castSucc := s.south_lt
  have lN : xN < c.castSucc := s.north_lt
  have dS : d (xS, j.castSucc) = 1 := by rw [s.apply_south s.south_lt, if_pos rfl]
  have dN : d (xN, j.succ) = 1 := by rw [s.apply_north s.north_lt, if_pos rfl]
  refine ⟨fun hlt => ?_, fun hlt => ?_, fun e => ?_⟩
  · refine sum_sideIndex_eq_one (h.col_sum xN) dN fun u hu => ?_
    rcases lt_trichotomy u j.castSucc with hlo | rfl | hhi
    · by_contra hne
      exact h.noCrossing xS pS xN u j.castSucc j.succ (by omega) hpS' (Nat.pos_of_ne_zero hne)
        (by omega) hlt (lN.trans_le hpS) hlo hjj
    · rw [s.apply_south s.north_lt, if_neg hlt.ne']
    · simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hu hhi
      omega
  · refine sum_sideIndex_eq_neg_one (h.col_sum xS) dS fun u hu => ?_
    rcases lt_trichotomy u j.succ with hlo | rfl | hhi
    · simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hu hlo
      omega
    · rw [s.apply_north s.south_lt, if_neg hlt.ne']
    · by_contra hne
      exact h.noCrossing xN pN xS j.castSucc j.succ u (by omega) hpN' (by omega)
        (Nat.pos_of_ne_zero hne) hlt (lS.trans_le hpN) hjj hhi
  · subst e
    have hzero : ∀ u, u ≠ j.castSucc → u ≠ j.succ → d (xS, u) = 0 := fun u h₁ h₂ => by
      have hs := h.col_sum xS
      rw [← sum_erase_add univ _ (mem_univ j.castSucc),
        ← sum_erase_add _ _ (mem_erase.2 ⟨hjj.ne', mem_univ j.succ⟩), dS, dN] at hs
      have := single_le_sum (f := fun y => d (xS, y)) (fun _ _ => Nat.zero_le _)
        (mem_erase.2 ⟨h₂, mem_erase.2 ⟨h₁, mem_univ u⟩⟩)
      omega
    refine ⟨sum_sideIndex_eq_one (h.col_sum xS) dS fun u hu => hzero u hu.ne ?_,
      sum_sideIndex_eq_neg_one (h.col_sum xS) dN fun u hu => hzero u ?_ hu.ne'⟩
    · exact (hu.trans hjj).ne
    · exact (hjj.trans hu).ne'

/-- The stub of the left column stays outside the segments of the rows. -/
theorem west_side (s : BlockStubs c j d xS xN yW yE) (h : IsCrossingless d)
    (hb : d = diagonalDegree c j d b) :
    (b = false → yW < j.castSucc) ∧ (b = true → j.succ < yW) := by
  have hyW := s.west_ne
  have dW : d (c.castSucc, yW) = 1 := by rw [s.apply_west hyW, if_pos rfl]
  have dS : d (xS, j.castSucc) = 1 := by rw [s.apply_south s.south_lt, if_pos rfl]
  have dN : d (xN, j.succ) = 1 := by rw [s.apply_north s.north_lt, if_pos rfl]
  have hcj : (c.castSucc : Fin (n + 1)) < c.succ := Fin.castSucc_lt_succ
  have hjj : (j.castSucc : Fin (n + 1)) < j.succ := Fin.castSucc_lt_succ
  have h1 := apply_diagonal hb false
  have h2 := apply_diagonal hb true
  constructor <;> rintro rfl <;> by_contra hge
  · have hlt : j.succ < yW := by
      simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hge ⊢
      omega
    simp only [diagonalCell, Bool.false_eq_true, if_false, if_true, Bool.false_bne] at h1 h2
    exact h.noCrossing xN c.succ c.castSucc j.castSucc j.succ yW (by omega) (by omega)
      (by omega) (by omega) s.north_lt hcj hjj hlt
  · have hlt : yW < j.castSucc := by
      simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hge ⊢
      omega
    simp only [diagonalCell, Bool.false_eq_true, if_false, if_true, Bool.true_bne,
      Bool.not_false, Bool.not_true] at h1 h2
    exact h.noCrossing xS c.succ c.castSucc yW j.castSucc j.succ (by omega) (by omega)
      (by omega) (by omega) s.south_lt hcj hlt hjj

/-- The mate in its row of a column stub between two segments of the block. -/
theorem rowSide_stub_low (s : BlockStubs c j d xS xN yW yE) (h : IsCrossingless d)
    (hb : d = diagonalDegree c j d false) (hlow : yE < j.castSucc) :
    (yW < yE → rowSide d (c.succ, yE) = 1) ∧ (yE < yW → rowSide d (c.castSucc, yW) = -1) := by
  have hyW := s.west_ne
  have hyE := s.east_ne
  have dW : d (c.castSucc, yW) = 1 := by rw [s.apply_west hyW, if_pos rfl]
  have dE : d (c.succ, yE) = 1 := by rw [s.apply_east hyE, if_pos rfl]
  have hcj : (c.castSucc : Fin (n + 1)) < c.succ := Fin.castSucc_lt_succ
  have hjj : (j.castSucc : Fin (n + 1)) < j.succ := Fin.castSucc_lt_succ
  have hlow' := (s.west_side h hb).1 rfl
  have h1 := apply_diagonal hb false
  have h2 := apply_diagonal hb true
  simp only [diagonalCell, Bool.false_eq_true, if_false, if_true, Bool.false_bne] at h1 h2
  refine ⟨fun hlt => sum_sideIndex_eq_one (h.row_sum yE) dE fun l hl => ?_,
    fun hlt => sum_sideIndex_eq_neg_one (h.row_sum yW) dW fun l hl => ?_⟩
  · rcases eq_or_lt_of_le (Fin.le_castSucc_iff.2 hl) with rfl | hl'
    · rw [s.apply_west hyE, if_neg hlt.ne']
    · by_contra hne
      exact h.noCrossing l c.succ c.castSucc yW yE j.castSucc (Nat.pos_of_ne_zero hne)
        (by omega) (by omega) (by omega) hl' hcj hlt hlow
  · rcases eq_or_lt_of_le (Fin.castSucc_lt_iff_succ_le.1 hl) with e | hl'
    · rw [← e, s.apply_east hyW, if_neg hlt.ne']
    · by_contra hne
      exact h.noCrossing c.castSucc l c.succ yE yW j.succ (by omega) (Nat.pos_of_ne_zero hne)
        (by omega) (by omega) hcj hl' hlt (hlow'.trans hjj)

/-- The mate in its row of a column stub between two segments of the other diagonal. -/
theorem rowSide_stub_high (s : BlockStubs c j d xS xN yW yE) (h : IsCrossingless d)
    (hb : d = diagonalDegree c j d true) (hhigh : j.succ < yE) :
    (yW < yE → rowSide d (c.castSucc, yW) = -1) ∧ (yE < yW → rowSide d (c.succ, yE) = 1) := by
  have hyW := s.west_ne
  have hyE := s.east_ne
  have dW : d (c.castSucc, yW) = 1 := by rw [s.apply_west hyW, if_pos rfl]
  have dE : d (c.succ, yE) = 1 := by rw [s.apply_east hyE, if_pos rfl]
  have hcj : (c.castSucc : Fin (n + 1)) < c.succ := Fin.castSucc_lt_succ
  have hjj : (j.castSucc : Fin (n + 1)) < j.succ := Fin.castSucc_lt_succ
  have hhigh' := (s.west_side h hb).2 rfl
  have h1 := apply_diagonal hb false
  have h2 := apply_diagonal hb true
  simp only [diagonalCell, Bool.false_eq_true, if_false, if_true, Bool.true_bne,
    Bool.not_false, Bool.not_true] at h1 h2
  refine ⟨fun hlt => sum_sideIndex_eq_neg_one (h.row_sum yW) dW fun l hl => ?_,
    fun hlt => sum_sideIndex_eq_one (h.row_sum yE) dE fun l hl => ?_⟩
  · rcases eq_or_lt_of_le (Fin.castSucc_lt_iff_succ_le.1 hl) with e | hl'
    · rw [← e, s.apply_east hyW, if_neg hlt.ne]
    · by_contra hne
      exact h.noCrossing c.castSucc l c.succ j.castSucc yW yE (by omega)
        (Nat.pos_of_ne_zero hne) (by omega) (by omega) hcj hl' (hjj.trans hhigh') hlt
  · rcases eq_or_lt_of_le (Fin.le_castSucc_iff.2 hl) with rfl | hl'
    · rw [s.apply_west hyE, if_neg hlt.ne]
    · by_contra hne
      exact h.noCrossing l c.succ c.castSucc j.succ yE yW (Nat.pos_of_ne_zero hne)
        (by omega) (by omega) (by omega) hl' hcj hhigh hlt

/-- Two column stubs of one row are mates. -/
theorem rowSide_stub_eq (s : BlockStubs c j d xS xN yW yE) (h : IsCrossingless d) (e : yW = yE) :
    rowSide d (c.castSucc, yW) = 1 ∧ rowSide d (c.succ, yE) = -1 := by
  subst e
  have hyW := s.west_ne
  have hcj : (c.castSucc : Fin (n + 1)) < c.succ := Fin.castSucc_lt_succ
  have dW : d (c.castSucc, yW) = 1 := by rw [s.apply_west hyW, if_pos rfl]
  have dE : d (c.succ, yW) = 1 := by rw [s.apply_east hyW, if_pos rfl]
  have hzero : ∀ l, l ≠ c.castSucc → l ≠ c.succ → d (l, yW) = 0 := fun l h₁ h₂ => by
    have hs := h.row_sum yW
    rw [← sum_erase_add univ _ (mem_univ c.castSucc),
      ← sum_erase_add _ _ (mem_erase.2 ⟨hcj.ne', mem_univ c.succ⟩), dW, dE] at hs
    have := single_le_sum (f := fun l => d (l, yW)) (fun _ _ => Nat.zero_le _)
      (mem_erase.2 ⟨h₂, mem_erase.2 ⟨h₁, mem_univ l⟩⟩)
    omega
  refine ⟨sum_sideIndex_eq_one (h.row_sum yW) dW fun l hl => hzero l hl.ne ?_,
    sum_sideIndex_eq_neg_one (h.row_sum yW) dE fun l hl => hzero l ?_ hl.ne'⟩
  · exact (hl.trans hcj).ne
  · exact (hcj.trans hl).ne'

/-- The excess over the point of the marks comparable with the two marks of a diagonal. -/
def diagonalExcess (c j : Fin n) (b : Bool) (p : Fin (n + 1) × Fin (n + 1)) : ℤ :=
  pairIndex (diagonalCell c j b false) p + pairIndex p (diagonalCell c j b false) +
    pairIndex (diagonalCell c j b true) p + pairIndex p (diagonalCell c j b true) -
      2 * pointIndex (c.succ, j.succ) p

/-- Outside the four lines there is no excess. -/
theorem compare_outside (b : Bool) {x y : Fin (n + 1)} (h₁ : x ≠ c.castSucc) (h₂ : x ≠ c.succ)
    (h₃ : y ≠ j.castSucc) (h₄ : y ≠ j.succ) : diagonalExcess c j b (x, y) = 0 := by
  simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h₁ h₂ h₃ h₄
  have hx : (x : ℕ) < c ∨ (c : ℕ) + 1 < x := by omega
  have hy : (y : ℕ) < j ∨ (j : ℕ) + 1 < y := by omega
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> cases b <;>
    simp [diagonalExcess, diagonalCell, pairIndex, pointIndex, Fin.lt_def, Fin.le_def] <;>
    split_ifs <;> omega

/-- The excess at a stub of the lower row. -/
theorem compare_south (b : Bool) {x : Fin (n + 1)} (hx : (x : ℕ) < c) :
    diagonalExcess c j b (x, j.castSucc) = -1 := by
  cases b <;>
    simp [diagonalExcess, diagonalCell, pairIndex, pointIndex, Fin.lt_def, Fin.le_def] <;>
    split_ifs <;> omega

/-- The excess at a stub of the upper row. -/
theorem compare_north (b : Bool) {x : Fin (n + 1)} (hx : (x : ℕ) < c) :
    diagonalExcess c j b (x, j.succ) = 0 := by
  cases b <;>
    simp [diagonalExcess, diagonalCell, pairIndex, pointIndex, Fin.lt_def, Fin.le_def] <;>
    split_ifs <;> omega

/-- The excess at a stub of the left column. -/
theorem compare_west (b : Bool) {y : Fin (n + 1)} (hy : (y : ℕ) ≠ j ∧ (y : ℕ) ≠ j + 1) :
    diagonalExcess c j b (c.castSucc, y) = -(if y < j.castSucc then 1 else 0) := by
  cases b <;>
    simp [diagonalExcess, diagonalCell, pairIndex, pointIndex, Fin.lt_def, Fin.le_def] <;>
    split_ifs <;> omega

/-- The excess at a stub of the right column. -/
theorem compare_east (b : Bool) {y : Fin (n + 1)} (hy : (y : ℕ) ≠ j ∧ (y : ℕ) ≠ j + 1) :
    diagonalExcess c j b (c.succ, y) = -(if j.succ < y then 1 else 0) := by
  cases b <;>
    simp [diagonalExcess, diagonalCell, pairIndex, pointIndex, Fin.lt_def, Fin.le_def] <;>
    split_ifs <;> omega

/-- The pairs of marks lost by a deletion. -/
theorem sum_pairs_lost (s : BlockStubs c j d xS xN yW yE) :
    ∑ p, (offBlockDegree c j d p : ℤ) * ∑ q, (offBlockDegree c j d q : ℤ) *
        (pairIndex p q - pairIndex (c.predAbove p.1, j.predAbove p.2)
          (c.predAbove q.1, j.predAbove q.2)) =
      (if xS < xN then 1 else 0) + if yW < yE then 1 else 0 := by
  have hS := s.south_lt
  have hN := s.north_lt
  have hW := s.west_ne
  have hE := s.east_ne
  have hS₁ : xS ≠ c.castSucc := fun e => by simp [e] at hS
  have hS₂ : xS ≠ c.succ := fun e => by simp [e] at hS
  have hN₁ : xN ≠ c.castSucc := fun e => by simp [e] at hN
  have hN₂ : xN ≠ c.succ := fun e => by simp [e] at hN
  have hW₁ : yW ≠ j.castSucc := fun e => by simp [e] at hW
  have hW₂ : yW ≠ j.succ := fun e => by simp [e] at hW
  have hE₁ : yE ≠ j.castSucc := fun e => by simp [e] at hE
  have hE₂ : yE ≠ j.succ := fun e => by simp [e] at hE
  have inner : ∀ p : Fin (n + 1) × Fin (n + 1),
      ∑ q : Fin (n + 1) × Fin (n + 1), (offBlockDegree c j d q : ℤ) *
        ((if p.1 = c.castSucc ∧ q.1 = c.succ ∧ p.2 < q.2 then 1 else 0) +
          if p.2 = j.castSucc ∧ q.2 = j.succ ∧ p.1 < q.1 then 1 else 0) =
      (if p.1 = c.castSucc ∧ p.2 < yE then 1 else 0) +
        if p.2 = j.castSucc ∧ p.1 < xN then 1 else 0 := by
    intro p
    rw [s.sum_mul _ fun x y _ _ h₂ _ h₄ => by simp [h₂, h₄]]
    simp [hS₂, hN₂, hW₂, hE₂, castSucc_ne_next]
    ring
  calc _ = ∑ p, (offBlockDegree c j d p : ℤ) *
        ((if p.1 = c.castSucc ∧ p.2 < yE then 1 else 0) +
          if p.2 = j.castSucc ∧ p.1 < xN then 1 else 0) := by
        refine sum_congr rfl fun p _ => ?_
        by_cases hp : (p.1 = c.castSucc ∨ p.1 = c.succ) ∧ (p.2 = j.castSucc ∨ p.2 = j.succ)
        · simp [offBlockDegree, hp]
        rw [← inner p]
        congr 1
        refine sum_congr rfl fun q _ => ?_
        by_cases hq : (q.1 = c.castSucc ∨ q.1 = c.succ) ∧ (q.2 = j.castSucc ∨ q.2 = j.succ)
        · simp [offBlockDegree, hq]
        rw [pairIndex_sub_predAbove hq]
    _ = _ := by
        rw [s.sum_mul _ fun x y _ h₁ _ h₃ _ => by simp [h₁, h₃]]
        simp [hS₁, hN₁, hW₁, hE₁, (castSucc_ne_next c).symm, (castSucc_ne_next j).symm]

/-- The other marks comparable with the two marks of a diagonal. -/
theorem sum_pairs_diagonal (s : BlockStubs c j d xS xN yW yE) (b : Bool) :
    ∑ p, (offBlockDegree c j d p : ℤ) *
        (pairIndex (diagonalCell c j b false) p + pairIndex p (diagonalCell c j b false) +
          pairIndex (diagonalCell c j b true) p + pairIndex p (diagonalCell c j b true)) =
      2 * offBlockCount c j d - 1 - (if yW < j.castSucc then 1 else 0) -
        if j.succ < yE then 1 else 0 := by
  have hS := s.south_lt
  have hN := s.north_lt
  have hW := s.west_ne
  have hE := s.east_ne
  have e : ∑ p, (offBlockDegree c j d p : ℤ) *
      diagonalExcess c j b p =
      -1 - (if yW < j.castSucc then 1 else 0) - if j.succ < yE then 1 else 0 := by
    rw [s.sum_mul _ fun x y _ h₁ h₂ h₃ h₄ => compare_outside b h₁ h₂ h₃ h₄,
      compare_south b hS, compare_north b hN, compare_west b hW, compare_east b hE]
    ring
  simp only [diagonalExcess, mul_sub, sum_sub_distrib, mul_left_comm _ (2 : ℤ), ← mul_sum] at e
  rw [offBlockCount]
  linear_combination e

/-- **The pairs of marks at a block.** -/
theorem sum_pairIndex_sub (s : BlockStubs c j d xS xN yW yE) (hb : d = diagonalDegree c j d b) :
    ∑ p, ∑ q, (d p : ℤ) * d q * pairIndex p q -
      ∑ p, ∑ q, (Grid.mergeDegree c j d p : ℤ) * Grid.mergeDegree c j d q * pairIndex p q =
      (if xS < xN then 1 else 0) + (if yW < yE then 1 else 0) + 2 * offBlockCount c j d - 1 -
        (if yW < j.castSucc then 1 else 0) - (if j.succ < yE then 1 else 0) +
        if b then 0 else 1 := by
  have big : ∀ F : Fin (n + 1) × Fin (n + 1) → ℤ, ∑ p, (d p : ℤ) * F p =
      ∑ p, (offBlockDegree c j d p : ℤ) * F p +
        (F (diagonalCell c j b false) + F (diagonalCell c j b true)) := fun F => by
    conv_lhs => rw [hb]
    exact sum_diagonalDegree c j d b F
  have hpb : pairIndex (diagonalCell c j b false) (diagonalCell c j b false) +
      pairIndex (diagonalCell c j b true) (diagonalCell c j b true) +
      pairIndex (diagonalCell c j b false) (diagonalCell c j b true) +
      pairIndex (diagonalCell c j b true) (diagonalCell c j b false) = if b then 0 else 1 := by
    cases b <;> simp [diagonalCell, pairIndex, Fin.lt_def]
  have e₁ := s.sum_pairs_lost
  have e₂ := s.sum_pairs_diagonal b
  simp only [mul_assoc, ← mul_sum, big, sum_mergeDegree]
  simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib] at e₁ e₂ ⊢
  linear_combination e₁ + e₂ + hpb

/-- The term of a cell in the sum of corner types and double cells. -/
theorem sum_corner_sub (s : BlockStubs c j d xS xN yW yE) (hb : d = diagonalDegree c j d b) :
    ∑ p, (d p : ℤ) * (rowSide d p * colSide d p + ((d p : ℤ) - 1)) -
      ∑ q, (Grid.mergeDegree c j d q : ℤ) * (rowSide (Grid.mergeDegree c j d) q *
        colSide (Grid.mergeDegree c j d) q + ((Grid.mergeDegree c j d q : ℤ) - 1)) =
      -((if b then sideIndex j.succ yW else sideIndex j.castSucc yW) +
        if b then sideIndex j.castSucc yE else sideIndex j.succ yE) +
      (colSide d (xS, j.castSucc) - sideIndex xS xN *
        (colSide d (xS, j.castSucc) - if xS = xN then 1 else 0) - if xS = xN then 1 else 0) +
      (colSide d (xN, j.succ) - sideIndex xN xS *
        (colSide d (xN, j.succ) + if xN = xS then 1 else 0) - if xN = xS then 1 else 0) +
      (rowSide d (c.castSucc, yW) * sideIndex yW (if b then j.succ else j.castSucc) -
        (rowSide d (c.castSucc, yW) - if yW = yE then 1 else 0) * sideIndex yW yE -
          if yW = yE then 1 else 0) +
      (rowSide d (c.succ, yE) * sideIndex yE (if b then j.castSucc else j.succ) -
        (rowSide d (c.succ, yE) + if yE = yW then 1 else 0) * sideIndex yE yW -
          if yE = yW then 1 else 0) := by
  set T : Fin (n + 1) × Fin (n + 1) → ℤ :=
    fun p => rowSide d p * colSide d p + ((d p : ℤ) - 1) with hT
  set M : Fin n × Fin n → ℤ := fun q => rowSide (Grid.mergeDegree c j d) q *
    colSide (Grid.mergeDegree c j d) q + ((Grid.mergeDegree c j d q : ℤ) - 1) with hM
  have big : ∑ p, (d p : ℤ) * T p = ∑ p, (offBlockDegree c j d p : ℤ) * T p +
      (T (diagonalCell c j b false) + T (diagonalCell c j b true)) := by
    conv_lhs => rw [hb]
    rw [← hb]
    exact sum_diagonalDegree c j d b T ▸ (congrArg (fun e : Fin (n + 1) × Fin (n + 1) → ℕ =>
      ∑ p, (e p : ℤ) * T p) hb)
  have e := s.sum_mul (fun p => T p - M (c.predAbove p.1, j.predAbove p.2))
    fun x y _ h₁ h₂ h₃ h₄ => by
      simp only [hT, hM, rowSide_mergeDegree h₃ h₄, colSide_mergeDegree h₁ h₂,
        BlockStubs.mergeDegree_outside h₁ h₂ h₃ h₄, h₁, h₂, h₃, h₄, if_false, sub_zero, add_zero]
      rw [offBlockDegree_of_not (c := c) (j := j) (d := d) (by simp [h₁, h₂])]
      ring
  simp only [mul_sub, sum_sub_distrib, Fin.predAbove_castSucc_self,
    Fin.predAbove_succ_self] at e
  have hW := s.west_ne
  have hE := s.east_ne
  have lS : xS < c.castSucc := s.south_lt
  have lN : xN < c.castSucc := s.north_lt
  have hcj : (c.castSucc : Fin (n + 1)) < c.succ := Fin.castSucc_lt_succ
  have hS₁ := lS.ne
  have hS₂ := (lS.trans hcj).ne
  have hN₁ := lN.ne
  have hN₂ := (lN.trans hcj).ne
  have hW₁ : yW ≠ j.castSucc := fun h => by simp [h] at hW
  have hW₂ : yW ≠ j.succ := fun h => by simp [h] at hW
  have hE₁ : yE ≠ j.castSucc := fun h => by simp [h] at hE
  have hE₂ : yE ≠ j.succ := fun h => by simp [h] at hE
  have cS : colSide (Grid.mergeDegree c j d) (c.predAbove xS, j) =
      colSide d (xS, j.castSucc) - if xS = xN then 1 else 0 := by
    have e := colSide_mergeDegree (d := d) (j := j) (y := j.castSucc) hS₁ hS₂
    simpa [s.apply_north s.south_lt, castSucc_ne_next] using e
  have cN : colSide (Grid.mergeDegree c j d) (c.predAbove xN, j) =
      colSide d (xN, j.succ) + if xN = xS then 1 else 0 := by
    have e := colSide_mergeDegree (d := d) (j := j) (y := j.succ) hN₁ hN₂
    simpa [s.apply_south s.north_lt, (castSucc_ne_next _).symm] using e
  have rW : rowSide (Grid.mergeDegree c j d) (c, j.predAbove yW) =
      rowSide d (c.castSucc, yW) - if yW = yE then 1 else 0 := by
    have e := rowSide_mergeDegree (d := d) (c := c) (x := c.castSucc) hW₁ hW₂
    simpa [s.apply_east hW, castSucc_ne_next] using e
  have rE : rowSide (Grid.mergeDegree c j d) (c, j.predAbove yE) =
      rowSide d (c.succ, yE) + if yE = yW then 1 else 0 := by
    have e := rowSide_mergeDegree (d := d) (c := c) (x := c.succ) hE₁ hE₂
    simpa [s.apply_west hE, (castSucc_ne_next _).symm] using e
  rw [big, sum_mergeDegree]
  have vT : ∀ p, d p = 1 → T p = rowSide d p * colSide d p := fun p hp => by simp [hT, hp]
  have dS : d (xS, j.castSucc) = 1 := by rw [s.apply_south s.south_lt, if_pos rfl]
  have dN : d (xN, j.succ) = 1 := by rw [s.apply_north s.north_lt, if_pos rfl]
  have dW : d (c.castSucc, yW) = 1 := by rw [s.apply_west hW, if_pos rfl]
  have dE : d (c.succ, yE) = 1 := by rw [s.apply_east hE, if_pos rfl]
  rw [vT _ (apply_diagonal hb false), vT _ (apply_diagonal hb true)]
  rw [vT _ dS, vT _ dN, vT _ dW, vT _ dE] at e
  simp only [hM, s.rowSide_mergeDegree_rows s.south_lt, s.rowSide_mergeDegree_rows s.north_lt,
    s.colSide_mergeDegree_cols hW, s.colSide_mergeDegree_cols hE, cS, cN, rW, rE,
    s.mergeDegree_row_stub s.south_lt, s.mergeDegree_row_stub s.north_lt,
    s.mergeDegree_col_stub hW, s.mergeDegree_col_stub hE, s.rowSide_south hb, s.rowSide_north hb,
    s.colSide_west hb, s.colSide_east hb, sideIndex_self, if_true, zero_add, add_zero] at e ⊢
  cases b <;>
    simp only [diagonalCell, Bool.false_eq_true, if_false, if_true, Bool.false_bne, Bool.true_bne,
      Bool.not_true, Bool.not_false, s.rowSide_south hb, s.rowSide_north hb, s.colSide_west hb,
      s.colSide_east hb, sideIndex_self, sideIndex_of_gt lS, sideIndex_of_gt lN,
      sideIndex_of_gt (lS.trans hcj), sideIndex_of_gt (lN.trans hcj), sideIndex_of_lt lS,
      sideIndex_of_lt lN, sideIndex_of_lt (lS.trans hcj), sideIndex_of_lt (lN.trans hcj),
      add_zero] at e ⊢ <;>
    linear_combination e

/-- The arithmetic of the cases. -/
theorem case_sum (s : BlockStubs c j d xS xN yW yE) (h : IsCrossingless d)
    (hb : d = diagonalDegree c j d b) :
    4 * ((if xS < xN then 1 else 0 : ℤ) + (if yW < yE then 1 else 0) - 1 -
      (if yW < j.castSucc then 1 else 0) - (if j.succ < yE then 1 else 0) +
        if b then 0 else 1) + 2 =
      -((if b then sideIndex j.succ yW else sideIndex j.castSucc yW) +
        if b then sideIndex j.castSucc yE else sideIndex j.succ yE) +
      (colSide d (xS, j.castSucc) - sideIndex xS xN *
        (colSide d (xS, j.castSucc) - if xS = xN then 1 else 0) - if xS = xN then 1 else 0) +
      (colSide d (xN, j.succ) - sideIndex xN xS *
        (colSide d (xN, j.succ) + if xN = xS then 1 else 0) - if xN = xS then 1 else 0) +
      (rowSide d (c.castSucc, yW) * sideIndex yW (if b then j.succ else j.castSucc) -
        (rowSide d (c.castSucc, yW) - if yW = yE then 1 else 0) * sideIndex yW yE -
          if yW = yE then 1 else 0) +
      (rowSide d (c.succ, yE) * sideIndex yE (if b then j.castSucc else j.succ) -
        (rowSide d (c.succ, yE) + if yE = yW then 1 else 0) * sideIndex yE yW -
          if yE = yW then 1 else 0) := by
  obtain ⟨v1, v2, v3⟩ := s.colSide_stub h hb
  have hrow : (if xS < xN then 4 else 0 : ℤ) - 2 =
      (colSide d (xS, j.castSucc) - sideIndex xS xN *
        (colSide d (xS, j.castSucc) - if xS = xN then 1 else 0) - if xS = xN then 1 else 0) +
      (colSide d (xN, j.succ) - sideIndex xN xS *
        (colSide d (xN, j.succ) + if xN = xS then 1 else 0) - if xN = xS then 1 else 0) := by
    rcases lt_trichotomy xS xN with hx | hx | hx
    · simp [sideIndex_of_lt hx, sideIndex_of_gt hx, v1 hx, hx, hx.ne, hx.ne']
    · obtain ⟨a, a'⟩ := v3 hx
      subst hx
      simp [sideIndex_self, a, a']
    · simp [sideIndex_of_lt hx, sideIndex_of_gt hx, v2 hx, not_lt.2 hx.le, hx.ne, hx.ne']
  have hjj : (j.castSucc : Fin (n + 1)) < j.succ := Fin.castSucc_lt_succ
  have hE3 : yE < j.castSucc ∨ j.succ < yE := by
    have := s.east_ne
    simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
    omega
  have h4 : (4 : ℤ) * (if xS < xN then 1 else 0) = if xS < xN then 4 else 0 := by
    split_ifs <;> rfl
  cases b
  · have w1 := (s.west_side h hb).1 rfl
    have w2 := w1.trans hjj
    rcases hE3 with e1 | e1
    · obtain ⟨r1, r2⟩ := s.rowSide_stub_low h hb e1
      rcases lt_trichotomy yW yE with hy | hy | hy
      · simp [sideIndex_of_lt, sideIndex_of_gt, w1, e1.trans hjj, hy, hy.ne, hy.ne', r1 hy,
          not_lt.2 (e1.trans hjj).le]
        linarith
      · obtain ⟨a, a'⟩ := s.rowSide_stub_eq h hy
        subst hy
        simp [sideIndex_of_lt, sideIndex_of_gt, sideIndex_self, w1, w2, a, a',
          not_lt.2 w2.le]
        linarith
      · simp [sideIndex_of_lt, sideIndex_of_gt, w1, e1.trans hjj, hy, hy.ne, hy.ne', r2 hy,
          not_lt.2 (e1.trans hjj).le, not_lt.2 hy.le]
        linarith
    · have hy := w2.trans e1
      simp [sideIndex_of_lt, sideIndex_of_gt, w1, e1, hy, hy.ne, hy.ne']
      linarith
  · have w1 := (s.west_side h hb).2 rfl
    have w2 := hjj.trans w1
    rcases hE3 with e1 | e1
    · have hy := e1.trans w2
      simp [sideIndex_of_lt, sideIndex_of_gt, w1, e1, hy, hy.ne, hy.ne', not_lt.2 hy.le,
        not_lt.2 w2.le, not_lt.2 (e1.trans hjj).le]
      linarith
    · obtain ⟨r1, r2⟩ := s.rowSide_stub_high h hb e1
      rcases lt_trichotomy yW yE with hy | hy | hy
      · simp [sideIndex_of_lt, sideIndex_of_gt, w1, e1, hjj.trans e1, hy, hy.ne, hy.ne',
          r1 hy, not_lt.2 w2.le]
        linarith
      · obtain ⟨a, a'⟩ := s.rowSide_stub_eq h hy
        subst hy
        simp [sideIndex_of_lt, sideIndex_of_gt, sideIndex_self, w1, w2, a, a',
          not_lt.2 w2.le]
        linarith
      · simp [sideIndex_of_lt, sideIndex_of_gt, w1, e1, hjj.trans e1, hy, hy.ne, hy.ne',
          r2 hy, not_lt.2 w2.le, not_lt.2 hy.le]
        linarith

end BlockStubs

/-- **The normalisation at a turned block.**  In a crossingless grid it exceeds that of the grid
with the point of the block deleted by one plus the number of the other marks comparable with
the point, times eight. -/
theorem IsCrossingless.markOffset_mergeDegree (h : IsCrossingless d)
    (t : IsTurn d c.castSucc c.succ j.castSucc j.succ) :
    markOffset d = markOffset (Grid.mergeDegree c j d) + 8 * (offBlockCount c j d + 1) := by
  obtain ⟨b, hb⟩ := t.exists_eq_diagonalDegree
  obtain ⟨xS, xN, yW, yE, s⟩ := t.exists_blockStubs h
  have hoff : ∀ (k : ℕ) (e : Fin k × Fin k → ℕ), markOffset e =
      4 * ∑ p, ∑ q, (e p : ℤ) * e q * pairIndex p q + 10 * k -
        ∑ p, (e p : ℤ) * (rowSide e p * colSide e p + ((e p : ℤ) - 1)) := fun k e => by
    unfold markOffset
    simp only [mul_add, sum_add_distrib, mul_assoc]
    ring
  have e₁ := s.sum_pairIndex_sub hb
  have e₂ := s.sum_corner_sub hb
  have e₃ := s.case_sum h hb
  rw [hoff, hoff]
  push_cast
  linear_combination 4 * e₁ - e₂ + e₃

end Grid
