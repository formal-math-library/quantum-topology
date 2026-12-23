/-
Products over the boxes of a partition, row by row and without the first column.
-/
import Canon.Lemmas.DAHA.TypeA.Stable.Basic
import Canon.Lemmas.DAHA.TypeA.Stable.RowSums

/-!
# The first column

## Main definitions

* `DAHA.TypeA.removeColumn μ`: the partition without its first column.

## Main results

* `DAHA.TypeA.prod_cells_eq`: a product over the boxes, row by row.
* `DAHA.TypeA.boxNorm_removeColumn`: the recursion of `boxNorm` in the first column.
* `DAHA.TypeA.eval_boxValue_eq`, `DAHA.TypeA.twistScalar_eq_prod`: the products row by row.
-/

noncomputable section

namespace DAHA.TypeA

/-- The partition without its first column. -/
def removeColumn (μ : YoungDiagram) : YoungDiagram where
  cells := (μ.cells.filter fun b => b.2 ≠ 0).image fun b => (b.1, b.2 - 1)
  isLowerSet := by
    intro a b hba ha
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
      YoungDiagram.mem_cells] at ha ⊢
    obtain ⟨x, ⟨hx, h0⟩, rfl⟩ := ha
    obtain ⟨h1, h2⟩ := Prod.le_def.1 hba
    refine ⟨(b.1, b.2 + 1), ⟨?_, by omega⟩, by simp⟩
    have := μ.up_left_mem (i1 := b.1) (i2 := x.1) (j1 := b.2 + 1) (j2 := x.2) h1
      (by simp only at h2; omega) hx
    exact this

/-- The boxes of the partition without its first column. -/
theorem mem_removeColumn (μ : YoungDiagram) (i j : ℕ) :
    (i, j) ∈ removeColumn μ ↔ (i, j + 1) ∈ μ := by
  rw [← YoungDiagram.mem_cells]
  simp only [removeColumn, Finset.mem_image, Finset.mem_filter, YoungDiagram.mem_cells,
    Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨h, h0⟩, rfl, rfl⟩
    rwa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 h0)]
  · exact fun h => ⟨i, j + 1, ⟨h, by omega⟩, rfl, rfl⟩

/-- The rows lose one box. -/
theorem rowLen_removeColumn (μ : YoungDiagram) (i : ℕ) :
    (removeColumn μ).rowLen i = μ.rowLen i - 1 := by
  refine Nat.eq_iff_le_and_ge.2 ⟨?_, ?_⟩ <;> refine le_of_forall_lt fun j hj => ?_
  · rw [← YoungDiagram.mem_iff_lt_rowLen, mem_removeColumn, YoungDiagram.mem_iff_lt_rowLen] at hj
    omega
  · rw [← YoungDiagram.mem_iff_lt_rowLen, mem_removeColumn, YoungDiagram.mem_iff_lt_rowLen]
    omega

/-- The columns move to the left. -/
theorem colLen_removeColumn (μ : YoungDiagram) (j : ℕ) :
    (removeColumn μ).colLen j = μ.colLen (j + 1) := by
  refine Nat.eq_iff_le_and_ge.2 ⟨?_, ?_⟩ <;> refine le_of_forall_lt fun i hi => ?_
  · rwa [← YoungDiagram.mem_iff_lt_colLen, mem_removeColumn,
      YoungDiagram.mem_iff_lt_colLen] at hi
  · rwa [← YoungDiagram.mem_iff_lt_colLen, mem_removeColumn, YoungDiagram.mem_iff_lt_colLen]

/-- No column is longer than the first. -/
theorem colLen_removeColumn_le (μ : YoungDiagram) :
    (removeColumn μ).colLen 0 ≤ μ.colLen 0 := by
  rw [colLen_removeColumn]
  exact μ.colLen_anti 0 1 zero_le_one

/-- A row in the first column is not empty. -/
theorem rowLen_pos_of_lt {μ : YoungDiagram} {i : ℕ} (hi : i < μ.colLen 0) : 0 < μ.rowLen i :=
  YoungDiagram.mem_iff_lt_rowLen.1 (YoungDiagram.mem_iff_lt_colLen.2 hi)

/-- A product over the boxes, row by row. -/
theorem prod_cells_eq {M : Type*} [CommMonoid M] (μ : YoungDiagram) {L : ℕ}
    (hL : μ.colLen 0 ≤ L) (F : ℕ → ℕ → M) :
    ∏ b ∈ μ.cells, F b.1 b.2 =
      ∏ i ∈ Finset.range L, ∏ j ∈ Finset.range (μ.rowLen i), F i j := by
  refine Finset.prod_finset_product μ.cells (Finset.range L)
    (fun i => Finset.range (μ.rowLen i)) fun b => ?_
  simp only [YoungDiagram.mem_cells, Finset.mem_range]
  constructor
  · refine fun h => ⟨lt_of_lt_of_le ?_ hL, YoungDiagram.mem_iff_lt_rowLen.1 h⟩
    exact lt_of_lt_of_le (YoungDiagram.mem_iff_lt_colLen.1 h) (μ.colLen_anti 0 b.2 (Nat.zero_le _))
  · exact fun h => YoungDiagram.mem_iff_lt_rowLen.2 h.2

/-- A partition with an empty first column is empty. -/
theorem eq_bot_of_colLen_eq_zero {μ : YoungDiagram} (h : μ.colLen 0 = 0) : μ = ⊥ := by
  refine YoungDiagram.ext (Finset.eq_empty_of_forall_notMem fun b hb => ?_)
  obtain ⟨i, j⟩ := b
  have := lt_of_lt_of_le (YoungDiagram.mem_iff_lt_colLen.1 ((YoungDiagram.mem_cells _).1 hb))
    (μ.colLen_anti 0 j (Nat.zero_le _))
  omega

/-- The boxes are those of the first column and the others. -/
theorem card_eq_colLen_add (μ : YoungDiagram) :
    μ.card = μ.colLen 0 + (removeColumn μ).card := by
  have key : ∀ ν : YoungDiagram, ∀ L, ν.colLen 0 ≤ L →
      ν.card = ∑ i ∈ Finset.range L, ν.rowLen i := fun ν L hL => by
    have h := prod_cells_eq (M := Multiplicative ℕ) ν hL fun _ _ => Multiplicative.ofAdd 1
    simp only [Finset.prod_const, Finset.card_range] at h
    have h' := congrArg Multiplicative.toAdd h
    simpa using h'
  rw [key μ _ le_rfl, key _ _ (colLen_removeColumn_le μ),
    Finset.sum_congr rfl fun i hi => (show μ.rowLen i = 1 + (removeColumn μ).rowLen i by
      have := rowLen_pos_of_lt (Finset.mem_range.1 hi)
      rw [rowLen_removeColumn]; omega)]
  simp [Finset.sum_add_distrib]

variable {K : Type*} [Field K] {c q v : Kˣ}

/-- The value of a partition at `a`, row by row. -/
theorem eval_boxValue_eq (μ : YoungDiagram) {L : ℕ} (hL : μ.colLen 0 ≤ L) (a : K) :
    (boxValue q v μ).eval a = ∏ i ∈ Finset.range L, ∏ j ∈ Finset.range (μ.rowLen i),
      (((q ^ (-(j : ℤ)) : Kˣ) : K) * ((v : K) ^ 2) ^ i - a) := by
  rw [boxValue, Polynomial.eval_prod, ← prod_cells_eq μ hL fun i j =>
    ((q ^ (-(j : ℤ)) : Kˣ) : K) * ((v : K) ^ 2) ^ i - a]
  simp

/-- The scalar of the twist, row by row. -/
theorem twistScalar_eq_prod (n : ℕ) (μ : YoungDiagram) {L : ℕ} (hL : μ.colLen 0 ≤ L) :
    twistScalar c v n μ = ∏ i ∈ Finset.range L, ∏ j ∈ Finset.range (μ.rowLen i),
      c ^ (-(2 * (j : ℤ) + 1)) * v ^ (2 * (i : ℤ) - n) :=
  prod_cells_eq μ hL fun i j => c ^ (-(2 * (j : ℤ) + 1)) * v ^ (2 * (i : ℤ) - n)

/-- The recursion of `boxNorm` in the first column. -/
theorem boxNorm_removeColumn (μ : YoungDiagram) :
    boxNorm q v μ = (∏ i ∈ Finset.range (μ.colLen 0),
        (((q ^ (-((μ.rowLen i : ℤ) - 1)) : Kˣ) : K) - ((v : K) ^ 2) ^ (μ.colLen 0 - i))) *
      boxNorm q v (removeColumn μ) := by
  have key : ∀ ν : YoungDiagram, ∀ L, ν.colLen 0 ≤ L →
      boxNorm q v ν = ∏ i ∈ Finset.range L, ∏ j ∈ Finset.range (ν.rowLen i),
        (((q ^ (-((ν.rowLen i : ℤ) - j - 1)) : Kˣ) : K) - ((v : K) ^ 2) ^ (ν.colLen j - i)) :=
    fun ν L hL => prod_cells_eq ν hL fun i j =>
      ((q ^ (-((ν.rowLen i : ℤ) - j - 1)) : Kˣ) : K) - ((v : K) ^ 2) ^ (ν.colLen j - i)
  rw [key μ _ le_rfl, key _ _ (colLen_removeColumn_le μ), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi => ?_
  obtain ⟨m, hm⟩ : ∃ m, μ.rowLen i = m + 1 :=
    ⟨μ.rowLen i - 1, by have := rowLen_pos_of_lt (Finset.mem_range.1 hi); omega⟩
  rw [rowLen_removeColumn, hm, Nat.add_sub_cancel, Finset.prod_range_succ', mul_comm]
  refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun j _ => ?_)
  · simp
  · rw [colLen_removeColumn]
    congr 3
    push_cast
    ring

end DAHA.TypeA
