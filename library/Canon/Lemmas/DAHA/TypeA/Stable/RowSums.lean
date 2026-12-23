/-
Sums over the rows of Young diagrams.
-/
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rows of Young diagrams

## Main definitions

* `YoungDiagram.ofRows`: the diagram of a decreasing function on `0, …, L - 1`.
* `YoungDiagram.rowDot`: the sum `∑ μ_j ν_j`.
* `YoungDiagram.rowMoment`: the sum `∑ j μ_j`.
* `YoungDiagram.addRows`, `YoungDiagram.scaleRows`: the sums and multiples of rows.

## Main results

* `YoungDiagram.sum_mul_le_sum_mul`: a decreasing weight respects the order of partial sums.
* `YoungDiagram.le_sum_index_mul`: the moment reverses it for equal totals.
-/

namespace YoungDiagram

variable {μ ν κ : YoungDiagram}

/-- The diagram with rows `f 0, …, f (L - 1)` for a decreasing `f`. -/
def ofRows (L : ℕ) (f : ℕ → ℕ) (hf : Antitone f) : YoungDiagram where
  cells := (Finset.range L).biUnion fun i => {i} ×ˢ Finset.range (f i)
  isLowerSet := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h hm
    rw [Finset.mem_coe, Finset.mem_biUnion] at hm ⊢
    obtain ⟨i, hi, hm⟩ := hm
    rw [Finset.mem_product, Finset.mem_singleton, Finset.mem_range] at hm
    obtain ⟨rfl, hb⟩ := hm
    obtain ⟨h1, h2⟩ := Prod.mk_le_mk.1 h
    refine ⟨c, Finset.mem_range.2 (lt_of_le_of_lt h1 (Finset.mem_range.1 hi)), ?_⟩
    rw [Finset.mem_product, Finset.mem_singleton, Finset.mem_range]
    exact ⟨rfl, lt_of_le_of_lt h2 (lt_of_lt_of_le hb (hf h1))⟩

/-- The rows of `ofRows`. -/
theorem rowLen_ofRows (L : ℕ) (f : ℕ → ℕ) (hf : Antitone f) (i : ℕ) :
    (ofRows L f hf).rowLen i = if i < L then f i else 0 := by
  refine eq_of_forall_lt_iff fun j => ?_
  rw [← mem_iff_lt_rowLen]
  rw [← mem_cells, ofRows]
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_product, Finset.mem_singleton]
  split_ifs with h
  · exact ⟨fun ⟨_, _, rfl, hj⟩ => hj, fun hj => ⟨i, h, rfl, hj⟩⟩
  · exact ⟨fun ⟨_, ha, rfl, _⟩ => absurd ha h, fun hj => absurd hj (Nat.not_lt_zero j)⟩

/-- A row below the first column is empty. -/
theorem rowLen_eq_zero_of_colLen_zero_le {j : ℕ} (h : μ.colLen 0 ≤ j) : μ.rowLen j = 0 := by
  by_contra hne
  have := (mem_iff_lt_colLen (μ := μ)).1 (mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero hne))
  omega

/-- The rows decrease. -/
theorem antitone_rowLen (μ : YoungDiagram) : Antitone μ.rowLen :=
  fun i j h => μ.rowLen_anti i j h

/-- A sum over the boxes is a sum over the rows. -/
theorem sum_cells {M : Type*} [AddCommMonoid M] (g : ℕ × ℕ → M) {L : ℕ} (h : μ.colLen 0 ≤ L) :
    ∑ b ∈ μ.cells, g b = ∑ j ∈ Finset.range L, ∑ k ∈ Finset.range (μ.rowLen j), g (j, k) := by
  rw [Finset.sum_sigma']
  refine Finset.sum_nbij' (fun b => ⟨b.1, b.2⟩) (fun x => (x.1, x.2)) (fun b hb => ?_)
    (fun x hx => ?_) (fun b _ => rfl) (fun x _ => rfl) (fun b _ => rfl)
  · simp only [Finset.mem_sigma, Finset.mem_range]
    refine ⟨lt_of_lt_of_le ?_ h, mem_iff_lt_rowLen.1 hb⟩
    exact mem_iff_lt_colLen.1 (μ.up_left_mem le_rfl (Nat.zero_le b.2) hb)
  · simp only [Finset.mem_sigma, Finset.mem_range] at hx
    exact mem_iff_lt_rowLen.2 hx.2

/-- The number of boxes is the sum of the rows. -/
theorem card_eq_sum {L : ℕ} (h : μ.colLen 0 ≤ L) :
    μ.card = ∑ j ∈ Finset.range L, μ.rowLen j := by
  show μ.cells.card = _
  rw [Finset.card_eq_sum_ones, sum_cells _ h]
  simp

/-- The sum `∑ μ_j ν_j`. -/
def rowDot (μ ν : YoungDiagram) : ℕ :=
  ∑ j ∈ Finset.range (μ.colLen 0), μ.rowLen j * ν.rowLen j

/-- The sum `∑ j μ_j` over the rows, the sum of the row indices of the boxes. -/
def rowMoment (μ : YoungDiagram) : ℕ := ∑ b ∈ μ.cells, b.1

/-- The product of rows may be summed over more rows. -/
theorem rowDot_eq_sum {L : ℕ} (h : μ.colLen 0 ≤ L) :
    rowDot μ ν = ∑ j ∈ Finset.range L, μ.rowLen j * ν.rowLen j :=
  Finset.sum_subset (Finset.range_subset_range.2 h) fun j _ hj => by
    rw [rowLen_eq_zero_of_colLen_zero_le (by simpa using hj), zero_mul]

/-- The product of rows is symmetric. -/
theorem rowDot_comm (μ ν : YoungDiagram) : rowDot μ ν = rowDot ν μ := by
  rw [rowDot_eq_sum (L := max (μ.colLen 0) (ν.colLen 0)) (le_max_left _ _),
    rowDot_eq_sum (L := max (μ.colLen 0) (ν.colLen 0)) (le_max_right _ _)]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- The moment is the sum of `j μ_j`. -/
theorem rowMoment_eq_sum {L : ℕ} (h : μ.colLen 0 ≤ L) :
    rowMoment μ = ∑ j ∈ Finset.range L, j * μ.rowLen j := by
  rw [rowMoment, sum_cells _ h]
  exact Finset.sum_congr rfl fun j _ => by simp [mul_comm]

/-- The boxes weighted by `2 k + 1` give the squares of the rows. -/
theorem sum_cells_odd (μ : YoungDiagram) : ∑ b ∈ μ.cells, (2 * b.2 + 1) = rowDot μ μ := by
  rw [sum_cells _ le_rfl, rowDot]
  refine Finset.sum_congr rfl fun j _ => ?_
  generalize μ.rowLen j = a
  induction a with
  | zero => simp
  | succ a ih => rw [Finset.sum_range_succ, ih]; ring

/-- The sums of rows decrease. -/
theorem antitone_add_rowLen (μ ν : YoungDiagram) :
    Antitone fun j => μ.rowLen j + ν.rowLen j :=
  fun _ _ h => Nat.add_le_add (μ.antitone_rowLen h) (ν.antitone_rowLen h)

/-- The multiples of rows decrease. -/
theorem antitone_mul_rowLen (a : ℕ) (μ : YoungDiagram) : Antitone fun j => a * μ.rowLen j :=
  fun _ _ h => Nat.mul_le_mul_left a (μ.antitone_rowLen h)

/-- The diagram with the sums of the rows. -/
def addRows (μ ν : YoungDiagram) : YoungDiagram :=
  ofRows (max (μ.colLen 0) (ν.colLen 0)) (fun j => μ.rowLen j + ν.rowLen j)
    (antitone_add_rowLen μ ν)

/-- The diagram with the multiples of the rows. -/
def scaleRows (a : ℕ) (μ : YoungDiagram) : YoungDiagram :=
  ofRows (μ.colLen 0) (fun j => a * μ.rowLen j) (antitone_mul_rowLen a μ)

/-- The rows of a sum. -/
theorem rowLen_addRows (μ ν : YoungDiagram) (j : ℕ) :
    (addRows μ ν).rowLen j = μ.rowLen j + ν.rowLen j := by
  rw [addRows, rowLen_ofRows]
  split_ifs with h
  · rfl
  · rw [rowLen_eq_zero_of_colLen_zero_le (by omega : μ.colLen 0 ≤ j),
      rowLen_eq_zero_of_colLen_zero_le (by omega : ν.colLen 0 ≤ j)]

/-- The rows of a multiple. -/
theorem rowLen_scaleRows (a : ℕ) (μ : YoungDiagram) (j : ℕ) :
    (scaleRows a μ).rowLen j = a * μ.rowLen j := by
  rw [scaleRows, rowLen_ofRows]
  split_ifs with h
  · rfl
  · rw [rowLen_eq_zero_of_colLen_zero_le (by omega : μ.colLen 0 ≤ j), mul_zero]

/-- Partitions with the same rows are equal. -/
theorem ext_rowLen (h : ∀ j, μ.rowLen j = ν.rowLen j) : μ = ν := by
  ext ⟨i, j⟩
  simp only [mem_cells]
  rw [mem_iff_lt_rowLen, mem_iff_lt_rowLen, h]

/-- The column of a sum. -/
theorem colLen_addRows_le (μ ν : YoungDiagram) :
    (addRows μ ν).colLen 0 ≤ max (μ.colLen 0) (ν.colLen 0) := by
  by_contra hlt
  have h := mem_iff_lt_rowLen.1 (mem_iff_lt_colLen.2 (not_le.1 hlt))
  rw [rowLen_addRows, rowLen_eq_zero_of_colLen_zero_le (le_max_left _ _),
    rowLen_eq_zero_of_colLen_zero_le (le_max_right _ _)] at h
  omega

/-- The column of a multiple. -/
theorem colLen_scaleRows_le (a : ℕ) (μ : YoungDiagram) :
    (scaleRows a μ).colLen 0 ≤ μ.colLen 0 := by
  by_contra hlt
  have h := mem_iff_lt_rowLen.1 (mem_iff_lt_colLen.2 (not_le.1 hlt))
  rw [rowLen_scaleRows, rowLen_eq_zero_of_colLen_zero_le le_rfl] at h
  omega

/-- The product of rows is additive. -/
theorem rowDot_addRows (μ ν κ : YoungDiagram) :
    rowDot (addRows μ ν) κ = rowDot μ κ + rowDot ν κ := by
  rw [rowDot_eq_sum (colLen_addRows_le μ ν), rowDot_eq_sum (le_max_left _ (ν.colLen 0)),
    rowDot_eq_sum (le_max_right (μ.colLen 0) _), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [rowLen_addRows, add_mul]

/-- The product of rows is homogeneous. -/
theorem rowDot_scaleRows (a : ℕ) (μ κ : YoungDiagram) :
    rowDot (scaleRows a μ) κ = a * rowDot μ κ := by
  rw [rowDot_eq_sum (colLen_scaleRows_le a μ), rowDot, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [rowLen_scaleRows, mul_assoc]

/-- The boxes of a sum. -/
theorem card_addRows (μ ν : YoungDiagram) : (addRows μ ν).card = μ.card + ν.card := by
  rw [card_eq_sum (colLen_addRows_le μ ν), card_eq_sum (le_max_left _ (ν.colLen 0)),
    card_eq_sum (le_max_right (μ.colLen 0) _), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => rowLen_addRows μ ν j

/-- The boxes of a multiple. -/
theorem card_scaleRows (a : ℕ) (μ : YoungDiagram) : (scaleRows a μ).card = a * μ.card := by
  rw [card_eq_sum (colLen_scaleRows_le a μ), card_eq_sum le_rfl, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => rowLen_scaleRows a μ j

/-- The moment of a sum. -/
theorem rowMoment_addRows (μ ν : YoungDiagram) :
    rowMoment (addRows μ ν) = rowMoment μ + rowMoment ν := by
  rw [rowMoment_eq_sum (colLen_addRows_le μ ν), rowMoment_eq_sum (le_max_left _ (ν.colLen 0)),
    rowMoment_eq_sum (le_max_right (μ.colLen 0) _), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [rowLen_addRows, mul_add]

/-- The moment of a multiple. -/
theorem rowMoment_scaleRows (a : ℕ) (μ : YoungDiagram) :
    rowMoment (scaleRows a μ) = a * rowMoment μ := by
  rw [rowMoment_eq_sum (colLen_scaleRows_le a μ), rowMoment_eq_sum le_rfl, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [rowLen_scaleRows, mul_left_comm]

/-- Twice the product is at most the sum of the squares, with equality only for equal rows. -/
theorem two_mul_rowDot_le (μ ν : YoungDiagram) :
    2 * rowDot μ ν ≤ rowDot μ μ + rowDot ν ν ∧
      (2 * rowDot μ ν = rowDot μ μ + rowDot ν ν → μ = ν) := by
  set L := max (μ.colLen 0) (ν.colLen 0)
  have hμ : μ.colLen 0 ≤ L := le_max_left _ _
  have hν : ν.colLen 0 ≤ L := le_max_right _ _
  rw [rowDot_eq_sum hμ, rowDot_eq_sum hμ, rowDot_eq_sum hν, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  have hle : ∀ j ∈ Finset.range L, 2 * (μ.rowLen j * ν.rowLen j) ≤
      μ.rowLen j * μ.rowLen j + ν.rowLen j * ν.rowLen j := fun j _ => by
    rw [← mul_assoc, ← sq, ← sq]
    exact two_mul_le_add_sq _ _
  refine ⟨Finset.sum_le_sum hle, fun h => ext_rowLen fun j => ?_⟩
  by_cases hj : j < L
  · have := (Finset.sum_eq_sum_iff_of_le hle).1 h j (Finset.mem_range.2 hj)
    rcases lt_trichotomy (μ.rowLen j) (ν.rowLen j) with hlt | heq | hgt
    · nlinarith
    · exact heq
    · nlinarith
  · rw [rowLen_eq_zero_of_colLen_zero_le (by omega), rowLen_eq_zero_of_colLen_zero_le (by omega)]

/-- A decreasing weight respects the order of partial sums, with equality only if the partial sums
agree where the weight drops. -/
theorem sum_mul_le_sum_mul {L : ℕ} {f : ℕ → ℤ} {b c : ℕ → ℤ} (hf : Antitone f)
    (hfL : ∀ j, L ≤ j → f j = 0)
    (h : ∀ i ≤ L, ∑ j ∈ Finset.range i, b j ≤ ∑ j ∈ Finset.range i, c j) :
    (∑ j ∈ Finset.range L, f j * b j ≤ ∑ j ∈ Finset.range L, f j * c j) ∧
      (∑ j ∈ Finset.range L, f j * b j = ∑ j ∈ Finset.range L, f j * c j → ∀ i < L,
        f (i + 1) < f i → ∑ j ∈ Finset.range (i + 1), b j = ∑ j ∈ Finset.range (i + 1), c j) := by
  have key : ∀ (g : ℕ → ℤ) (M : ℕ), ∑ j ∈ Finset.range M, f j * g j =
      (∑ i ∈ Finset.range M, (f i - f (i + 1)) * ∑ j ∈ Finset.range (i + 1), g j) +
        f M * ∑ j ∈ Finset.range M, g j := by
    intro g M
    induction M with
    | zero => simp
    | succ M ih => simp only [Finset.sum_range_succ _ M, ih]; ring
  rw [key b L, key c L, hfL L le_rfl, zero_mul, zero_mul, add_zero, add_zero]
  have hle : ∀ i ∈ Finset.range L, (f i - f (i + 1)) * ∑ j ∈ Finset.range (i + 1), b j ≤
      (f i - f (i + 1)) * ∑ j ∈ Finset.range (i + 1), c j := fun i hi =>
    mul_le_mul_of_nonneg_left (h _ (by simpa using hi))
      (sub_nonneg.2 (hf (Nat.le_succ i)))
  refine ⟨Finset.sum_le_sum hle, fun he i hi hlt => ?_⟩
  exact mul_left_cancel₀ (by omega : f i - f (i + 1) ≠ 0)
    ((Finset.sum_eq_sum_iff_of_le hle).1 he i (Finset.mem_range.2 hi))

/-- Smaller partial sums with the same total have a larger moment, with equality only for equal
values. -/
theorem le_sum_index_mul {L : ℕ} {b c : ℕ → ℤ}
    (h : ∀ i ≤ L, ∑ j ∈ Finset.range i, b j ≤ ∑ j ∈ Finset.range i, c j)
    (ht : ∑ j ∈ Finset.range L, b j = ∑ j ∈ Finset.range L, c j) :
    (∑ j ∈ Finset.range L, (j : ℤ) * c j ≤ ∑ j ∈ Finset.range L, (j : ℤ) * b j) ∧
      (∑ j ∈ Finset.range L, (j : ℤ) * c j = ∑ j ∈ Finset.range L, (j : ℤ) * b j →
        ∀ j < L, b j = c j) := by
  set f : ℕ → ℤ := fun j => ((L - j : ℕ) : ℤ)
  have hf : Antitone f := fun i j hij => by simp only [f]; omega
  obtain ⟨h1, h2⟩ := sum_mul_le_sum_mul hf (fun j hj => by simp only [f]; omega) h
  have e : ∀ g : ℕ → ℤ, ∑ j ∈ Finset.range L, f j * g j =
      (L : ℤ) * ∑ j ∈ Finset.range L, g j - ∑ j ∈ Finset.range L, (j : ℤ) * g j := fun g => by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    simp only [f, Nat.cast_sub hj.le, sub_mul]
  rw [e, e, ht] at h1 h2
  refine ⟨by linarith, fun he j hj => ?_⟩
  have hp : ∀ i ≤ L, ∑ k ∈ Finset.range i, b k = ∑ k ∈ Finset.range i, c k := by
    intro i hi
    cases i with
    | zero => simp
    | succ i => exact h2 (by rw [he]) i hi (by simp only [f]; omega)
  have := hp (j + 1) hj
  rw [Finset.sum_range_succ, Finset.sum_range_succ, hp j hj.le] at this
  linarith

end YoungDiagram
