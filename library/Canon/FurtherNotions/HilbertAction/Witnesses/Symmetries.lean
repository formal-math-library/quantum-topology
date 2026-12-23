/-
The symmetries of the geometric action.
-/
import Canon.Lemmas.FurtherNotions.HilbertAction.FlagCoefficients
import Mathlib.Tactic.Ring

/-!
# Symmetries of the matrix coefficients

Conjugation with the ample line bundle `O(1)` permutes the generators.  The exchange of the two axes
of the plane transposes the diagrams.

## Main results

* `FurtherNotions.HilbertActionTests.prod_mul_flagCoefficient`: conjugation with `O(1)`.
* `FurtherNotions.HilbertActionTests.matrixCoefficient_transpose`: the exchange of the axes.
-/

noncomputable section

namespace FurtherNotions.HilbertActionTests

open Finset HilbertAction

variable {K : Type*} [Field K] {q t : K}

/-! ### The line bundle -/

/-- The weights of the boxes of a tableau. -/
theorem prod_weight {ν μ : YoungDiagram} {N : ℕ} (e : SkewTableau ν μ N) :
    ∏ i ∈ Icc 1 N, e.weight q t i = ∏ b ∈ μ.cells \ ν.cells, boxWeight q t b := by
  rw [← prod_coe_sort, ← prod_coe_sort (μ.cells \ ν.cells), ← e.1.prod_comp]
  exact prod_congr rfl fun i _ => dif_pos i.2

/-- If `M` grows by `N`, every box between the diagrams gives its weight once more. -/
theorem flagCoefficient_add_self (hq : q ≠ 0) (ht : t ≠ 0) {N : ℕ} (hN : 0 < N) (M : ℤ)
    (ν μ : YoungDiagram) :
    flagCoefficient q t N (M + N) ν μ =
      (∏ b ∈ μ.cells \ ν.cells, boxWeight q t b) * flagCoefficient q t N M ν μ := by
  have hk : Int.gcd N (M + N) = Int.gcd N M := by simp
  have hw : ∀ b, boxWeight q t b ≠ 0 := fun b => mul_ne_zero (pow_ne_zero _ hq) (pow_ne_zero _ ht)
  have hN' : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
  simp only [flagCoefficient, hk]
  split_ifs with h
  · rw [mul_left_comm (∏ b ∈ μ.cells \ ν.cells, boxWeight q t b),
      mul_sum _ _ (∏ b ∈ μ.cells \ ν.cells, boxWeight q t b)]
    refine congrArg (_ * ·) (sum_congr rfl fun e _ => ?_)
    have hχ : ∀ i, e.weight q t i ≠ 0 := fun i => by
      rw [SkewTableau.weight]
      split_ifs
      exacts [hw _, one_ne_zero]
    have e1 : ∏ i ∈ Icc 1 N, e.weight q t i ^ (i * (M + N) / N - (i - 1) * (M + N) / N) *
        (q * t * e.weight q t i - 1) = (∏ b ∈ μ.cells \ ν.cells, boxWeight q t b) *
          ∏ i ∈ Icc 1 N, e.weight q t i ^ (i * M / N - (i - 1) * M / N) *
            (q * t * e.weight q t i - 1) := by
      rw [← prod_weight e, ← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      rw [mul_add, mul_add, Int.add_mul_ediv_right _ _ hN', Int.add_mul_ediv_right _ _ hN',
        show i * M / N + i - ((i - 1) * M / N + (i - 1)) =
          1 + ((i : ℤ) * M / N - (i - 1) * M / N) by ring, zpow_add₀ (hχ i), zpow_one, mul_assoc]
    rw [e1]
    ring
  · rw [mul_zero]

/-- Conjugation with the line bundle `O(1)`, whose fibre at a fixed point has the weight of all
boxes, takes `P_(N,M)` to `P_(N,M+N)`. -/
theorem prod_mul_flagCoefficient (hq : q ≠ 0) (ht : t ≠ 0) {N : ℕ} (hN : 0 < N) (M : ℤ)
    (ν μ : YoungDiagram) :
    (∏ b ∈ ν.cells, boxWeight q t b) * flagCoefficient q t N (M + N) ν μ =
      (∏ b ∈ μ.cells, boxWeight q t b) * flagCoefficient q t N M ν μ := by
  rw [flagCoefficient_add_self hq ht hN]
  by_cases hle : ν ≤ μ
  · rw [← prod_sdiff (YoungDiagram.cells_subset_iff.2 hle)]
    ring
  · simp [flagCoefficient, hle]

/-! ### The axes -/

/-- Products over the boxes of a transposed diagram. -/
theorem prod_transpose (f : ℕ × ℕ → K) (μ : YoungDiagram) :
    ∏ b ∈ μ.transpose.cells, f b = ∏ b ∈ μ.cells, f b.swap :=
  prod_map _ _ _

theorem boxWeight_swap (b : ℕ × ℕ) : boxWeight t q b.swap = boxWeight q t b :=
  mul_comm _ _

theorem shuffleFactor_comm (x : K) : shuffleFactor t q x = shuffleFactor q t x := by
  rw [shuffleFactor, shuffleFactor, mul_comm t, mul_comm (x - t)]

theorem tangentClass_transpose (μ : YoungDiagram) :
    tangentClass t q μ.transpose = tangentClass q t μ := by
  rw [tangentClass, tangentClass, prod_transpose]
  refine prod_congr rfl fun b _ => ?_
  rw [YoungDiagram.rowLen_transpose, YoungDiagram.colLen_transpose, Prod.fst_swap, Prod.snd_swap]
  ring

theorem verticalCoefficient_transpose (k : ℤ) (μ : YoungDiagram) :
    verticalCoefficient t q k μ.transpose = verticalCoefficient q t k μ := by
  rw [verticalCoefficient, verticalCoefficient, mul_comm t, mul_comm (t ^ k - 1)]
  refine congrArg _ ((sum_map _ _ _).trans (sum_congr rfl fun b _ => ?_))
  exact congrArg (· ^ k) (boxWeight_swap b)

/-- The boxes of the transposed diagrams. -/
def transposeBoxes (ν μ : YoungDiagram) :
    ↥(μ.cells \ ν.cells) ≃ ↥(μ.transpose.cells \ ν.transpose.cells) :=
  (Equiv.prodComm ℕ ℕ).subtypeEquiv fun b => by simp [YoungDiagram.mem_transpose]

/-- The transposed tableaux. -/
def transposeTableaux (ν μ : YoungDiagram) (N : ℕ) :
    SkewTableau ν μ N ≃ SkewTableau ν.transpose μ.transpose N :=
  ((Equiv.refl _).equivCongr (transposeBoxes ν μ)).subtypeEquiv fun e =>
    forall_congr' fun i => forall_congr' fun j =>
      show ((e i : ℕ × ℕ) ≤ e j → j ≤ i) ↔ ((e i : ℕ × ℕ).swap ≤ (e j : ℕ × ℕ).swap → j ≤ i) by
        rw [Prod.swap_le_swap]

theorem weight_transpose {ν μ : YoungDiagram} {N : ℕ} (e : SkewTableau ν μ N) :
    (transposeTableaux ν μ N e).weight t q = e.weight q t := funext fun i => by
  rw [SkewTableau.weight, SkewTableau.weight]
  split_ifs with h
  exacts [boxWeight_swap _, rfl]

theorem flagCoefficient_transpose (N : ℕ) (M : ℤ) (ν μ : YoungDiagram) :
    flagCoefficient t q N M ν.transpose μ.transpose = flagCoefficient q t N M ν μ := by
  simp only [flagCoefficient, tangentClass_transpose, prod_transpose,
    ← (transposeTableaux ν μ N).sum_comp, weight_transpose, boxWeight_swap, shuffleFactor_comm,
    mul_comm t q, mul_comm (t - 1), mul_comm (t ^ _ - 1)]
  classical exact if_congr YoungDiagram.transpose_le_iff rfl rfl

/-- The two axes of the plane are alike: if they are exchanged, the diagrams are transposed. -/
theorem matrixCoefficient_transpose (x : ℤ × ℤ) (ν μ : YoungDiagram) :
    matrixCoefficient t q x ν.transpose μ.transpose = matrixCoefficient q t x ν μ := by
  simp only [matrixCoefficient, flagCoefficient_transpose, verticalCoefficient_transpose]
  classical exact if_congr Iff.rfl (if_congr YoungDiagram.transpose_eq_iff rfl rfl) rfl

end FurtherNotions.HilbertActionTests

end
