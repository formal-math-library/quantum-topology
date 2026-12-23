/-
Nondegeneracy over Laurent series of a loop-counting pairing whose diagonal has most loops.
-/
import Mathlib.RingTheory.LaurentSeries
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Loop-counting pairings over Laurent series

Let `δ = q + q⁻¹` in the Laurent series over a commutative ring, and let `c i j` count the
circles of the closure of two crossingless pairings, so that `c i i = N` and `c i j < N` for
distinct `i`, `j`. The matrix `δ ^ c i j` is invertible over Laurent series: `q ^ N` times it
has power series entries and reduces to the identity modulo `q`.

## Main results

* `LaurentSeries.loopMatrix_isUnit_det`: the determinant is a unit.
* `LaurentSeries.eq_zero_of_forall_sum_mul_loop_pow_eq_zero`: the pairing is nondegenerate.
-/

open HahnSeries

namespace LaurentSeries

variable (A : Type*) [CommRing A] {ι : Type*}

/-- The matrix with entries the power `c i j` of the loop value `q + q⁻¹`. -/
noncomputable def loopMatrix (c : ι → ι → ℕ) : Matrix ι ι (LaurentSeries A) :=
  Matrix.of fun i j => (single (1 : ℤ) (1 : A) + single (-1) 1) ^ c i j

/-- The power series matrix that is `q ^ N` times the loop matrix. -/
noncomputable def scaledLoopMatrix (N : ℕ) (c : ι → ι → ℕ) : Matrix ι ι (PowerSeries A) :=
  Matrix.of fun i j => (PowerSeries.X ^ 2 + 1) ^ c i j * PowerSeries.X ^ (N - c i j)

variable {A}

/-- The loop matrix times `q ^ N` has power series entries. -/
theorem smul_loopMatrix {N : ℕ} {c : ι → ι → ℕ} (h : ∀ i j, c i j ≤ N) :
    (single (1 : ℤ) (1 : A)) ^ N • loopMatrix A c =
      (scaledLoopMatrix A N c).map (HahnSeries.ofPowerSeries ℤ A) := by
  ext1 i j
  have hq : single (1 : ℤ) (1 : A) * single (-1) 1 = 1 := by
    rw [single_mul_single]
    simp
  simp only [Matrix.smul_apply, smul_eq_mul, loopMatrix, scaledLoopMatrix, Matrix.of_apply,
    Matrix.map_apply, map_mul, map_pow, map_add, map_one, HahnSeries.ofPowerSeries_X]
  conv_lhs => rw [← Nat.add_sub_cancel' (h i j), pow_add, mul_right_comm, ← mul_pow]
  congr 2
  rw [mul_add, hq, sq]

variable [Fintype ι] [DecidableEq ι]

/-- A loop matrix with the most loops exactly on the diagonal has unit determinant over Laurent
series. -/
theorem loopMatrix_isUnit_det {N : ℕ} {c : ι → ι → ℕ} (hdiag : ∀ i, c i i = N)
    (hlt : ∀ i j, i ≠ j → c i j < N) : IsUnit (loopMatrix A c).det := by
  have hle : ∀ i j, c i j ≤ N := fun i j => by
    by_cases h : i = j
    · exact h ▸ (hdiag i).le
    · exact (hlt i j h).le
  have h1 : (scaledLoopMatrix A N c).map (PowerSeries.constantCoeff (R := A)) = 1 := by
    ext i j
    simp only [Matrix.map_apply, scaledLoopMatrix, Matrix.of_apply, map_mul, map_pow, map_add,
      map_one, PowerSeries.constantCoeff_X]
    by_cases h : i = j
    · subst h
      simp [hdiag]
    · simp [Matrix.one_apply_ne h, zero_pow (Nat.sub_ne_zero_of_lt (hlt i j h))]
  have h2 : IsUnit (scaledLoopMatrix A N c).det := by
    rw [PowerSeries.isUnit_iff_constantCoeff, RingHom.map_det, RingHom.mapMatrix_apply, h1,
      Matrix.det_one]
    exact isUnit_one
  have h3 : IsUnit ((scaledLoopMatrix A N c).map (HahnSeries.ofPowerSeries ℤ A)).det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact h2.map _
  rw [← smul_loopMatrix hle, Matrix.det_smul] at h3
  exact (IsUnit.mul_iff.1 h3).2

/-- A family of Laurent series that pairs to zero with every diagram under a loop-counting
pairing with the most loops exactly on the diagonal is zero. -/
theorem eq_zero_of_forall_sum_mul_loop_pow_eq_zero {N : ℕ} {c : ι → ι → ℕ}
    (hdiag : ∀ i, c i i = N) (hlt : ∀ i j, i ≠ j → c i j < N) (x : ι → LaurentSeries A)
    (h : ∀ j, ∑ i, x i * (single (1 : ℤ) (1 : A) + single (-1) 1) ^ c i j = 0) : x = 0 := by
  have hinj := Matrix.vecMul_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).2 (loopMatrix_isUnit_det (A := A) hdiag hlt))
  refine hinj ?_
  simp only [Matrix.zero_vecMul]
  exact funext h

end LaurentSeries
