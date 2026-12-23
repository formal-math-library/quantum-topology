import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Matrices dominant by columns

In a real matrix whose diagonal entries outweigh the other entries of their columns the rows are
independent, and the solution of a unit vector is positive in its place.  With them, the covectors
dual to independent vectors and small facts on sums over initial segments of `Fin n`.

## Main results

* `Matrix.linearIndependent_of_dominant`: independence.
* `Matrix.exists_dotProduct_eq_single_of_dominant`: the solution of a unit vector.
-/

open Set Filter Matrix
open scoped Topology

namespace Matrix

variable {n : ℕ}

/-- Independent vectors take every value under some covector. -/
theorem exists_dotProduct_eq {ι : Type*} [Finite ι] {v : ι → Fin n → ℝ}
    (hv : LinearIndependent ℝ v) (t : ι → ℝ) : ∃ a : Fin n → ℝ, ∀ q, a ⬝ᵥ v q = t q := by
  classical
  cases nonempty_fintype ι
  obtain ⟨f, hf⟩ := LinearMap.exists_leftInverse_of_injective (Fintype.linearCombination ℝ v)
    (LinearMap.ker_eq_bot.2 hv.fintypeLinearCombination_injective)
  refine ⟨fun i ↦ t ⬝ᵥ f (Pi.single i 1), fun q ↦ ?_⟩
  have hq : f (v q) = Pi.single q 1 := by
    simpa [Fintype.linearCombination_apply_single] using DFunLike.congr_fun hf (Pi.single q 1)
  conv_rhs => rw [show t q = t ⬝ᵥ f (v q) by simp [hq]]
  conv_rhs => rw [pi_eq_sum_univ' (v q)]
  simp only [dotProduct, mul_comm, Finset.mul_sum, map_sum, map_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, mul_left_comm]
  rw [Finset.sum_comm]

/-- In a matrix dominant by columns the solution of a unit vector is positive in its place. -/
theorem pos_of_dominant {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : ∀ q, ∑ p ∈ Finset.univ.erase q, |A p q| < A q q) {y : ι → ℝ} {m : ι}
    (hy : A *ᵥ y = Pi.single m 1) : 0 < y m := by
  by_contra! hm
  let s : ι → ℝ := fun i ↦ if 0 < y i then 1 else -1
  have hs : ∀ i, y i * s i = |y i| ∧ |s i| = 1 := fun i ↦ by
    by_cases h : 0 < y i
    · simp [s, h, abs_of_pos h]
    · simp [s, h, abs_of_nonpos (not_lt.1 h)]
  have h1 : ∑ i, s i * (A *ᵥ y) i = -1 := by
    simp [hy, Pi.single_apply, s, hm.not_gt]
  have h2 : 0 ≤ ∑ i, s i * (A *ᵥ y) i := by
    simp only [mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_nonneg fun q _ ↦ ?_
    have e : ∑ i, s i * (A i q * y q) =
        |y q| * (A q q) + y q * ∑ i ∈ Finset.univ.erase q, s i * A i q := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q), Finset.mul_sum]
      congr 1
      · rw [← (hs q).1]
        ring
      · exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [e]
    have hb : |y q * ∑ i ∈ Finset.univ.erase q, s i * A i q| ≤ |y q| * A q q := by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (abs_nonneg _)
      simpa [abs_mul, (hs _).2] using (hA q).le
    linarith [neg_abs_le (y q * ∑ i ∈ Finset.univ.erase q, s i * A i q)]
  linarith

/-- The rows of a matrix dominant by columns are independent. -/
theorem linearIndependent_of_dominant {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {b : ι → κ → ℝ} {e : ι → κ → ℝ} {s : ι → ℝ}
    (hA : ∀ q, ∑ p ∈ Finset.univ.erase q, |s q * (b p ⬝ᵥ e q)| < s q * (b q ⬝ᵥ e q)) :
    LinearIndependent ℝ b := by
  refine Fintype.linearIndependent_iff.2 fun c hc ↦ congrFun ?_
  refine Matrix.eq_zero_of_vecMul_eq_zero (M := Matrix.of fun p q ↦ s q * (b p ⬝ᵥ e q))
    (det_ne_zero_of_sum_col_lt_diag fun q ↦ ?_) ?_
  · simp only [Matrix.of_apply, Real.norm_eq_abs]
    exact (hA q).trans_le (le_abs_self _)
  · funext q
    have := congrArg (· ⬝ᵥ e q) hc
    simp only [sum_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct] at this
    simp only [vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply] at this ⊢
    rw [← mul_zero (s q), ← this, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by ring

/-- A vector which a matrix dominant by columns pairs to a unit vector, positive in its place. -/
theorem exists_dotProduct_eq_single_of_dominant {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] {b : ι → κ → ℝ} {e : ι → κ → ℝ} {s : ι → ℝ}
    (hA : ∀ q, ∑ p ∈ Finset.univ.erase q, |s q * (b p ⬝ᵥ e q)| < s q * (b q ⬝ᵥ e q)) (m : ι) :
    ∃ y : ι → ℝ, 0 < y m ∧
      ∀ p, b p ⬝ᵥ ∑ q, (y q * s q) • e q = (Pi.single m 1 : ι → ℝ) p := by
  let A : Matrix ι ι ℝ := Matrix.of fun p q ↦ s q * (b p ⬝ᵥ e q)
  have hdet : A.det ≠ 0 := det_ne_zero_of_sum_col_lt_diag fun q ↦
    (hA q).trans_le (le_abs_self _)
  have hy : A *ᵥ (A⁻¹ *ᵥ Pi.single m 1) = Pi.single m 1 := by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet), one_mulVec]
  refine ⟨_, pos_of_dominant (fun q ↦ hA q) hy, fun p ↦ ?_⟩
  conv_rhs => rw [← hy]
  simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun q _ ↦ by
    simp only [A, Matrix.of_apply]
    ring

end Matrix

namespace CobordismGeneral

variable {n : ℕ}

/-- One positive factor makes finitely many numbers smaller than given positive ones. -/
theorem exists_pos_forall_mul_lt {ι : Type*} [Finite ι] (a : ι → ℝ) {b : ι → ℝ}
    (hb : ∀ i, 0 < b i) : ∃ ε > (0 : ℝ), ∀ i, ε * a i < b i := by
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ i, ε * a i < b i := eventually_all.2 fun i ↦
    (continuous_id.mul continuous_const).continuousAt.eventually_lt_const (by simpa using hb i)
  obtain ⟨ε, hε, hε'⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  exact ⟨ε, hε', hε⟩

/-- A sum with one possibly nonzero term is at most that term or zero. -/
theorem sum_ite_val_eq_le_max {s : Finset (Fin n)} (M : ℕ) (c : ℝ) :
    (∑ p ∈ s, if (p : ℕ) = M then c else 0) ≤ max 0 c := by
  rcases em (∃ p ∈ s, (p : ℕ) = M) with ⟨p, hp, hpM⟩ | hno
  · rw [Finset.sum_eq_single p (fun l _ hl ↦ if_neg fun e ↦ hl (Fin.ext (e.trans hpM.symm)))
      (fun h ↦ absurd hp h), if_pos hpM]
    exact le_max_right _ _
  · rw [Finset.sum_eq_zero fun l hl ↦ if_neg fun e ↦ hno ⟨l, hl, e⟩]
    exact le_max_left _ _

/-- A sum over the other indices below a bound, read in the larger range. -/
theorem sum_erase_castLE {m : ℕ} (h : m ≤ n) (f : Fin n → ℝ) (q : Fin m) :
    ∑ p ∈ Finset.univ.erase q, f (p.castLE h) =
      ∑ p ∈ {p : Fin n | (p : ℕ) < m ∧ p ≠ q.castLE h}, f p := by
  refine Finset.sum_bij (fun p _ ↦ p.castLE h) (fun p hp ↦ ?_) (fun p _ p' _ e ↦
    Fin.castLE_injective h e) (fun p hp ↦ ?_) fun p _ ↦ rfl
  · simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hp
    simpa [Fin.ext_iff, p.2] using Fin.val_ne_of_ne hp
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact ⟨⟨p, hp.1⟩, by simpa [Fin.ext_iff] using hp.2, rfl⟩

end CobordismGeneral
