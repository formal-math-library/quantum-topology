/-
The inverse of an odd symplectic pairing on the fibres.
-/
import Canon.FieldTheory.BV.ClassicalTheory
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
# Symmetry of the coevaluation

The inverse of a pairing of degree `-1` lives in total degree one and is a symmetric matrix.

## Main results

* `BVTheory.PairedBundle.coevaluation_eq_zero`: its degree.
* `BVTheory.PairedBundle.coevaluation_swap`: its symmetry.
-/

open scoped Manifold ContDiff Matrix

noncomputable section

universe u

namespace BVTheory.PairedBundle

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [MeasurableSpace M] (T : PairedBundle n M) (x : M)

theorem pairing_transpose : (T.pairing x)ᵀ = -T.pairing x := by
  ext a b
  rw [Matrix.transpose_apply, Matrix.neg_apply, T.pairing_swap]
  by_cases h : T.bundle.degree a + T.bundle.degree b = 1
  · have he : Even (T.bundle.degree a * T.bundle.degree b) := by
      have hb : T.bundle.degree b = 1 - T.bundle.degree a := by omega
      rcases Int.even_or_odd (T.bundle.degree a) with ha | ha
      · exact ha.mul_right _
      · exact (hb ▸ (odd_one.sub_odd ha)).mul_left _
    simp [he.neg_one_zpow]
  · simp [T.pairing_eq_zero x a b h]

private theorem pairing_mul_coevaluation_transpose (e b : Fin T.bundle.size) :
    ∑ f, T.pairing x e f * T.coevaluation x b f = -((-1 : ℝ) ^ T.bundle.degree b * T.bundle.proj x b e) := by
  have h := T.coevaluation_pairing x b e
  simp only [mul_assoc, ← Finset.mul_sum] at h
  have hP : ∀ f, T.pairing x e f = -T.pairing x f e := fun f =>
    congrFun (congrFun (T.pairing_transpose x) f) e
  have h2 : (-1 : ℝ) ^ T.bundle.degree b * (-1 : ℝ) ^ T.bundle.degree b = 1 := by
    simp only [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← two_mul]
    exact (even_two_mul _).neg_one_zpow
  calc ∑ f, T.pairing x e f * T.coevaluation x b f
      = -∑ f, T.coevaluation x b f * T.pairing x f e := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun f _ => by rw [hP f]; ring
    _ = -((-1 : ℝ) ^ T.bundle.degree b * T.bundle.proj x b e) := by
        rw [← h]
        linear_combination (∑ f, T.coevaluation x b f * T.pairing x f e) * h2

private theorem coevaluation_mul_proj (a b : Fin T.bundle.size) :
    ∑ e, T.coevaluation x a e * T.bundle.proj x e b = T.coevaluation x a b := by
  have h : T.coevaluation x * T.bundle.proj x = T.coevaluation x := by
    conv_lhs => rw [← T.coevaluation_eq x]
    rw [Matrix.mul_assoc, T.bundle.proj_mul_proj, T.coevaluation_eq]
  exact (Matrix.mul_apply ..).symm.trans (congrFun (congrFun h a) b)

private theorem proj_symm (e b : Fin T.bundle.size) :
    T.bundle.proj x e b = T.bundle.proj x b e :=
  (congrFun (congrFun (T.bundle.proj_transpose x) e) b).symm

/-- The coevaluation has total degree one. -/
theorem coevaluation_eq_zero {a b : Fin T.bundle.size}
    (h : T.bundle.degree a + T.bundle.degree b ≠ 1) : T.coevaluation x a b = 0 := by
  rw [← T.coevaluation_mul_proj x a b]
  -- only the degree of `b` contributes
  have hdeg : ∀ e, T.coevaluation x a e * T.bundle.proj x e b =
      if T.bundle.degree a + T.bundle.degree e ≠ 1 then
        T.coevaluation x a e * T.bundle.proj x e b else 0 := fun e => by
    by_cases he : T.bundle.degree e = T.bundle.degree b
    · rw [if_pos (he ▸ h)]
    · simp [T.bundle.proj_eq_zero x e b he]
  have hproj : ∀ e, T.bundle.proj x e b =
      -((-1 : ℝ) ^ T.bundle.degree b * ∑ f, T.pairing x e f * T.coevaluation x b f) := fun e => by
    rw [T.pairing_mul_coevaluation_transpose x e b, T.proj_symm x e b]
    have h2 : (-1 : ℝ) ^ T.bundle.degree b * (-1 : ℝ) ^ T.bundle.degree b = 1 := by
      simp only [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← two_mul]
      exact (even_two_mul _).neg_one_zpow
    linear_combination -(T.bundle.proj x b e) * h2
  rw [Finset.sum_congr rfl fun e _ => hdeg e]
  simp only [hproj, Finset.mul_sum, mul_neg, ← Finset.sum_neg_distrib, Finset.ite_sum_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun f _ => ?_
  -- the pairing fixes the degree of `e` from that of `f`
  by_cases haf : T.bundle.degree a = T.bundle.degree f
  · refine Finset.sum_eq_zero fun e _ => ?_
    split_ifs with he
    · simp [T.pairing_eq_zero x e f (by omega)]
    · rfl
  · have hc : ∑ e, T.coevaluation x a e * T.pairing x e f = 0 := by
      have h0 := T.coevaluation_pairing x a f
      rw [T.bundle.proj_eq_zero x a f haf] at h0
      simp only [mul_assoc, ← Finset.mul_sum, mul_eq_zero] at h0
      exact h0.resolve_left (zpow_ne_zero _ (by norm_num))
    refine Eq.trans (Finset.sum_congr rfl fun e _ => ?_) (by
      rw [← Finset.sum_mul, hc, zero_mul] :
        ∑ e, T.coevaluation x a e * T.pairing x e f * -((-1 : ℝ) ^ T.bundle.degree b * T.coevaluation x b f) = 0)
    split_ifs with he
    · ring
    · by_cases hef : T.bundle.degree e + T.bundle.degree f = 1
      · exact absurd (by omega) haf
      · simp [T.pairing_eq_zero x e f hef]

/-- **The coevaluation is symmetric.** -/
theorem coevaluation_swap (a b : Fin T.bundle.size) :
    T.coevaluation x b a = T.coevaluation x a b := by
  -- both composites with the pairing are the projector up to sign
  have key : (-1 : ℝ) ^ T.bundle.degree b * T.coevaluation x a b = -((-1 : ℝ) ^ T.bundle.degree a * T.coevaluation x b a) := by
    have h1 : ∑ e, T.coevaluation x a e * ∑ f, T.pairing x e f * T.coevaluation x b f =
        -((-1 : ℝ) ^ T.bundle.degree b * T.coevaluation x a b) := by
      rw [← T.coevaluation_mul_proj x a b, Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun e _ => by
        rw [T.pairing_mul_coevaluation_transpose, T.proj_symm x b e]; ring
    have h3 : (-1 : ℝ) ^ T.bundle.degree a * (-1 : ℝ) ^ T.bundle.degree a = 1 := by
      simp only [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← two_mul]
      exact (even_two_mul _).neg_one_zpow
    have h2 : ∑ e, T.coevaluation x a e * ∑ f, T.pairing x e f * T.coevaluation x b f =
        (-1 : ℝ) ^ T.bundle.degree a * T.coevaluation x b a := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      calc ∑ f, ∑ e, T.coevaluation x a e * (T.pairing x e f * T.coevaluation x b f)
          = ∑ f, (-1 : ℝ) ^ T.bundle.degree a * T.bundle.proj x a f * T.coevaluation x b f := by
            refine Finset.sum_congr rfl fun f _ => ?_
            rw [← T.coevaluation_pairing x a f, Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun e _ => by
              linear_combination
                -(T.coevaluation x a e * T.pairing x e f * T.coevaluation x b f) * h3
        _ = (-1 : ℝ) ^ T.bundle.degree a * T.coevaluation x b a := by
            rw [← T.coevaluation_mul_proj x b a, Finset.mul_sum]
            exact Finset.sum_congr rfl fun f _ => by rw [T.proj_symm x a f]; ring
    linarith
  by_cases h : T.bundle.degree a + T.bundle.degree b = 1
  · have hs : (-1 : ℝ) ^ T.bundle.degree b = -(-1 : ℝ) ^ T.bundle.degree a := by
      simp only [show T.bundle.degree b = 1 - T.bundle.degree a by omega,
        zpow_sub₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_one, div_eq_mul_inv, ← inv_zpow]
      norm_num
    rw [hs] at key
    have h0 : (-1 : ℝ) ^ T.bundle.degree a * (T.coevaluation x b a - T.coevaluation x a b) = 0 := by linarith
    exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left (zpow_ne_zero _ (by norm_num)))
  · rw [T.coevaluation_eq_zero x h, T.coevaluation_eq_zero x (by omega)]

end BVTheory.PairedBundle
