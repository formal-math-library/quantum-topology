/-
Increasing coordinates through given points, towards Habiro's Theorem 5.12.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Increasing coordinates through given points

Any finite increasing list of points of the line is carried to any other by a smooth map of the
whole line with positive derivative.

## Main results

* `Canon.SlabTangle.exists_increasing_apply_eq`
-/

noncomputable section

open scoped ContDiff
open Real

namespace Canon.SlabTangle

/-- Between two increasing lists of points there is a smooth increasing coordinate. -/
theorem exists_increasing_apply_eq {M : ℕ} {a b : Fin M → ℝ} (ha : StrictMono a)
    (hb : StrictMono b) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ x, 0 < deriv f x) ∧ ∀ i, f (a i) = b i := by
  rcases M with - | M
  · exact ⟨id, contDiff_id, fun x => by simp, fun i => i.elim0⟩
  set A : Fin M → ℝ := fun j => a j.succ - a j.castSucc with hA
  set B : Fin M → ℝ := fun j => b j.succ - b j.castSucc with hB
  have hApos : ∀ j, 0 < A j := fun j => sub_pos.2 (ha Fin.castSucc_lt_succ)
  have hBpos : ∀ j, 0 < B j := fun j => sub_pos.2 (hb Fin.castSucc_lt_succ)
  obtain ⟨δ, hδ, hδle⟩ : ∃ δ > (0 : ℝ), ∀ j, δ * A j ≤ B j := by
    refine ⟨(1 + ∑ j, A j / B j)⁻¹, ?_, fun j => ?_⟩
    · have : 0 ≤ ∑ j, A j / B j := Finset.sum_nonneg fun j _ => (div_pos (hApos j) (hBpos j)).le
      positivity
    · have h1 : A j / B j ≤ ∑ j, A j / B j := Finset.single_le_sum
        (fun j _ => (div_pos (hApos j) (hBpos j)).le) (Finset.mem_univ j)
      have h2 : 0 < 1 + ∑ j, A j / B j := by linarith [div_pos (hApos j) (hBpos j)]
      rw [inv_mul_le_iff₀ h2]
      calc A j = A j / B j * B j := (div_mul_cancel₀ _ (hBpos j).ne').symm
        _ ≤ (1 + ∑ j, A j / B j) * B j := mul_le_mul_of_nonneg_right (by linarith) (hBpos j).le
  set f : ℝ → ℝ := fun x => b 0 + δ * (x - a 0) +
    ∑ j : Fin M, (B j - δ * A j) * smoothTransition ((x - a j.castSucc) / A j) with hf
  set R : ℝ → ℝ := fun x =>
    ∑ j : Fin M, (B j - δ * A j) * smoothTransition ((x - a j.castSucc) / A j) with hR
  have hRs : ContDiff ℝ ∞ R := ContDiff.sum fun j _ =>
    contDiff_const.mul (smoothTransition.contDiff.comp
        ((contDiff_id.sub contDiff_const).div_const _))
  have hRm : Monotone R := fun x y hxy => Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (smoothTransition.monotone
      (div_le_div_of_nonneg_right (by linarith) (hApos j).le)) (sub_nonneg.2 (hδle j))
  have hlin : ∀ x : ℝ, HasDerivAt (fun y => b 0 + δ * (y - a 0)) δ x := fun x => by
    simpa using (((hasDerivAt_id x).sub_const (a 0)).const_mul δ).const_add (b 0)
  refine ⟨f, ((contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))).add hRs),
    fun x => ?_, fun i => ?_⟩
  · have h := (hlin x).add (hRs.differentiable (by simp) x).hasDerivAt
    show 0 < deriv ((fun y => b 0 + δ * (y - a 0)) + R) x
    rw [h.deriv]
    linarith [hRm.deriv_nonneg (x := x)]
  · have hstep : ∀ (j : Fin M) (i : Fin (M + 1)),
        smoothTransition ((a i - a j.castSucc) / A j) = if j.castSucc < i then 1 else 0 := by
      intro j i
      split_ifs with h
      · refine smoothTransition.one_of_one_le ((one_le_div (hApos j)).2 ?_)
        linarith [ha.monotone (show j.succ ≤ i from Fin.castSucc_lt_iff_succ_le.1 h),
          show A j = a j.succ - a j.castSucc from rfl]
      · exact smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.2 (ha.monotone (not_lt.1 h))) (hApos j).le)
    simp only [hf, hstep, mul_ite, mul_one, mul_zero]
    induction i using Fin.induction with
    | zero => simp
    | succ i ih =>
      have hsplit : ∀ j : Fin M,
          (if j.castSucc < i.succ then B j - δ * A j else 0) =
            (if j.castSucc < i.castSucc then B j - δ * A j else 0) +
              if j = i then B j - δ * A j else 0 := by
        intro j
        rcases lt_trichotomy j i with h | rfl | h
        · rw [if_pos (Fin.castSucc_lt_succ_iff.2 h.le), if_pos (Fin.castSucc_lt_castSucc_iff.2 h),
            if_neg h.ne, add_zero]
        · rw [if_pos Fin.castSucc_lt_succ, if_neg (lt_irrefl _), if_pos rfl, zero_add]
        · rw [if_neg fun h' => (Fin.castSucc_lt_succ_iff.1 h').not_gt h,
            if_neg fun h' => (Fin.castSucc_lt_castSucc_iff.1 h').not_gt h, if_neg h.ne',
            add_zero]
      rw [Finset.sum_congr rfl fun j _ => hsplit j, Finset.sum_add_distrib,
        Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
      simp only [hA, hB] at ih ⊢
      linear_combination ih

end Canon.SlabTangle
