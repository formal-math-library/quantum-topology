import Canon.FieldTheory.IsRealClosed.Basic
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Rat.Lemmas
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

namespace IsRealClosedSanity

open Polynomial Filter

/-- `2` is not a square in `ℤ`. -/
theorem int_not_isSquare_two : ¬ IsSquare (2 : ℤ) := by
  rintro ⟨r, hr⟩
  have h1 : r ≤ 1 := by nlinarith
  have h2 : -1 ≤ r := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (neg_le_iff_add_nonneg.1 h2)]

/-- `ℚ` is not real closed, since neither `2` nor `-2` is a square in `ℚ`. -/
theorem rat_not_isRealClosed : ¬ IsRealClosed ℚ := by
  intro h
  rcases IsRealClosed.isSquare_or_isSquare_neg (2 : ℚ) with h2 | h2
  · rw [Rat.isSquare_iff] at h2
    exact int_not_isSquare_two
      (by simpa only [Int.isSquare_ofNat_iff, Rat.num_ofNat] using h2.1)
  · exact absurd h2.nonneg (by norm_num)

/-- Every real polynomial of odd degree has a real root (intermediate value theorem
applied between `-∞` and `+∞`). -/
theorem real_exists_isRoot_of_odd_natDegree {f : ℝ[X]} (hf : Odd f.natDegree) :
    ∃ x, f.IsRoot x := by
  have hdeg : 0 < f.degree := natDegree_pos_iff_degree_pos.mp hf.pos
  have hf0 : f ≠ 0 := ne_zero_of_degree_gt hdeg
  set g : ℝ[X] := f.comp (-X) with hg
  have hgnat : g.natDegree = f.natDegree := by
    simp only [hg, natDegree_comp, natDegree_neg, natDegree_X, mul_one]
  have hgdeg : 0 < g.degree := natDegree_pos_iff_degree_pos.mp (hgnat ▸ hf.pos)
  have hglc : g.leadingCoeff = -f.leadingCoeff := by
    rw [hg, leadingCoeff_comp (by simp only [natDegree_neg, natDegree_X, ne_eq, one_ne_zero,
      not_false_eq_true]), leadingCoeff_neg, leadingCoeff_X, hf.neg_one_pow,
      mul_neg_one]
  have hbot : ∀ {l : Filter ℝ}, Tendsto (fun x => eval x g) atTop l →
      Tendsto (fun x => eval x f) atBot l := by
    intro l h
    exact (h.comp tendsto_neg_atBot_atTop).congr (fun x => by
      simp only [hg, eval_comp, eval_neg, eval_X, Function.comp_apply, neg_neg])
  rcases lt_or_gt_of_ne (leadingCoeff_ne_zero.mpr hf0) with hlc | hlc
  · obtain ⟨x, hx⟩ := Continuous.surjective' f.continuous
      (hbot (tendsto_atTop_of_leadingCoeff_nonneg g hgdeg (by rw [hglc]; linarith)))
      (tendsto_atBot_of_leadingCoeff_nonpos f hdeg hlc.le) 0
    exact ⟨x, hx⟩
  · obtain ⟨x, hx⟩ := Continuous.surjective f.continuous
      (tendsto_atTop_of_leadingCoeff_nonneg f hdeg hlc.le)
      (hbot (tendsto_atBot_of_leadingCoeff_nonpos g hgdeg (by rw [hglc]; linarith))) 0
    exact ⟨x, hx⟩

/-- `ℚ` is formally real (`-1` is not a sum of squares,
and, equivalently, a vanishing sum of squares has all terms zero) but not real closed. -/
theorem rat_formallyReal_not_isRealClosed :
    IsSemireal ℚ ∧ IsFormallyReal ℚ ∧ ¬ IsRealClosed ℚ :=
  ⟨inferInstance, inferInstance, rat_not_isRealClosed⟩

/-- `ℝ` is real closed and `ℚ` is not. -/
theorem real_isRealClosed_rat_not : IsRealClosed ℝ ∧ ¬ IsRealClosed ℚ :=
  ⟨IsRealClosed.of_linearOrderedField (fun hx => ⟨√_, (Real.mul_self_sqrt hx).symm⟩)
    real_exists_isRoot_of_odd_natDegree, rat_not_isRealClosed⟩

/-- `ℂ` is not semireal, since `-1 = I * I + 0` is a sum of squares. -/
theorem complex_not_isSemireal : ¬ IsSemireal ℂ := fun h =>
  h.one_add_ne_zero (IsSumSq.sq_add Complex.I IsSumSq.zero)
    (by simp only [Complex.I_mul_I, add_zero, add_neg_cancel])

/-- Degenerate case of `nt-def-formally-real-field`: the zero ring is not semireal
(`1 + 0 = 0`; this is where `IsSemireal` and `IsFormallyReal` part ways), and neither is the
algebraically closed field `ℂ`. -/
theorem unit_not_isSemireal_complex_not_isSemireal : ¬ IsSemireal Unit ∧ ¬ IsSemireal ℂ :=
  ⟨fun h => h.one_add_ne_zero IsSumSq.zero rfl, complex_not_isSemireal⟩

/-- Degenerate case of `nt-def-real-closed-field`: the algebraically closed field `ℂ` is not real
closed, since `-1` is a square in it. -/
theorem complex_not_isRealClosed : ¬ IsRealClosed ℂ := fun h =>
  complex_not_isSemireal h.toIsSemireal

end IsRealClosedSanity
