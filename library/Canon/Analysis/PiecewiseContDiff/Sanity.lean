/-
Tests of piecewise continuously differentiable functions.
-/
import Canon.Analysis.PiecewiseContDiff
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Real.Sqrt

/-!
# Tests of piecewise continuously differentiable functions

Continuously differentiable functions and the absolute value are piecewise `C¹`; the absolute
value is not `C¹`; piecewise `C¹` functions are continuous, so a step function is not one; the
continuous square root is not one either, having no derivative at `0`.
-/

namespace IsPiecewiseContDiffOnSanity

open Set

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A `C¹` function on an interval is piecewise `C¹` there. -/
theorem of_contDiffOn {f : ℝ → F} {a b : ℝ} (hab : a ≤ b) (hf : ContDiffOn ℝ 1 f (Icc a b)) :
    IsPiecewiseContDiffOn f a b := by
  refine ⟨1, ![a, b], ?_, rfl, rfl, fun i => ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · fin_cases i
    simpa using hf

/-- The absolute value is piecewise `C¹` on `[-1, 1]`. -/
theorem abs_neg_one_one : IsPiecewiseContDiffOn (fun t : ℝ => |t|) (-1) 1 := by
  refine ⟨2, ![-1, 0, 1], ?_, rfl, rfl, fun i => ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · fin_cases i
    · exact contDiff_neg.contDiffOn.congr fun t ht => abs_of_nonpos ht.2
    · exact contDiff_id.contDiffOn.congr fun t ht => abs_of_nonneg ht.1

/-- The absolute value, which is piecewise `C¹` on `[-1, 1]`, is not `C¹` there. -/
theorem not_contDiffOn_abs : ¬ ContDiffOn ℝ 1 (fun t : ℝ => |t|) (Icc (-1) 1) := fun h =>
  not_differentiableAt_abs_zero
    ((h.contDiffAt (Icc_mem_nhds (by norm_num) (by norm_num))).differentiableAt one_ne_zero)

/-- A piecewise `C¹` function is continuous on its interval. -/
theorem continuousOn {f : ℝ → F} {a b : ℝ} (h : IsPiecewiseContDiffOn f a b) :
    ContinuousOn f (Icc a b) := by
  obtain ⟨m, τ, hτ, rfl, rfl, hf⟩ := h
  suffices ∀ k : Fin (m + 1), ContinuousOn f (Icc (τ 0) (τ k)) from this _
  intro k
  induction k using Fin.induction with
  | zero => simp [continuousOn_singleton]
  | succ i ih =>
    rw [← Icc_union_Icc_eq_Icc (hτ (Fin.zero_le i.castSucc)) (hτ i.castSucc_le_succ)]
    exact ih.union_of_isClosed (hf i).continuousOn isClosed_Icc isClosed_Icc

/-- A step is not piecewise `C¹`: the pieces are closed, so the function is continuous. -/
theorem not_step :
    ¬ IsPiecewiseContDiffOn (fun t : ℝ => if t < 0 then (0 : ℝ) else 1) (-1) 1 := by
  intro h
  have hc := continuousOn h
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) hc
    (show (1 / 2 : ℝ) ∈ Icc _ _ by norm_num)
  simp only at ht
  split_ifs at ht <;> norm_num at ht

/-- The pieces cover the whole interval: the step is not piecewise `C¹` even though it is `C¹` on
the last quarter. -/
theorem not_step_of_contDiffOn_piece :
    ContDiffOn ℝ 1 (fun t : ℝ => if t < 0 then (0 : ℝ) else 1) (Icc (1 / 2) 1) ∧
      ¬ IsPiecewiseContDiffOn (fun t : ℝ => if t < 0 then (0 : ℝ) else 1) (-1) 1 :=
  ⟨(contDiffOn_const (c := (1 : ℝ))).congr fun t ht => if_neg (by linarith [ht.1]), not_step⟩

/-- Continuity is not enough: on `[0, 1]` the square root is continuous, and it is not piecewise
`C¹`, as on the first piece of positive length it would have a derivative at `0`. -/
theorem not_sqrt : ContinuousOn Real.sqrt (Icc 0 1) ∧ ¬ IsPiecewiseContDiffOn Real.sqrt 0 1 := by
  refine ⟨Real.continuous_sqrt.continuousOn, ?_⟩
  rintro ⟨m, τ, hτ, h0, h1, hf⟩
  obtain ⟨c, hc, hC⟩ : ∃ c, 0 < c ∧ ContDiffOn ℝ 1 Real.sqrt (Icc 0 c) := by
    by_contra hne
    have hz : ∀ k : Fin (m + 1), τ k = 0 := fun k => by
      induction k using Fin.induction with
      | zero => exact h0
      | succ i ih =>
        refine le_antisymm (le_of_not_gt fun hpos => hne ⟨τ i.succ, hpos, ?_⟩) ?_
        · simpa [ih] using hf i
        · exact ih ▸ hτ i.castSucc_le_succ
    exact zero_ne_one ((hz _).symm.trans h1)
  have hd := ((hC.differentiableOn one_ne_zero) 0 (left_mem_Icc.2 hc.le)).hasDerivWithinAt
  have hsq : HasDerivWithinAt (fun t : ℝ => t) 0 (Icc 0 c) 0 := by
    simpa using (hd.mul hd).congr (fun t ht => (Real.mul_self_sqrt ht.1).symm)
      (Real.mul_self_sqrt le_rfl).symm
  exact zero_ne_one ((uniqueDiffOn_Icc hc 0 (left_mem_Icc.2 hc.le)).eq_deriv (Icc 0 c) hsq
    (hasDerivWithinAt_id 0 _))

end IsPiecewiseContDiffOnSanity
