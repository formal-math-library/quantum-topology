/-
The correction of merged logarithms near east infinity.
-/
import Canon.Lemmas.RiemannSurface.SectorLogarithm
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Merging logarithms

Away from the origin the sum of `κ j log (z - δ j)` is the logarithm of one merged point with a
correction `∑ κ j log (1 - δ j / z)`, which is smooth in `δ` and `z` together for all small `δ`
of any signs and order, vanishes with `δ` and is real on the axis.  Through it the equation of
the curves near merged levels extends across the diagonals.

## Main results

* `BorderedFloer.Strips.East.sum_upperLog_sub`: the merged logarithm.
* `BorderedFloer.Strips.East.contDiffAt_correction`: smoothness.
-/

open Set Filter Complex SectorPuncture
open scoped ComplexConjugate Real Topology ContDiff

noncomputable section

namespace BorderedFloer.Strips.East

variable {m : ℕ}

/-- The difference between logarithms at the points `δ` and those at the origin. -/
def correction (κ δ : Fin m → ℝ) (z : ℂ) : ℂ :=
  ∑ j, (κ j : ℂ) * log (1 - δ j / z)

variable {κ δ : Fin m → ℝ} {z : ℂ}

/-- The arguments of the logarithms stay in the right half-plane. -/
theorem re_one_sub_div_pos {s : ℝ} (hs : |s| < ‖z‖) : 0 < (1 - (s : ℂ) / z).re := by
  have hlt : ‖(s : ℂ) / z‖ < 1 := by
    rw [norm_div, norm_real, Real.norm_eq_abs, div_lt_one ((abs_nonneg s).trans_lt hs)]
    exact hs
  have := re_le_norm ((s : ℂ) / z)
  simp only [sub_re, one_re]
  linarith

/-- **The merged logarithm.** -/
theorem sum_upperLog_sub (hz : 0 ≤ z.im) (hδ : ∀ j, |δ j| < ‖z‖) (hz0 : z ≠ 0) :
    ∑ j, (κ j : ℂ) * upperLog (z - δ j) =
      ((∑ j, κ j : ℝ) : ℂ) * upperLog z + correction κ δ z := by
  rw [correction, ofReal_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_add, ← upperLog_mul hz hz0 (re_one_sub_div_pos (hδ j)), mul_sub, mul_one,
    mul_div_cancel₀ _ hz0]

/-- The correction vanishes with the points. -/
theorem correction_zero (κ : Fin m → ℝ) (z : ℂ) : correction κ 0 z = 0 := by
  simp [correction]

/-- The correction commutes with conjugation, so it is real on the axis. -/
theorem correction_conj (hδ : ∀ j, |δ j| < ‖z‖) :
    correction κ δ (conj z) = conj (correction κ δ z) := by
  rw [correction, correction, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, conj_ofReal, show (1 : ℂ) - δ j / conj z = conj (1 - (δ j : ℂ) / z) by simp,
    Complex.log_conj _ fun h => ?_]
  exact (re_one_sub_div_pos (hδ j)).not_gt (Complex.arg_eq_pi_iff.1 h).1

/-- **The correction is smooth in the points and the variable together.** -/
theorem contDiffAt_correction {n : ℕ∞} (κ : Fin m → ℝ) (hδ : ∀ j, |δ j| < ‖z‖) :
    ContDiffAt ℝ n (fun x : (Fin m → ℝ) × ℂ => correction κ x.1 x.2) (δ, z) := by
  refine ContDiffAt.sum fun j _ => contDiffAt_const.mul ?_
  have hz0 : z ≠ 0 := norm_pos_iff.1 ((abs_nonneg _).trans_lt (hδ j))
  have hlog : ContDiffAt ℝ n log (1 - (δ j : ℂ) / z) :=
    ((contDiffAt_log (Or.inl (re_one_sub_div_pos (hδ j)))).restrict_scalars ℝ)
  have hof : ContDiffAt ℝ n (fun x : (Fin m → ℝ) × ℂ => ((x.1 j : ℝ) : ℂ)) (δ, z) :=
    ofRealCLM.contDiff.contDiffAt.comp _ ((contDiffAt_apply ℝ ℝ j δ).comp (δ, z) contDiffAt_fst)
  exact hlog.comp (δ, z) (contDiffAt_const.sub (hof.mul (contDiffAt_snd.inv hz0)))

/-- The correction is holomorphic outside the disc that holds the points. -/
theorem differentiableAt_correction (κ : Fin m → ℝ) (hδ : ∀ j, |δ j| < ‖z‖) :
    DifferentiableAt ℂ (correction κ δ) z := by
  refine DifferentiableAt.fun_sum fun j _ => DifferentiableAt.const_mul ?_ _
  refine DifferentiableAt.clog (f := fun w : ℂ => 1 - (δ j : ℂ) / w) ?_
    (Or.inl (re_one_sub_div_pos (hδ j)))
  have hz0 : z ≠ 0 := norm_pos_iff.1 ((abs_nonneg _).trans_lt (hδ j))
  fun_prop (disch := assumption)

end BorderedFloer.Strips.East
