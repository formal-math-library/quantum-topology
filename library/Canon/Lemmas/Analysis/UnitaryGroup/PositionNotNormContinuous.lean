/-
The group of a position operator is not continuous in operator norm.
-/
import Canon.Lemmas.Analysis.UnitaryGroup.Schrodinger
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# The position group is only strongly continuous

For every `t ≠ 0` the operator `exp (i t q_i)` has distance at least one from the identity: it
moves by at least its norm a function supported where `t x_i` lies between `π / 2` and `3 π / 2`.
So `t ↦ exp (i t q_i)` is a strongly continuous unitary group that is not continuous in norm.

## Main results

* `Schrodinger.one_le_norm_positionGroup_sub_one`
* `Schrodinger.not_continuous_positionGroup`
-/

open MeasureTheory Filter Set
open scoped Topology

namespace Schrodinger

variable {I : Type*} [Fintype I]

/-- A member of the position group other than the identity is at distance at least one from it. -/
theorem one_le_norm_positionGroup_sub_one (i : I) {t : ℝ} (ht : t ≠ 0) :
    1 ≤ ‖positionGroup i t - 1‖ := by
  classical
  set d : ℝ := Real.pi / (2 * |t|) with hd
  have hd0 : 0 < d := by positivity
  set a : I → ℝ := fun j => if j = i then Real.pi / t - d else 0 with ha
  set b : I → ℝ := fun j => if j = i then Real.pi / t + d else 1 with hb
  have hpos : ∀ j, 0 < b j - a j := by
    intro j
    simp only [ha, hb]
    split_ifs <;> linarith
  set f : L2 I := indicatorConstLp 2 (measurableSet_Icc (a := a) (b := b))
    isCompact_Icc.measure_ne_top (1 : ℂ) with hfdef
  have hf : 0 < ‖f‖ := by
    rw [hfdef, norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, norm_one, one_mul,
      Measure.real, Real.volume_Icc_pi]
    refine Real.rpow_pos_of_pos (ENNReal.toReal_pos ?_ ?_) _
    · exact Finset.prod_ne_zero_iff.2 fun j _ => (ENNReal.ofReal_pos.2 (hpos j)).ne'
    · exact ENNReal.prod_ne_top fun j _ => ENNReal.ofReal_ne_top
  have hmove : ‖f‖ ≤ ‖(positionGroup i t - 1) f‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [Lp.coeFn_sub (positionGroup i t f) f,
      coeFn_phase ⟨fun x => t * x i, by fun_prop⟩ f,
      indicatorConstLp_coeFn (p := 2) (hs := measurableSet_Icc (a := a) (b := b))
        (hμs := isCompact_Icc.measure_ne_top) (c := (1 : ℂ))] with x hsub hph hind
    rw [sub_apply, one_apply_eq_self, hsub, Pi.sub_apply,
      show (positionGroup i t f : (I → ℝ) → ℂ) x = _ from hph, ← sub_one_mul, norm_mul]
    by_cases hx : x ∈ Icc a b
    · rw [hfdef, hind, indicator_of_mem hx, norm_one, mul_one, ContinuousMap.coe_mk]
      have hxi : |x i - Real.pi / t| ≤ d := by
        have h1 := hx.1 i
        have h2 := hx.2 i
        simp only [ha, hb, if_true] at h1 h2
        exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
      have hθ : |t * x i - Real.pi| ≤ Real.pi / 2 := by
        rw [show t * x i - Real.pi = t * (x i - Real.pi / t) by field_simp, abs_mul]
        refine (mul_le_mul_of_nonneg_left hxi (abs_nonneg t)).trans_eq ?_
        rw [hd]; field_simp
      have hcos : Real.cos (t * x i) ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [(abs_le.1 hθ).1])
          (by linarith [(abs_le.1 hθ).2])
      calc (1 : ℝ) ≤ |(Complex.exp (((t * x i : ℝ) : ℂ) * Complex.I) - 1).re| := by
            rw [Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.one_re,
              abs_of_nonpos (by linarith)]
            linarith
        _ ≤ _ := Complex.abs_re_le_norm _
    · simp [hfdef, hind, indicator_of_notMem hx]
  exact le_of_mul_le_mul_right
    ((one_mul ‖f‖).le.trans (hmove.trans ((positionGroup i t - 1).le_opNorm f))) hf

/-- The position group is not continuous in operator norm. -/
theorem not_continuous_positionGroup (i : I) : ¬ Continuous (positionGroup i) := by
  intro h
  have h0 := (unitaryGroup_positionGroup i).map_zero
  obtain ⟨ε, hε, hball⟩ := Metric.continuousAt_iff.1 (h.continuousAt (x := 0)) 1 one_pos
  have hlt := hball (show dist (ε / 2) 0 < ε by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; linarith)
  rw [dist_eq_norm, h0] at hlt
  exact (one_le_norm_positionGroup_sub_one i (half_pos hε).ne').not_gt hlt

end Schrodinger
