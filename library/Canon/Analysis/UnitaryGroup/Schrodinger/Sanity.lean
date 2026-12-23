/-
Tests for position and momentum on L²(ℝ^n).
-/
import Canon.Analysis.UnitaryGroup.Schrodinger
import Canon.Analysis.UnitaryGroup
import Canon.Lemmas.Analysis.UnitaryGroup.Schrodinger
import Canon.Lemmas.Analysis.UnitaryGroup.SchrodingerGenerator
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Tests for the Schrödinger representation

* `exp (i t q_i)` multiplies by `exp (i t x_i)` and `exp (i t p_i)` moves `x_i` by `t / 2π`;
* both are unitary groups;
* on the images of Schwartz functions the generator of the second is `(2 π i)⁻¹ ∂/∂x_i`;
* the positions commute among themselves, `[q_i, q_j] = 0`;
* they satisfy the relation of Weyl of `[p_i, q_j] = δ_ij / (2 π i)`.
-/

noncomputable section

open MeasureTheory
open scoped SchwartzMap

namespace Schrodinger.Sanity

variable {I : Type*} [Fintype I]

/-- `exp (i t q_i)` multiplies by `exp (i t x_i)`. -/
theorem coeFn_positionGroup (i : I) (t : ℝ) (f : L2 I) :
    (positionGroup i t f : (I → ℝ) → ℂ)
      =ᵐ[volume] fun x => Complex.exp ((t * x i : ℝ) * Complex.I) * f x :=
  coeFn_phase ⟨fun x => t * x i, by fun_prop⟩ f

/-- The measure is the Lebesgue measure and the exponent is two: the indicator of a cube of side
`4` has norm `2 ^ n` in `n` variables. -/
theorem norm_indicator_cube :
    ‖(indicatorConstLp 2 (measurableSet_Icc (a := fun _ : I => (0 : ℝ)) (b := fun _ : I => (4 : ℝ)))
      isCompact_Icc.measure_ne_top (1 : ℂ) : L2 I)‖ = 2 ^ Fintype.card I := by
  rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, norm_one, one_mul, Measure.real,
    Real.volume_Icc_pi, Finset.prod_const, Finset.card_univ, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by norm_num), sub_zero, ← Real.rpow_natCast,
    ← Real.rpow_mul (by norm_num), show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num,
    ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast]
  congr 1
  simp only [ENNReal.toReal_ofNat]
  ring

/-- The space is not a point: the interval `[0, 4]` has norm two. -/
theorem nontrivial_L2 : Nontrivial (L2 Unit) := by
  refine ⟨indicatorConstLp 2 (measurableSet_Icc (a := fun _ : Unit => (0 : ℝ))
      (b := fun _ : Unit => (4 : ℝ))) isCompact_Icc.measure_ne_top (1 : ℂ), 0, fun h => ?_⟩
  have := congrArg norm h
  rw [norm_indicator_cube, norm_zero] at this
  norm_num at this

variable [DecidableEq I]

/-- `exp (i t p_i)` moves the variable `x_i` by `t / 2π`, in the positive direction. -/
theorem coeFn_momentumGroup (i : I) (t : ℝ) (f : L2 I) :
    (momentumGroup i t f : (I → ℝ) → ℂ)
      =ᵐ[volume] fun x => f (x + Pi.single i (t / (2 * Real.pi))) :=
  coeFn_translation _ f

/-- Both families are unitary groups. -/
theorem unitaryGroups (i : I) :
    UnitaryGroup (positionGroup i) ∧ UnitaryGroup (momentumGroup i) :=
  ⟨unitaryGroup_positionGroup i, unitaryGroup_momentumGroup i⟩

/-- The momentum is `(2 π i)⁻¹ ∂/∂x_i` on Schwartz functions. -/
theorem generator_momentumGroup (i : I) (f : 𝓢(I → ℝ, ℂ)) :
    ∃ h : f.toLp 2 volume ∈ (UnitaryGroup.generator (momentumGroup i)).domain,
      UnitaryGroup.generator (momentumGroup i) ⟨f.toLp 2 volume, h⟩ =
        (2 * Real.pi * Complex.I)⁻¹ •
          (LineDeriv.lineDerivOp (Pi.single i (1 : ℝ) : I → ℝ) f).toLp 2 volume := by
  set v : I → ℝ := Pi.single i 1
  have h1 : HasDerivAt (fun t : ℝ => momentumGroup i t (f.toLp 2 volume))
      ((1 / (2 * Real.pi)) • (LineDeriv.lineDerivOp v f).toLp 2 volume) 0 := by
    have h2 := hasDerivAt_translation f v
    rw [show (0 : ℝ) = 0 * (1 / (2 * Real.pi)) by simp] at h2
    refine (h2.scomp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).mul_const (1 / (2 * Real.pi)))).congr_of_eventuallyEq
      ?_ |>.congr_deriv (by simp)
    refine .of_forall fun t => ?_
    simp only [Function.comp_apply, momentumGroup, v, ← Pi.single_smul, smul_eq_mul, mul_one]
    rw [id, mul_one_div]
  refine ⟨h1.differentiableAt, ?_⟩
  change -Complex.I • deriv (fun t => momentumGroup i t (f.toLp 2 volume)) 0 = _
  rw [h1.deriv, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
  congr 1
  simp only [RCLike.ofReal_alg, Complex.real_smul, mul_one]
  push_cast
  field_simp
  rw [Complex.I_sq]
  ring

/-- The relation of Weyl: `exp (i s p_i)` and `exp (i t q_j)` commute up to
`exp (i s t δ_ij / 2π)`. -/
theorem momentum_position (i j : I) (s t : ℝ) :
    momentumGroup i s * positionGroup j t =
      Complex.exp (((if j = i then s * t / (2 * Real.pi) else 0 : ℝ) : ℂ) * Complex.I) •
        (positionGroup j t * momentumGroup i s) := by
  ext f : 1
  simp only [mul_apply_eq_comp, smul_apply]
  refine Lp.ext ?_
  have hq := (measurePreserving_add_right (volume : Measure (I → ℝ))
    (Pi.single i (s / (2 * Real.pi)))).quasiMeasurePreserving
  filter_upwards [coeFn_momentumGroup i s (positionGroup j t f),
    hq.ae_eq_comp (coeFn_positionGroup j t f),
    Lp.coeFn_smul (Complex.exp (((if j = i then s * t / (2 * Real.pi) else 0 : ℝ) : ℂ) * Complex.I))
      (positionGroup j t (momentumGroup i s f)),
    coeFn_positionGroup j t (momentumGroup i s f), coeFn_momentumGroup i s f] with x h1 h2 h3 h4 h5
  simp only [Function.comp_apply] at h2
  rw [h1, h2, h3, Pi.smul_apply, smul_eq_mul, h4, h5, ← mul_assoc, ← Complex.exp_add]
  congr 2
  simp only [Pi.add_apply, Pi.single_apply]
  split_ifs <;> push_cast <;> ring

omit [DecidableEq I] in
/-- The positions commute: `[q_i, q_j] = 0`. -/
theorem position_position (i j : I) (s t : ℝ) :
    positionGroup i s * positionGroup j t = positionGroup j t * positionGroup i s := by
  ext f : 1
  simp only [mul_apply_eq_comp]
  refine Lp.ext ?_
  filter_upwards [coeFn_positionGroup i s (positionGroup j t f), coeFn_positionGroup j t f,
    coeFn_positionGroup j t (positionGroup i s f), coeFn_positionGroup i s f] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  ring

/-- A unit shift anticommutes with multiplication by `exp (i π x)`. -/
theorem momentum_position_pi :
    momentumGroup () (2 * Real.pi) * positionGroup () Real.pi =
      (-1 : ℂ) • (positionGroup () Real.pi * momentumGroup () (2 * Real.pi)) := by
  rw [momentum_position, if_pos rfl, mul_div_cancel_left₀ _ (by positivity), Complex.exp_pi_mul_I]

end Schrodinger.Sanity

end
