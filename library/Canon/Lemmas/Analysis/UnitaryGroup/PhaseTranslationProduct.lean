import Canon.Analysis.UnitaryGroup.Schrodinger
import Canon.Lemmas.Analysis.UnitaryGroup.Schrodinger
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Products of phases and translations

Products of phases and translations on `L²(ℝ^I)` are again such products, and such a product is
fixed by no scalar other than `1`.

## Main results

* `Schrodinger.phase_translation_mul_phase_translation`: the product of two of them.
* `Schrodinger.smul_phase_eq_phase_add_const`: a scalar of modulus one is absorbed by the phase.
* `Schrodinger.eq_one_of_smul_phase_translation`: only `1` fixes such a product.
-/

noncomputable section

open MeasureTheory

namespace Schrodinger

variable {I : Type*} [Fintype I]

/-- A product of a phase and a translation with another one. -/
theorem phase_translation_mul_phase_translation (g h : C(I → ℝ, ℝ)) (u w : I → ℝ) :
    phase g * translation u * (phase h * translation w) =
      phase (g + h.comp ⟨fun x => x + u, by fun_prop⟩) * translation (u + w) := by
  ext f : 1
  simp only [mul_apply_eq_comp]
  refine Lp.ext ?_
  have hq := (measurePreserving_add_right (volume : Measure (I → ℝ)) u).quasiMeasurePreserving
  filter_upwards [coeFn_phase g (translation u (phase h (translation w f))),
    coeFn_translation u (phase h (translation w f)),
    hq.ae_eq_comp (coeFn_phase h (translation w f)),
    hq.ae_eq_comp (coeFn_translation w f),
    coeFn_phase (g + h.comp ⟨fun x => x + u, by fun_prop⟩) (translation (u + w) f),
    coeFn_translation (u + w) f] with x h1 h2 h3 h4 h5 h6
  simp only [Function.comp_apply] at h3 h4
  rw [h1, h2, h3, h4, h5, h6, ← mul_assoc, ← Complex.exp_add, add_assoc x]
  congr 2
  simp only [ContinuousMap.add_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  push_cast
  ring

/-- A scalar of modulus one is absorbed by the phase. -/
theorem smul_phase_eq_phase_add_const (θ : ℝ) (g : C(I → ℝ, ℝ)) :
    Complex.exp ((θ : ℂ) * Complex.I) • phase g = phase (g + ContinuousMap.const _ θ) := by
  ext f : 1
  rw [smul_apply]
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_smul (Complex.exp ((θ : ℂ) * Complex.I)) (phase g f), coeFn_phase g f,
    coeFn_phase (g + ContinuousMap.const _ θ) f] with x h1 h2 h3
  rw [h1, h3, Pi.smul_apply, h2, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
  congr 2
  simp only [ContinuousMap.add_apply, ContinuousMap.const_apply]
  push_cast
  ring

/-- A position group is a phase with the trivial translation. -/
theorem phase_mul_translation_zero (g : C(I → ℝ, ℝ)) :
    phase g * translation (0 : I → ℝ) = phase g := by
  ext f : 1
  rw [mul_apply_eq_comp]
  refine Lp.ext ?_
  filter_upwards [coeFn_phase g (translation (0 : I → ℝ) f), coeFn_translation (0 : I → ℝ) f,
    coeFn_phase g f] with x h1 h2 h3
  rw [h1, h2, add_zero]
  exact h3.symm

/-- Only the scalar `1` fixes a product of a phase and a translation. -/
theorem eq_one_of_smul_phase_translation {c : ℂ} {g : C(I → ℝ, ℝ)} {u : I → ℝ}
    (h : c • (phase g * translation u) = phase g * translation u) : c = 1 := by
  set s : Set (I → ℝ) := Set.Icc (fun _ => 0) fun _ => 1
  have hs : volume s = 1 := by
    rw [Real.volume_Icc_pi]
    simp
  set f : L2 I := indicatorConstLp 2 measurableSet_Icc (hs ▸ ENNReal.one_ne_top) (1 : ℂ)
  have hf : ‖(phase g * translation u) f‖ = 1 := by
    rw [mul_apply_eq_comp, norm_phase_apply, norm_translation_apply,
      norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, Measure.real, hs]
    simp
  have e := congrArg (fun T : L2 I →L[ℂ] L2 I => T f) h
  have h0 : (c - 1) • (phase g * translation u) f = 0 := by
    rw [sub_smul, one_smul]
    exact sub_eq_zero.2 e
  rcases smul_eq_zero.1 h0 with h1 | h1
  · exact sub_eq_zero.1 h1
  · simp [h1] at hf

end Schrodinger
