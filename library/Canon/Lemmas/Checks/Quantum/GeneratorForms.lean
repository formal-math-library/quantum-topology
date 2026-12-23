/-
The two integral forms of the generator of the spectral flow.
-/
import Canon.Quantum.Lattice.SpectralFlow
import Mathlib.Analysis.CStarAlgebra.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The two forms of the generator of the spectral flow

For a weight `w` with a first absolute moment and a bounded continuous path `a` the integral of
`a` against the function of tail integrals of `w` is the integral of the primitive of `a` against
`w`.  So the generator of the spectral flow has the two forms of the source.

* `Checks.Quantum.integral_filter_smul`: integration by parts.
* `Checks.Quantum.generator_filter`: the generator as a double integral.
-/

open MeasureTheory Set Complex Quantum.SpectralFlow

namespace Checks.Quantum

variable {w : ℝ → ℝ}

/-- **Integration by parts.**  Against a bounded continuous path the tail integrals of `w` have the
same integral as `w` has against the primitive of the path. -/
theorem integral_filter_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (hw : Integrable w) (hm : Integrable fun t => |t| * |w t|) {a : ℝ → E} (ha : Continuous a)
    {C : ℝ} (hC : ∀ t, ‖a t‖ ≤ C) :
    ∫ u, (filter w u : ℂ) • a u = ∫ t, (w t : ℂ) • ∫ u in (0 : ℝ)..t, a u := by
  let σ : ℝ → ℝ := fun t => if 0 ≤ t then 1 else -1
  have hσm : Measurable σ := Measurable.ite measurableSet_Ici measurable_const measurable_const
  have hσ1 : ∀ t, |σ t| = 1 := fun t => by
    simp only [σ]
    split_ifs <;> simp
  let S : Set (ℝ × ℝ) := {p | p.2 ∈ uIoc 0 p.1}
  have hS : MeasurableSet S :=
    (measurableSet_lt (measurable_const.min measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_const.max measurable_fst))
  let F : ℝ → ℝ → E := fun t u => S.indicator (fun p => ((w p.1 * σ p.1 : ℝ) : ℂ) • a p.2) (t, u)
  have hFm : AEStronglyMeasurable (Function.uncurry F) (volume.prod volume) := by
    refine AEStronglyMeasurable.indicator ?_ hS
    exact (Complex.continuous_ofReal.comp_aestronglyMeasurable
      ((hw.aestronglyMeasurable.mul hσm.aestronglyMeasurable).comp_fst)).smul
        (ha.comp continuous_snd).aestronglyMeasurable
  have hFt : ∀ t, F t = (uIoc 0 t).indicator fun u => ((w t * σ t : ℝ) : ℂ) • a u := fun t => by
    funext u
    by_cases h : u ∈ uIoc 0 t
    · rw [indicator_of_mem h]
      exact indicator_of_mem (s := S) (a := (t, u)) h _
    · rw [indicator_of_notMem h]
      exact indicator_of_notMem (s := S) (a := (t, u)) h _
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hFi : Integrable (Function.uncurry F) (volume.prod volume) := by
    refine (integrable_prod_iff hFm).2 ⟨.of_forall fun t => ?_, ?_⟩
    · show Integrable (F t)
      rw [hFt, integrable_indicator_iff measurableSet_uIoc]
      exact (continuous_const.smul ha).integrableOn_uIoc
    · refine (hm.mul_const C).mono' hFm.norm.integral_prod_right' (.of_forall fun t => ?_)
      show ‖∫ u, ‖F t u‖‖ ≤ _
      have h : (fun u => ‖F t u‖) = (uIoc 0 t).indicator fun u => |w t| * ‖a u‖ := by
        rw [hFt]
        funext u
        rw [norm_indicator_eq_indicator_norm]
        refine congrArg (fun f => (uIoc 0 t).indicator f u) (funext fun u => ?_)
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul, hσ1, mul_one]
      rw [h, integral_indicator measurableSet_uIoc]
      refine (norm_setIntegral_le_of_norm_le_const (C := |w t| * C) ?_ fun u _ => ?_).trans_eq ?_
      · exact measure_Ioc_lt_top
      · rw [norm_mul, norm_norm, Real.norm_eq_abs, abs_abs]
        exact mul_le_mul_of_nonneg_left (hC u) (abs_nonneg _)
      · rw [uIoc, Real.volume_real_Ioc, max_sub_min_eq_abs, sub_zero, max_eq_left (abs_nonneg t)]
        ring
  have hleft : ∀ᵐ u : ℝ, (filter w u : ℂ) • a u = ∫ t, F t u := by
    refine (Measure.ae_ne volume 0).mono fun u hu => ?_
    rcases hu.lt_or_gt with hu | hu
    · have h : (fun t => F t u) = (Iio u).indicator fun t => ((-w t : ℝ) : ℂ) • a u := by
        funext t
        rw [hFt]
        by_cases ht : t < u
        · rw [indicator_of_mem (by rw [uIoc_of_ge (ht.trans hu).le]; exact ⟨ht, hu.le⟩),
            indicator_of_mem (mem_Iio.2 ht)]
          simp only [σ, if_neg (ht.trans hu).not_ge, mul_neg, mul_one]
        · rw [indicator_of_notMem (fun h' => ?_), indicator_of_notMem (by simpa using ht)]
          rcases mem_uIoc.1 h' with h' | h'
          · exact h'.1.not_gt hu
          · exact ht h'.1
      rw [h, integral_indicator measurableSet_Iio, integral_smul_const, integral_complex_ofReal,
        ← integral_Iic_eq_integral_Iio, integral_neg, filter, if_neg hu.not_ge]
    · have h : (fun t => F t u) = (Ici u).indicator fun t => (w t : ℂ) • a u := by
        funext t
        rw [hFt]
        by_cases ht : u ≤ t
        · rw [indicator_of_mem (by rw [uIoc_of_le (hu.le.trans ht)]; exact ⟨hu, ht⟩),
            indicator_of_mem (mem_Ici.2 ht)]
          simp only [σ, if_pos (hu.le.trans ht), mul_one]
        · rw [indicator_of_notMem (fun h' => ?_), indicator_of_notMem (by simpa using ht)]
          rcases mem_uIoc.1 h' with h' | h'
          · exact ht h'.2
          · exact h'.2.not_gt hu
      rw [h, integral_indicator measurableSet_Ici, integral_smul_const, integral_complex_ofReal,
        integral_Ici_eq_integral_Ioi, filter, if_pos hu.le]
  rw [integral_congr_ae hleft, ← integral_integral_swap hFi]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only
  rw [hFt, integral_indicator measurableSet_uIoc, integral_smul,
    intervalIntegral.intervalIntegral_eq_integral_uIoc]
  simp only [σ]
  split_ifs <;> simp

/-- **The generator of the spectral flow as a double integral.**  For a self-adjoint Hamiltonian and
an integrable weight with a first absolute moment the generator for the tail integrals of the weight
is the integral, against the weight, of the primitive of the time evolution of `H'`. -/
theorem generator_filter {A : Type*} [CStarAlgebra A] (hw : Integrable w)
    (hm : Integrable fun t => |t| * |w t|) {H : A} (hH : IsSelfAdjoint H) (H' : A) :
    generator (filter w) H H' = ∫ t, (w t : ℂ) • ∫ u in (0 : ℝ)..t,
      NormedSpace.exp ((I * u) • H) * H' * NormedSpace.exp (-((I * u) • H)) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  have hu : ∀ t : ℝ, NormedSpace.exp ((I * t) • H) ∈ unitary A := fun t => by
    rw [mul_smul]
    exact (selfAdjoint.expUnitary ⟨_, IsSelfAdjoint.smul (Complex.conj_ofReal t) hH⟩).2
  refine integral_filter_smul hw hm (C := ‖H'‖) ?_ fun t => ?_
  · have h1 : Continuous fun t : ℝ => (I * t) • H := by fun_prop
    exact ((NormedSpace.exp_continuous.comp h1).mul continuous_const).mul
      (NormedSpace.exp_continuous.comp h1.neg)
  · have h2 := hu (-t)
    rw [Complex.ofReal_neg, mul_neg, neg_smul] at h2
    rw [CStarRing.norm_mul_mem_unitary _ h2, CStarRing.norm_mem_unitary_mul _ (hu t)]

end Checks.Quantum
