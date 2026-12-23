/-
Bounded analytic functions and integrals of oscillating functions.
-/
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Bounded analytic functions

A sum of real-analytic functions with finitely many terms at each point is a finite sum, since the
zeros of the others are countable.  Integrals of products of `sin (s h)` and `cos (s h)` over a
compact space are bounded and analytic in `s`.

## Main definitions

* `FieldTheoryResults.BVBFV.boundedAnalytic`: the algebra of bounded analytic functions on the line.
* `FieldTheoryResults.BVBFV.wave`: the function `sin (s h) ^ a cos (s h) ^ b`.

## Main results

* `FieldTheoryResults.BVBFV.finsum_mem_boundedAnalytic`: sums with finitely many terms at each point.
* `FieldTheoryResults.BVBFV.integral_wave_mem_boundedAnalytic`: the integrals.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set

noncomputable section

namespace FieldTheoryResults.BVBFV

/-- The zeros of a real-analytic function that is not zero are countable. -/
theorem countable_zeros {g : ℝ → ℂ} (hg : AnalyticOnNhd ℝ g univ) (h0 : g ≠ 0) :
    {s | g s = 0}.Countable := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  have h := (mem_codiscrete'.1 (hg.preimage_zero_mem_codiscrete hx)).2
  rw [← preimage_compl, compl_compl] at h
  exact (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete h

/-- The bounded real-analytic functions on the line. -/
def boundedAnalytic : Subalgebra ℂ (ℝ → ℂ) where
  carrier := {g | AnalyticOnNhd ℝ g univ ∧ ∃ C, ∀ s, ‖g s‖ ≤ C}
  mul_mem' := by
    rintro f g ⟨hf, C, hC⟩ ⟨hg, D, hD⟩
    refine ⟨hf.mul hg, C * D, fun s => ?_⟩
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul (hC s) (hD s) (norm_nonneg _) ((norm_nonneg _).trans (hC s))
  add_mem' := by
    rintro f g ⟨hf, C, hC⟩ ⟨hg, D, hD⟩
    exact ⟨hf.add hg, C + D, fun s => (norm_add_le _ _).trans (add_le_add (hC s) (hD s))⟩
  algebraMap_mem' c := ⟨analyticOnNhd_const, ‖c‖, fun s => le_rfl⟩

/-- **A sum of bounded analytic functions** with finitely many terms at each point is bounded and
analytic: all but finitely many of the functions are zero. -/
theorem finsum_mem_boundedAnalytic {α : Type*} {g : α → ℝ → ℂ} (hg : ∀ a, g a ∈ boundedAnalytic)
    (hfin : ∀ s, {a | g a s ≠ 0}.Finite) : (fun s => ∑ᶠ a, g a s) ∈ boundedAnalytic := by
  have h : {a | g a ≠ 0}.Finite := by
    by_contra hinf
    let f := Set.Infinite.natEmbedding _ hinf
    have hc : (⋃ n, {s | g (f n) s = 0}).Countable :=
      countable_iUnion fun n => countable_zeros (hg _).1 (f n).2
    obtain ⟨s, hs⟩ := (ne_univ_iff_exists_notMem _).1 fun h => Cardinal.not_countable_real (h ▸ hc)
    refine infinite_range_of_injective (Subtype.val_injective.comp f.injective)
      ((hfin s).subset ?_)
    rintro _ ⟨n, rfl⟩ h
    exact hs (mem_iUnion.2 ⟨n, h⟩)
  have h' : (fun s => ∑ᶠ a, g a s) = ∑ a ∈ h.toFinset, g a := by
    funext s
    rw [Finset.sum_apply]
    refine finsum_eq_sum_of_support_subset _ fun a ha => ?_
    simp only [Finite.coe_toFinset, mem_ofPred_eq]
    exact fun h0 => ha (congrFun h0 s)
  rw [h']
  exact Subalgebra.sum_mem _ fun a _ => hg a

section Waves

variable {X : Type*} [TopologicalSpace X] (h : C(X, ℝ))

/-- The function `exp (i s h)`. -/
def phase (s : ℝ) : C(X, ℂ) :=
  ⟨fun x => Complex.exp ((s * h x : ℝ) * Complex.I), by fun_prop⟩

/-- The function `sin (s h) ^ a cos (s h) ^ b`. -/
def wave (a b : ℕ) (s : ℝ) : C(X, ℝ) :=
  ⟨fun x => Real.sin (s * h x) ^ a * Real.cos (s * h x) ^ b, by fun_prop⟩

variable [CompactSpace X]

theorem analyticOnNhd_phase : AnalyticOnNhd ℝ (phase h) univ := by
  let y : C(X, ℂ) := ⟨fun x => h x * Complex.I, by fun_prop⟩
  have he : phase h = fun s : ℝ => NormedSpace.exp (s • y) := by
    funext s
    ext x
    refine Eq.trans ?_ (NormedSpace.map_exp (ContinuousMap.evalAlgHom ℂ ℂ x)
      (continuous_eval_const x) (s • y)).symm
    rw [← Complex.exp_eq_exp_ℂ]
    simp [phase, y, mul_assoc]
  rw [he]
  intro s _
  exact (NormedSpace.exp_analytic (𝕂 := ℝ) (s • y)).comp (g := NormedSpace.exp)
    (f := fun s : ℝ => s • y) (((ContinuousLinearMap.id ℝ ℝ).smulRight y).analyticAt s)

theorem analyticOnNhd_wave (a b : ℕ) : AnalyticOnNhd ℝ (wave h a b) univ := by
  have he : wave h a b = fun s =>
      (Complex.imCLM.compLeftContinuous ℝ X (phase h s)) ^ a *
      (Complex.reCLM.compLeftContinuous ℝ X (phase h s)) ^ b := by
    funext s
    ext x
    show _ = (Complex.exp _).im ^ a * (Complex.exp _).re ^ b
    rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    rfl
  rw [he]
  exact fun s hs => (((Complex.imCLM.compLeftContinuous ℝ X).analyticAt _).comp
    (analyticOnNhd_phase h s hs)).pow a |>.mul
    ((((Complex.reCLM.compLeftContinuous ℝ X).analyticAt _).comp
      (analyticOnNhd_phase h s hs)).pow b)

theorem norm_wave_le (a b : ℕ) (s : ℝ) : ‖wave h a b s‖ ≤ 1 := by
  refine (ContinuousMap.norm_le _ zero_le_one).2 fun x => ?_
  show ‖Real.sin (s * h x) ^ a * Real.cos (s * h x) ^ b‖ ≤ 1
  rw [norm_mul, norm_pow, norm_pow]
  exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) (Real.abs_sin_le_one _))
    (pow_nonneg (norm_nonneg _) _) (pow_le_one₀ (norm_nonneg _) (Real.abs_cos_le_one _))

variable [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] (ρ : C(X, ℝ))

/-- Integration against a density. -/
def integrateDensity : C(X, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ x, f x * ρ x ∂μ
      map_add' := fun f g => by
        simp only [ContinuousMap.add_apply, add_mul]
        exact integral_add ((f * ρ).continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)) ((g * ρ).continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
      map_smul' := fun c f => by
        simp only [ContinuousMap.smul_apply, smul_eq_mul, mul_assoc, RingHom.id_apply]
        exact integral_const_mul c _ } (∫ x, ‖ρ x‖ ∂μ) fun f => by
    refine (norm_integral_le_of_norm_le (g := fun x => ‖ρ x‖ * ‖f‖)
      ((ρ.continuous.norm.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).mul_const _)
        (Filter.Eventually.of_forall fun x => ?_)).trans_eq (integral_mul_const _ _)
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm x) (norm_nonneg _)

/-- **The integrals of oscillating functions** are bounded and analytic. -/
theorem integral_wave_mem_boundedAnalytic (a b : ℕ) :
    (fun s => ((∫ x, wave h a b s x * ρ x ∂μ : ℝ) : ℂ)) ∈ boundedAnalytic := by
  refine ⟨fun s hs => ((Complex.ofRealCLM.comp (integrateDensity μ ρ)).analyticAt _).comp
    (analyticOnNhd_wave h a b s hs), ‖integrateDensity μ ρ‖, fun s => ?_⟩
  rw [Complex.norm_real]
  exact ((integrateDensity μ ρ).le_opNorm _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (norm_wave_le h a b s))

end Waves

end FieldTheoryResults.BVBFV

end
