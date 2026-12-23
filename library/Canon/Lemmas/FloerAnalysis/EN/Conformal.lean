/-
The energy of a map of the disc read on the strip.
-/
import Canon.FloerAnalysis.Energy
import Canon.Lemmas.FloerAnalysis.REG.StripDisc
import Canon.Lemmas.FloerAnalysis.TRI.TriangleStrip
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.RingTheory.Complex

/-!
# Energy and conformal changes of the variable

The energy is unchanged by an injective holomorphic change of the variable, and `stripMap` is one
of the open strip onto the open disc.

## Main results

* `FloerAnalysis.EN.energy_comp_of_hasDerivAt`: the conformal invariance.
* `FloerAnalysis.EN.energy_ball_eq_strip`: the energy on the disc is that on the strip.
-/

open MeasureTheory Set Bundle Complex
open scoped Manifold ContDiff Topology ENNReal
open HeegaardFloer (stripMap stripInv)

noncomputable section

namespace FloerAnalysis

namespace EN

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I' : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I' ∞ M]
  {G : Bundle.ContMDiffRiemannianMetric I' ∞ E fun x : M => TangentSpace I' x}

/-- The energy is unchanged by an injective holomorphic change of the variable. -/
theorem energy_comp_of_hasDerivAt {Ω : Set ℂ} (hΩ : MeasurableSet Ω) {φ φ' : ℂ → ℂ}
    (hφ : ∀ z ∈ Ω, HasDerivAt φ (φ' z) z) (hinj : InjOn φ Ω) {u : ℂ → M}
    (hu : ∀ z ∈ Ω, MDifferentiableAt 𝓘(ℝ, ℂ) I' u (φ z)) :
    energy G Ω (u ∘ φ) = energy G (φ '' Ω) u := by
  rw [energy, energy, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hΩ
    (fun z hz => ((hφ z hz).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt) hinj]
  congr 1
  refine setLIntegral_congr_fun hΩ fun z hz => ?_
  set c := φ' z
  set D : ℂ →L[ℝ] E := mfderiv 𝓘(ℝ, ℂ) I' u (φ z)
  have hcomp : ∀ v : ℂ, mfderiv 𝓘(ℝ, ℂ) I' (u ∘ φ) z v = D (v * c) := fun v => by
    rw [((hu z hz).hasMFDerivAt.comp z
      ((hφ z hz).hasFDerivAt.restrictScalars ℝ).hasMFDerivAt).mfderiv]
    rfl
  have hdet : |((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ).det| =
      normSq c := by
    rw [ContinuousLinearMap.det, show
      (((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) =
        Algebra.lmul ℝ ℂ c from LinearMap.ext fun v => mul_comm v _,
      ← Algebra.norm_apply, Algebra.norm_complex_apply, abs_of_nonneg (normSq_nonneg _)]
  have key : ∀ B : E →L[ℝ] E →L[ℝ] ℝ, (∀ v w, B v w = B w v) →
      B (D (1 * c)) (D (1 * c)) + B (D (I * c)) (D (I * c)) =
        normSq c * (B (D 1) (D 1) + B (D I) (D I)) := fun B hB => by
    rw [show (1 : ℂ) * c = c.re • (1 : ℂ) + c.im • I by simp,
      show I * c = (-c.im) • (1 : ℂ) + c.re • I by simp [Complex.ext_iff]]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hB (D I) (D 1),
      normSq_apply]
    ring
  rw [hcomp, hcomp, hdet, ← ENNReal.ofReal_mul (normSq_nonneg _)]
  exact congrArg ENNReal.ofReal (key (G.inner (u (φ z))) (G.symm (u (φ z))))

/-- The open strip is sent onto the open disc. -/
theorem image_stripMap :
    stripMap '' (Complex.re ⁻¹' Ioo (0 : ℝ) 1) = Metric.ball (0 : ℂ) 1 := by
  refine Subset.antisymm (image_subset_iff.2 fun w hw => StripDisc.stripMap_mem_ball hw)
    fun z hz => ?_
  have hn : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  have h1 : z ≠ I := fun h => by simp [h] at hn
  have h2 : z ≠ -I := fun h => by simp [h] at hn
  have hmem := StripDisc.re_stripInv_mem (Metric.ball_subset_closedBall hz)
  refine ⟨stripInv z, ⟨lt_of_le_of_ne hmem.1 fun h => ?_, lt_of_le_of_ne hmem.2 fun h => ?_⟩,
    StripDisc.stripMap_stripInv h1 h2⟩
  · have h3 := HeegaardFloer.norm_stripMap_of_re_eq_zero h.symm
    rw [StripDisc.stripMap_stripInv h1 h2] at h3
    exact hn.ne h3
  · have h3 := HeegaardFloer.norm_stripMap_of_re_eq_one h
    rw [StripDisc.stripMap_stripInv h1 h2] at h3
    exact hn.ne h3

/-- The energy of a map on the open disc is that of the map read on the open strip. -/
theorem energy_ball_eq_strip {u : ℂ → M}
    (hu : MDifferentiableOn 𝓘(ℝ, ℂ) I' u (Metric.ball 0 1)) :
    energy G (Metric.ball 0 1) u = energy G (Complex.re ⁻¹' Ioo (0 : ℝ) 1) (u ∘ stripMap) := by
  have hS : MeasurableSet (Complex.re ⁻¹' Ioo (0 : ℝ) 1) :=
    (isOpen_Ioo.preimage continuous_re).measurableSet
  rw [energy_comp_of_hasDerivAt hS (φ' := deriv stripMap) (fun w hw =>
      (HeegaardFloer.hasDerivAt_stripMap (HeegaardFloer.exp_pi_I_mul_add_I_ne_zero
        (le_of_lt hw.1) (le_of_lt hw.2))).differentiableAt.hasDerivAt) (fun a ha b hb h => ?_)
    (fun w hw => (hu _ (StripDisc.stripMap_mem_ball hw)).mdifferentiableAt
      (Metric.isOpen_ball.mem_nhds (StripDisc.stripMap_mem_ball hw))), image_stripMap]
  rw [← stripInv_stripMap (Ioo_subset_Icc_self ha), ← stripInv_stripMap (Ioo_subset_Icc_self hb), h]

end EN

end FloerAnalysis
