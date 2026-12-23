/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Agreement.Mostow.DilatationDerivative
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Semicontinuity.Basic

/-!
# When a bound almost everywhere is a bound at every point

`RefAgreement.Mostow.IsKQuasiConformal μ K f` asks the bound `K` on the linear dilatation at
almost every point. If the dilatation is continuous, or only lower semicontinuous, and `μ` is
positive on open sets, the bound then holds at every point. So it does for a homeomorphism of a
normed space with invertible and continuous derivative.

## Main results

* `RefAgreement.Mostow.isKQuasiConformal_iff_forall_of_lowerSemicontinuous`
* `RefAgreement.Mostow.isKQuasiConformal_iff_forall_of_continuous`
* `RefAgreement.Mostow.isKQuasiConformal_iff_of_hasFDerivAt`
-/

open scoped ENNReal Topology
open Filter MeasureTheory

namespace RefAgreement.Mostow

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- A bound on the linear dilatation at every point makes a homeomorphism quasi-conformal. -/
theorem isQuasiConformal_of_forall_le {f : X ≃ₜ Y} {K : ℝ}
    (h : ∀ p, (linearDilatation f p : EReal) ≤ (K : EReal)) : IsQuasiConformal f :=
  ⟨K, fun p => by
    rw [← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_ennreal_ofReal]
    exact (h p).trans (EReal.coe_le_coe_iff.2 (le_max_left _ _))⟩

/-- For a measure positive on open sets and a lower semicontinuous dilatation, being
`K`-quasi-conformal means dilatation at most `K` at every point. -/
theorem isKQuasiConformal_iff_forall_of_lowerSemicontinuous [MeasurableSpace X] (μ : Measure X)
    [μ.IsOpenPosMeasure] {f : X ≃ₜ Y} (hf : LowerSemicontinuous (linearDilatation f)) (K : ℝ) :
    IsKQuasiConformal μ K f ↔ ∀ p, (linearDilatation f p : EReal) ≤ (K : EReal) := by
  refine ⟨fun h p => ?_, fun h => ⟨isQuasiConformal_of_forall_le h, Eventually.of_forall h⟩⟩
  by_contra hp
  have hopen : IsOpen {q | ¬(linearDilatation f q : EReal) ≤ (K : EReal)} := by
    simpa only [not_le, Set.preimage, Set.mem_Ioi, Function.comp_apply] using
      (lowerSemicontinuous_iff_isOpen_preimage.1
        (continuous_coe_ennreal_ereal.comp_lowerSemicontinuous hf
          EReal.coe_ennreal_strictMono.monotone) (K : EReal))
  exact Set.eq_empty_iff_forall_notMem.1 (hopen.eq_empty_of_measure_zero (ae_iff.1 h.2)) p hp

/-- The same for a continuous dilatation. -/
theorem isKQuasiConformal_iff_forall_of_continuous [MeasurableSpace X] (μ : Measure X)
    [μ.IsOpenPosMeasure] {f : X ≃ₜ Y} (hf : Continuous (linearDilatation f)) (K : ℝ) :
    IsKQuasiConformal μ K f ↔ ∀ p, (linearDilatation f p : EReal) ≤ (K : EReal) :=
  isKQuasiConformal_iff_forall_of_lowerSemicontinuous μ hf.lowerSemicontinuous K

/-- The ratio of greatest and least stretch depends continuously on an invertible linear map. -/
theorem continuous_enorm_mul_enorm_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T : Type*} [TopologicalSpace T] (f' : T → E ≃L[ℝ] E)
    (hc : Continuous fun p => (f' p : E →L[ℝ] E)) :
    Continuous fun p => ‖(f' p : E →L[ℝ] E)‖ₑ * ‖((f' p).symm : E →L[ℝ] E)‖ₑ := by
  have hinv : Continuous fun p => ((f' p).symm : E →L[ℝ] E) := by
    refine continuous_iff_continuousAt.2 fun p => ?_
    have h := ((contDiffAt_map_inverse (n := 0) (f' p)).continuousAt).comp_of_eq
      hc.continuousAt (y := (f' p : E →L[ℝ] E)) rfl
    simpa [Function.comp_def] using h
  simp only [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
  exact ENNReal.continuous_ofReal.comp (hc.norm.mul hinv.norm)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For a continuously differentiable homeomorphism with invertible derivatives and a measure
positive on open sets, `K`-quasi-conformal means that the ratio of greatest and least stretch of
the derivative is at most `K` at every point. -/
theorem isKQuasiConformal_iff_of_hasFDerivAt [CompleteSpace E] [MeasurableSpace E] (μ : Measure E)
    [μ.IsOpenPosMeasure] {f : E ≃ₜ E} (f' : E → E ≃L[ℝ] E)
    (hf : ∀ p, HasFDerivAt f (f' p : E →L[ℝ] E) p)
    (hc : Continuous fun p => (f' p : E →L[ℝ] E)) (K : ℝ) :
    IsKQuasiConformal μ K f ↔ ∀ p, ((‖(f' p : E →L[ℝ] E)‖ₑ * ‖((f' p).symm : E →L[ℝ] E)‖ₑ :
      ℝ≥0∞) : EReal) ≤ (K : EReal) := by
  have h : linearDilatation f =
      fun p => ‖(f' p : E →L[ℝ] E)‖ₑ * ‖((f' p).symm : E →L[ℝ] E)‖ₑ :=
    funext fun p => linearDilatation_of_hasFDerivAt (hf p)
  rw [isKQuasiConformal_iff_forall_of_continuous μ (h ▸ continuous_enorm_mul_enorm_symm f' hc), h]

end RefAgreement.Mostow
