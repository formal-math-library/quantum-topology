/-
The scales of a flat gauge fixing do not change under translations.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.SpecialScale.Limit
import Canon.Lemmas.FieldTheory.BV.Quantum.Translation.Parametrix

/-!
# Translations of the scales of a flat gauge fixing

A flat gauge fixing does not change under translations, and neither do its scales.

## Main results

* `BVTheory.GaugeFixing.IsFlat.isTranslationInvariant`: the gauge fixing.
* `BVTheory.GaugeFixing.IsFlat.translate_scale`: the scales.
-/

open scoped Manifold ContDiff
open MeasureTheory FurtherTheory.BVExamples

noncomputable section

namespace BVTheory

variable {n : ℕ}

/-- **The form of an invariant map of fields is invariant.** -/
theorem IsTranslationInvariantOp.opForm_shiftKernel {E : FieldBundle n (Rn n)}
    {μ : Measure (Rn n)} [μ.IsAddRightInvariant] (hE : ∀ x y, E.proj x = E.proj y)
    {A : FieldOp E} (hA : IsTranslationInvariantOp A) (x : Rn n) {t : Kernel E 2}
    (ht : IsSmoothKernel t) : opForm μ A (shiftKernel x t) = opForm μ A t := by
  rw [opForm, hA.applyAt_shiftKernel 0 1 x ht, diagonalIntegral_shiftKernel hE]
  rfl

/-- Operators of first order with constant coefficients are invariant. -/
theorem isTranslationInvariantOp_of_firstOrder {E : FieldBundle n (Rn n)} {A : FieldOp E}
    {L : Fin n → (Fin E.size → ℝ) →L[ℝ] Fin E.size → ℝ}
    (h : ∀ u, ContDiff ℝ ∞ u → A u = firstOrder L (.id ℝ _) u) : IsTranslationInvariantOp A := by
  intro x u hu y
  rw [h u hu, h (fun y => u (y + x)) (hu.comp (contDiff_id.add contDiff_const))]
  exact Finset.sum_congr rfl fun i _ => congrArg (L i)
    (congrArg (fun D : Rn n →L[ℝ] Fin E.size → ℝ => D (EuclideanSpace.single i 1))
      (fderiv_comp_add_right (f := u) x))

namespace GaugeFixing.IsFlat

variable {T : ClassicalTheory n (Rn n)} {G : GaugeFixing T} (h : G.IsFlat) {r : ℝ} (hr : 0 < r)
include h

/-- **A flat gauge fixing does not change under translations.** -/
theorem isTranslationInvariant : G.IsTranslationInvariant where
  proj_eq x y := (h.proj_eq x).trans (h.proj_eq y).symm
  coevaluation_eq x y := (h.coevaluation_eq x).trans (h.coevaluation_eq y).symm
  isAddRightInvariant := by
    rw [h.density_eq]
    infer_instance
  differential := isTranslationInvariantOp_of_firstOrder h.exists_differential_eq.choose_spec
  op := isTranslationInvariantOp_of_firstOrder h.exists_op_eq.choose_spec

/-- **The scales do not change under translations.** -/
theorem translate_scale (x : Rn n) :
    h.isTranslationInvariant.translate x (h.scale hr) = h.scale hr := by
  refine h.isTranslationInvariant.translate_eq_self fun t ht => ?_
  have := h.isTranslationInvariant.isAddRightInvariant
  rw [h.scale_apply hr (ht.shiftKernel x), h.scale_apply hr ht]
  refine IsTranslationInvariantOp.opForm_shiftKernel h.isTranslationInvariant.proj_eq
    (fun x u hu y => ?_) x ht.1
  refine congrArg (fun v : Fin T.bundle.size → ℝ => r ^ 2 • v)
    (integral_congr_ae (.of_forall fun p => ?_))
  simp only [add_right_comm y x]
  refine congrArg (_ • ·) (funext fun a => Finset.sum_congr rfl fun b _ => ?_)
  rw [h.coevaluation_eq, h.coevaluation_eq (_ + x)]

end GaugeFixing.IsFlat

end BVTheory
