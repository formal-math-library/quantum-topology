/-
First lemmas: glued band zeros.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FloerAnalysis.LP.StripComplete
import Canon.Lemmas.FloerAnalysis.TRI.HomotopyGlueColumn.Basic
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedStructures
import Canon.Lemmas.FloerAnalysis.TRI.RectangleVertexFrame.Basic
import Canon.Lemmas.FloerAnalysis.TRI.VertexGlued

/-!
# Glued band zeros: first lemmas
-/

open MeasureTheory Set Metric Filter HeegaardFloer
open scoped Manifold ContDiff Topology Real ENNReal

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  SeminormedAddCommGroup.toPseudoMetricSpace SeminormedAddCommGroup.toIsTopologicalAddGroup
  NormedSpace.toModule DivisionSemiring.toSemiring Field.toDivisionRing NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
attribute [local instance 5000] NormedShortcuts.prod
attribute [local instance 10000] FloerAnalysis.Punctured.sectionGroup
  FloerAnalysis.Punctured.sectionSpace FloerAnalysis.Punctured.sectionSeminorm
  FloerAnalysis.Punctured.sectionAddGroup FloerAnalysis.Punctured.sectionMonoid
  FloerAnalysis.Punctured.sectionTopology FloerAnalysis.Punctured.sectionModule
  FloerAnalysis.Punctured.valueGroup FloerAnalysis.Punctured.valueSpace
  FloerAnalysis.Punctured.valueModule FloerAnalysis.Punctured.valueAddGroup
  FloerAnalysis.Punctured.valueMonoid

noncomputable section

namespace FloerAnalysis

namespace Punctured

open GLUB (Coefficients Jets)

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {C C' : Finset ℝ} {hC : IsSpaced C}
  {hC' : IsSpaced C'} {τ : ℝ}

/-- A value that is translated to zero is zero. -/
theorem eq_zero_of_shiftValue_translate (h : C' = C.image (· + τ))
    {f : Lp (Fin d → ℂ) p (puncturedMeasure C)}
    (hf : shiftValue (isShiftCut_translate h) f = 0) : f = 0 := by
  refine Lp.ext ?_
  filter_upwards [ae_moveTime (coeFn_shiftValue_translate h f) C (-τ),
    ae_moveTime (Lp.coeFn_zero (Fin d → ℂ) p (puncturedMeasure C')) C (-τ),
    Lp.coeFn_zero (Fin d → ℂ) p (puncturedMeasure C)] with x h₁ h₂ h₃
  rw [hf, h₂, moveTime_moveTime_neg] at h₁
  rw [h₃, ← h₁]
  rfl

/-- The sup of the norms of the translated sections of values. -/
theorem norm_shiftValue_translate_le (hC : IsSpaced C) (hC' : IsSpaced C')
    (h : C' = C.image (· + τ)) :
    ‖(shiftValue (isShiftCut_translate h) : Lp (Fin d → ℂ) p (puncturedMeasure C) →L[ℝ]
      Lp (Fin d → ℂ) p (puncturedMeasure C'))‖ ≤
      (3 + 0 + 18 * (C.card : ℝ)) * (1 + 9 * C.card) :=
  (norm_shiftSections_le (p := p) (R := CR.realSubspace d) (hC := hC) (hC' := hC')
    (isShiftCut_translate h) le_rfl (h ▸ Finset.card_image_le)
    (fun t => by simp : ∀ t : ℝ, |deriv (fun _ : ℝ => (1 : ℝ)) t| ≤ 0)).2

/-- An injective image of a change, added to that of the start, vanishes with the end. -/
theorem eq_zero_iff_map_add_sub {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {S : F →L[ℝ] F'} {M : F →L[ℝ] F}
    (hS : ∀ f, S f = 0 → f = 0) (hM : ∀ f, M f = 0 → f = 0) (x y : F) :
    x = 0 ↔ S (M y) + S (M (x - y)) = 0 := by
  rw [← map_add, ← map_add, add_sub_cancel]
  exact ⟨fun h => by simp [h], fun h => hM _ (hS _ h)⟩

end Punctured

end FloerAnalysis
