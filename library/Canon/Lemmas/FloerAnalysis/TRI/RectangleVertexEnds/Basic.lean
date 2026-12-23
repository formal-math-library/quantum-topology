/-
First lemmas: the end at a rectangle with a disc at an infinite end.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedStructures
import Canon.Lemmas.FloerAnalysis.TRI.RectangleVertexFrame.Basic

/-!
# The end at a rectangle with a disc at an infinite end: first lemmas
-/

open scoped Manifold ContDiff Topology ENNReal Real
open Set Metric Filter
open HeegaardFloer (strip diskExtension IsWhitneyDisk)

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  SeminormedAddCommGroup.toPseudoMetricSpace SeminormedAddCommGroup.toIsTopologicalAddGroup
  NormedSpace.toModule DivisionSemiring.toSemiring Field.toDivisionRing NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
attribute [local instance 5000] NormedShortcuts.prod NormedShortcuts.pi
  NormedShortcuts.piLp
attribute [local instance 10000] FloerAnalysis.Punctured.sectionGroup
  FloerAnalysis.Punctured.sectionSpace FloerAnalysis.Punctured.sectionSeminorm
  FloerAnalysis.Punctured.sectionAddGroup FloerAnalysis.Punctured.sectionMonoid
  FloerAnalysis.Punctured.sectionTopology FloerAnalysis.Punctured.sectionModule
  FloerAnalysis.Punctured.valueGroup FloerAnalysis.Punctured.valueSpace
  FloerAnalysis.Punctured.valueModule FloerAnalysis.Punctured.valueAddGroup
  FloerAnalysis.Punctured.valueMonoid

noncomputable section

namespace FloerAnalysis

open Punctured
open GLUB (stripPointIn)

/-- The values of a glued section are bounded by its norm, uniformly in the neck. -/
theorem exists_norm_rep_le_frame {j : Bool} {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {C : Bool → Finset ℝ} {hC : ∀ k, IsSpaced (C k)} (hC₀ : C (!j) = ∅) (hp : 2 < p)
    (hp' : p ≠ ⊤) :
    ∃ K ≥ (0 : ℝ), ∀ (T : ℝ) (hN : IsLongNeck C T) (η : PuncturedSections d (hN.isSpaced hC) p)
      (q : ℝ × ℝ), ‖rep η q‖ ≤ K * ‖η‖ := by
  obtain ⟨K₁, hK₁, h₁⟩ := Punctured.exists_norm_rep_le (d := d) (hC := hC j) hp hp'
  obtain ⟨K₂, hK₂, h₂⟩ := exists_norm_frameSections_le (d := d) (p := p) (hC := hC) hC₀
  refine ⟨K₁ * K₂, mul_nonneg hK₁ hK₂, fun T hN η q => ?_⟩
  have h := h₁ (frameSections hC hC₀ hN η) (q - (0, glueShift T j))
  rw [rep_frameSections, sub_add_cancel] at h
  rw [mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left (h₂ T hN η).1 hK₁)

end FloerAnalysis
