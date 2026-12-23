/-
First lemmas: gluing with a column.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FloerAnalysis.TRI.GlueInverse
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedStructures

/-!
# Gluing with a column: first lemmas
-/

open MeasureTheory Set Filter Topology Metric HeegaardFloer
open scoped Real ENNReal NNReal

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

namespace FloerAnalysis.Punctured

open GLUB (Jets Coefficients)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {C : Bool → Finset ℝ} {T : ℝ}

variable [CompleteSpace V] {R : Submodule ℝ V} {hC : ∀ k, IsSpaced (C k)} {G : Bool → Type*}
  [∀ k, NormedAddCommGroup (G k)] [∀ k, NormedSpace ℝ (G k)]
  (P : ∀ k, PuncturedPiece R (hC k) p (G k)) {j : Bool} (col : Lp V p (puncturedMeasure (C j)))

/-- A map near a bijective one is bijective, with at most twice the bound of the inverse. -/
theorem exists_equiv_of_norm_mul_le {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace X] [CompleteSpace Y] (e : X ≃L[ℝ] Y)
    (D : X →L[ℝ] Y) (hD : ‖D‖ * ‖(e.symm : Y →L[ℝ] X)‖ ≤ 1 / 2) :
    ∃ e' : X ≃L[ℝ] Y, (∀ x, e' x = e x + D x) ∧
      ‖(e'.symm : Y →L[ℝ] X)‖ ≤ 2 * ‖(e.symm : Y →L[ℝ] X)‖ := by
  have hl : (e.symm : Y →L[ℝ] X).comp ((e : X →L[ℝ] Y) + D) - ContinuousLinearMap.id ℝ X =
      (e.symm : Y →L[ℝ] X).comp D := by ext x; simp
  have hr : ((e : X →L[ℝ] Y) + D).comp (e.symm : Y →L[ℝ] X) - ContinuousLinearMap.id ℝ Y =
      D.comp (e.symm : Y →L[ℝ] X) := by ext y; simp
  obtain ⟨e', he', hn⟩ := GLUB.exists_inverse_of_norm_comp_sub_id ((e : X →L[ℝ] Y) + D)
    (e.symm : Y →L[ℝ] X)
    (hl ▸ ((ContinuousLinearMap.opNorm_comp_le _ _).trans_eq (mul_comm _ _)).trans hD)
    (hr ▸ (ContinuousLinearMap.opNorm_comp_le _ _).trans hD)
  exact ⟨e', fun x => congrArg (fun f : X →L[ℝ] Y => f x) he', hn⟩

end FloerAnalysis.Punctured
