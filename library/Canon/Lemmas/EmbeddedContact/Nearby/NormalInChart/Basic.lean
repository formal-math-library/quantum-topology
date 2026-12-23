/-
First lemmas: normal planes in charts.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FloerApplications.Taubes.Frames.TangentFields
import Canon.FloerApplications.TaubesIsomorphism.NormalOperator
import Canon.Lemmas.EmbeddedContact.Ends.PulledStructure

/-!
# Normal planes in charts: first lemmas
-/

open Complex FarFloer.Taubes Filter Manifold Manifold3 Set
open scoped ComplexConjugate ContDiff Manifold Topology

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  SeminormedAddCommGroup.toPseudoMetricSpace SeminormedAddCommGroup.toIsTopologicalAddGroup
  NormedSpace.toModule DivisionSemiring.toSemiring Field.toDivisionRing NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
attribute [local instance 5000] NormedShortcuts.prod

noncomputable section

namespace EmbeddedContact

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {x₀ : M}

section

variable {x : M} (hx : x ∈ (extChartAt (𝓡 3) x₀).source)
include hx

omit hx in
theorem lineChange_lineChange {x₁ x₂ x : M} (h₁ : x ∈ (extChartAt (𝓡 3) x₁).source)
    (h₂ : x ∈ (extChartAt (𝓡 3) x₂).source) (w : ℝ × Space) :
    lineChange x₂ x₁ x (lineChange x₁ x₂ x w) = w :=
  DFunLike.congr_fun (lineChange_comp h₁ h₂) w

end

theorem lineChange_ne_zero {x₁ x₂ x : M} (h₁ : x ∈ (extChartAt (𝓡 3) x₁).source)
    (h₂ : x ∈ (extChartAt (𝓡 3) x₂).source) {w : ℝ × Space} (hw : w ≠ 0) :
    lineChange x₁ x₂ x w ≠ 0 := fun h => hw (by
  rw [← lineChange_lineChange h₁ h₂ w, h, map_zero])

end EmbeddedContact
