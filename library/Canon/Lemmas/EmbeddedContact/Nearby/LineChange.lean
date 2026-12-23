/-
Changes of charts on a line bundle.
-/
import Canon.FloerApplications.TaubesIsomorphism.NormalOperator
import Canon.Lemmas.EmbeddedContact.Ends.PulledStructure

/-!
# Changes of charts on a line bundle

The change of charts back and forth is the identity, so no change takes a vector to zero.
-/

universe u

open FarFloer.Taubes
open scoped ContDiff Manifold

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {x₁ x₂ x : M}

theorem lineChange_lineChange (h₁ : x ∈ (extChartAt (𝓡 3) x₁).source)
    (h₂ : x ∈ (extChartAt (𝓡 3) x₂).source) (w : ℝ × Space) :
    lineChange x₂ x₁ x (lineChange x₁ x₂ x w) = w :=
  DFunLike.congr_fun (lineChange_comp h₁ h₂) w

theorem lineChange_ne_zero (h₁ : x ∈ (extChartAt (𝓡 3) x₁).source)
    (h₂ : x ∈ (extChartAt (𝓡 3) x₂).source) {w : ℝ × Space} (hw : w ≠ 0) :
    lineChange x₁ x₂ x w ≠ 0 := fun h => hw (by
  rw [← lineChange_lineChange h₁ h₂ w, h, map_zero])

end EmbeddedContact
