/-
Vector fields joined by a segment without zeros are homologous.
-/
import Canon.Lemmas.EulerStructure.PunctureMove

/-!
# Vector fields joined by a segment without zeros are homologous
-/

open scoped Manifold ContDiff Topology
open Set Metric SmoothEulerStructure

noncomputable section

namespace FurtherTheory.ChargeChern

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- Fields whose segments miss zero are homologous. -/
theorem homologous_of_segment_ne_zero [T2Space M] {u v : ∀ x : M, TangentSpace (𝓡 3) x}
    (hu : IsRelativeVectorField (𝓡 3) u) (hv : IsRelativeVectorField (𝓡 3) v)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (1 - t) • u x + t • v x ≠ 0) : Homologous (𝓡 3) u v := fun x₀ =>
  homologous_of_homotopy_off_point hu hv x₀ (F := fun t x => (1 - t) • u x + t • v x)
    (Manifold.continuousOn_tangent_smul_add_smul (hu.1.comp continuous_snd).continuousOn
      (hv.1.comp continuous_snd).continuousOn (by fun_prop) (by fun_prop))
    (fun t ht x _ => h t ht x) (fun x _ => ⟨by simp, by simp⟩) x₀

end FurtherTheory.ChargeChern
