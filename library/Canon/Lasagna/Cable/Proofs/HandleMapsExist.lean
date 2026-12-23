/-
Every tube of a link has a 2-handlebody with handle maps.
-/
import Canon.Lasagna.Cable
import Canon.Kirby.TwoHandlebody.Proofs.Existence

/-!
# Handle maps exist

For every tube of a link of the 3-sphere there is a smooth 4-manifold with maps of the 0-handle
and of the 2-handles that make it the 2-handlebody of the tube.

## Main results

* `Lasagna.exists_isHandleMaps`: the manifold and the maps.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Lasagna

/-- **Every tube has handle maps**: some smooth 4-manifold is its 2-handlebody. -/
theorem exists_isHandleMaps {m : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} (T : Knot.Tube L) :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : T2Space W)
      (_ : ChartedSpace (EuclideanHalfSpace 4) W) (_ : IsManifold (𝓡∂ 4) ∞ W)
      (o : Manifold.Orientation (𝓡∂ 4) W) (g : EuclideanSpace ℝ (Fin 4) → W)
      (η : Fin m → ℂ × ℂ → W), IsHandleMaps o T g η := by
  obtain ⟨W, _, _, _, _, _, o, g, η, φ, hφ⟩ := Kirby.exists_compact_twoHandlebodyData_of_tube T
  exact ⟨W, _, inferInstance, _, inferInstance, o, g, η, φ, hφ⟩

end Lasagna

end
