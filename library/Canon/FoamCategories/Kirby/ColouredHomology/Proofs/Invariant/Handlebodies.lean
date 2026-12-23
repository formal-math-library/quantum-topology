/-
Handle maps of 2-handlebodies of framed links.
-/
import Canon.FoamCategories.Kirby.FramedTube
import Canon.Kirby.TwoHandlebody
import Canon.Lasagna.Cable
import Canon.Lemmas.Kirby.SurgeryFilling
import Canon.Lemmas.Kirby.Trace
import Canon.Lemmas.Kirby.TubeTrace

/-!
# 2-handlebodies and their handle maps

A 2-handlebody of a framed link is a Hausdorff space with handle maps for a tube that frames the
link.

## Main results

* `Kirby.IsTwoHandlebody.t2Space`: 2-handlebodies are Hausdorff.
* `Kirby.IsTwoHandlebody.exists_isHandleMaps`: the tube and the handle maps.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Kirby

variable {n : ℕ} {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) 1 W] {o : Manifold.Orientation (𝓡∂ 4) W}

/-- A 2-handlebody is a Hausdorff space. -/
theorem IsTwoHandlebody.t2Space (h : IsTwoHandlebody L W o) : T2Space W := by
  obtain ⟨-, T, -, φ, -⟩ := h
  have := Trace.t2Space (attachingMap T) (continuous_attachingMap T)
  exact φ.t2Space

/-- A 2-handlebody has handle maps for a tube that frames the link. -/
theorem IsTwoHandlebody.exists_isHandleMaps [IsManifold (𝓡∂ 4) ∞ W] [T2Space W]
    (h : IsTwoHandlebody L W o) :
    ∃ (T : Knot.Tube L.toLink) (g : EuclideanSpace ℝ (Fin 4) → W) (η : Fin n → ℂ × ℂ → W),
      L.IsFramedBy T ∧ Lasagna.IsHandleMaps o T g η := by
  obtain ⟨-, T, hT, φ, g, η, hd⟩ := h
  exact ⟨T, g, η, hT, φ, hd⟩

end Kirby

end
