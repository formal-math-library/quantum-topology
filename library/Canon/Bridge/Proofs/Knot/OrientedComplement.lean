/-
The oriented complement theorem of knots in the topological category.
-/
import Canon.Bridge.Proofs.Knot.InscribedPaths
import Canon.Bridge.Proofs.Knot.SphereOrientation
import Canon.Bridge.Proofs.Knot.Tame
import Canon.Bridge.Proofs.Manifold.Isotopy
import Canon.Other.Proofs.Knot.GordonLuecke.Proofs

/-!
# Oriented complements determine piecewise linear knots up to topological isotopy

The theorem for tame knots, read for piecewise linear knots.

## Main results

* `Knot.ambientIsotopic_of_orientationPreserving_homeomorph_compl`
-/

open Set Metric

namespace Knot

/-- Piecewise linear knots with complements that are homeomorphic preserving orientation are
ambient isotopic in the topological category: they are tame, and for tame knots this is
`Canon.areAmbientIsotopic_of_orientationPreserving_homeomorph_compl_proved`. -/
theorem ambientIsotopic_of_orientationPreserving_homeomorph_compl
    {K₁ K₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (h₁ : IsPiecewiseLinearKnot K₁) (h₂ : IsPiecewiseLinearKnot K₂)
    {f : ↥K₁ᶜ ≃ₜ ↥K₂ᶜ} (hf : Sphere.IsOrientationPreserving f) : AmbientIsotopic K₁ K₂ := by
  have t₁ := isTame_iff_isTameKnot.1 h₁.isTame
  have t₂ := isTame_iff_isTameKnot.1 h₂.isTame
  refine Canon.areAmbientIsotopic_iff_of_compactSpace.1
    (Canon.areAmbientIsotopic_of_orientationPreserving_homeomorph_compl_proved t₁ t₂ f
      (Bridge.isOrientationPreservingComplementMap_of_sphere ?_ ?_ hf))
  · obtain ⟨τ, hτ, rfl⟩ := t₁
    exact (isCompact_range (hτ.isEmbedding.continuous.comp
      (continuous_id.prodMk continuous_const))).isClosed
  · obtain ⟨τ, hτ, rfl⟩ := t₂
    exact (isCompact_range (hτ.isEmbedding.continuous.comp
      (continuous_id.prodMk continuous_const))).isClosed

end Knot
