/-
The tangent bundle of a bounding four-manifold descends when its framed boundary is collapsed.
-/
import Canon.Lemmas.ComparisonTheorems.FramingNumber.CollapsedBundleData
import Canon.FurtherNotions.FramingNumber.CollapsedBundle

/-!
# Existence of the collapsed tangent bundle

Let `W` be a compact oriented four-manifold with boundary `M`.  By every smooth positive framing of
`M` the tangent bundle of `W` descends to a vector bundle over `W/M`.
-/

open Set Manifold
open scoped Manifold ContDiff

namespace ComparisonTheorems.FramingNumber

/-- **The tangent bundle descends.**  When the boundary `M` of `W` is collapsed, the tangent bundle
of `W` descends by the outward normal and a smooth positive framing of `M` to an oriented vector
bundle of rank four. -/
theorem nonempty_collapsedTangentBundle {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} (W : BordismB.Bounding (𝓡 3) M o)
    {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} (hτ : IsFraming o τ)
    (hτ' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i q => τ q (EuclideanSpace.single i 1)) univ) :
    Nonempty (CollapsedTangentBundle W τ) := by
  obtain ⟨X, θ, φ, hφ, hframe, hθ⟩ := exists_collapsedBundle W hτ hτ'
  exact ⟨⟨X, θ, φ, hφ, hframe, hθ⟩⟩

end ComparisonTheorems.FramingNumber
