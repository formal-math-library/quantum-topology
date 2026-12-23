/-
Circles pulled back to a Riemann surface.
-/
import Canon.Geometry.Manifold.RiemannSurface
import Canon.HeegaardFloer.Holomorphic.HeegaardSurface
import Canon.Lemmas.HeegaardFloer.SmoothCircle
import Canon.Lemmas.Manifold3.DiagramTransport
import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Circles pulled back to a Riemann surface

A complex structure on a Heegaard surface presents it as the image of a Riemann surface.  Closed
curves of the Riemann surface over smoothly embedded circles of the Heegaard surface are smoothly
embedded, and their complement goes to the complement of the circles.
-/

open scoped Manifold ContDiff
open Set Topology

namespace FloerAnalysis.PointedDiagram

open HeegaardFloer

section Pullback

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  {o : Manifold.Orientation 𝓘(ℝ, E) M} {g k : ℕ} {H₁ H₂ : Set M}
  {α β : Fin (g + k - 1) → Circle → M} {w : Fin k → M}
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {ι : S → M}
  {a b : Fin (g + k - 1) → Circle → S} {w' : Fin k → S}

/-- A closed curve of the surface over a smoothly embedded circle of the manifold is smoothly
embedded. -/
theorem isSmoothEmbedding_lift (h : IsSurfaceComplexStructure o g H₁ H₂ ι) {c : Circle → S}
    {γ : Circle → M} (hc : ∀ u, ι (c u) = γ u)
    (hγ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E) ∞ γ) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c := by
  have := SmoothEmbedding.isManifold_real S
  obtain ⟨hs, hv⟩ := SmoothEmbedding.contMDiff_and_deriv_ne_zero_of_isSmoothEmbedding_comp
    h.isEmbedding h.contMDiff h.injective_mfderiv hc hγ
  refine SmoothEmbedding.isSmoothEmbedding_comp_circle (ι := id) contMDiff_id
    (fun x => by rw [mfderiv_id]; exact Function.injective_id) (fun _ => rfl)
    (fun s t hst => hγ.isEmbedding.injective ?_) hs hv
  rw [← hc s, ← hc t, hst]

omit [FiniteDimensional ℝ E] in
/-- The embedding of the surface carries the complement of lifted circles to the Heegaard
surface without the circles. -/
theorem image_compl_lifts (h : IsSurfaceComplexStructure o g H₁ H₂ ι) {n : ℕ}
    {γ : Fin n → Circle → M} {c : Fin n → Circle → S} (hc : ∀ i u, ι (c i u) = γ i u) :
    ι '' (⋃ i, range (c i))ᶜ = (H₁ ∩ H₂) \ Manifold3.circleSet γ := by
  rw [image_compl_eq_range_sdiff_image h.isEmbedding.injective, h.range_eq,
    ← show (fun i => ι ∘ c i) = γ from funext fun i => funext (hc i),
    Manifold3.circleSet_comp]
  rfl

end Pullback

end FloerAnalysis.PointedDiagram
