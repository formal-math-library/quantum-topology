/-
The boundary of a curve on a thickened surface, as closed curves in three-space.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.BorderedOrientation
import Canon.Lemmas.FurtherProofs.SkeinCount.BoundaryLoop
import Canon.Lemmas.SkeinCount.Bands.Loops

/-!
# The boundary curves

A smooth map of a compact surface sends the boundary to a threefold `F × ℝ`.  The boundary consists
of closed curves, and their images are smooth closed curves in three-space.

## Main results

* `BareCurves.exists_boundaryCurves`: the curves, and their velocity.
-/

open Manifold Set SkeinCount
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- The boundary of a compact surface as closed curves `γ j`, and the curves `c j` in three-space
that are their images. -/
theorem exists_boundaryCurves {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type}
    [TopologicalSpace X] [ChartedSpace E X] {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] [CompactSpace S]
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))} {i : U → X} {u : S → X}
    (hi : Manifold.IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i) (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u)
    (hb : MapsTo u ((𝓡∂ 2).boundary S) (range i)) :
    ∃ (n : ℕ) (γ : Fin n → ℝ → S) (c : Fin n → ℝ → U), SkeinsOnBranes.IsBoundaryLoops γ ∧
      (∀ j t, i (c j t) = u (γ j t)) ∧ (∀ j, Function.Periodic (c j) 1) ∧
      (∀ j, ContDiff ℝ ∞ fun t => (c j t : EuclideanSpace ℝ (Fin 3))) ∧ ∀ j t,
        (show E from mfderiv (𝓡 3) 𝓘(ℝ, E) i (c j t)
          (deriv (fun t => (c j t : EuclideanSpace ℝ (Fin 3))) t)) =
        BorderedRiemannSurface.boundarySpeed (γ j) univ t •
          (show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u (γ j t) (EuclideanSpace.single 1 (1 : ℝ))) := by
  obtain ⟨n, γ, hγ⟩ := SkeinsOnBranes.exists_isBoundaryLoops
    (BorderedRiemannSurface.orientation S) fun _ => rfl
  choose c hc using fun (j : Fin n) (t : ℝ) => hb ((hγ.1 j).2 t).2.1
  have hcs : ∀ j, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (c j) := fun j => by
    have h : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (i ∘ c j) := by
      rw [show i ∘ c j = u ∘ γ j from funext (hc j)]
      exact hu.comp (hγ.1 j).1
    exact (ContMDiff.iff_comp_isImmersion hi.isImmersion).2
      ⟨hi.isEmbedding.continuous_iff.2 h.continuous, h⟩
  have hcd : ∀ j, ContDiff ℝ ∞ fun t => (c j t : EuclideanSpace ℝ (Fin 3)) := fun j =>
    contMDiff_iff_contDiff.1 (contMDiff_subtype_val.comp (hcs j))
  exact ⟨n, γ, c, hγ, hc, fun j t => hi.isEmbedding.injective
    ((hc j _).trans ((congrArg u ((hγ.1 j).2 t).1).trans (hc j t).symm)), hcd,
    fun j t => mfderiv_of_boundaryLoop (hi.contMDiff.mdifferentiable (by norm_num))
      (hu.mdifferentiable (by norm_num)) ((hγ.1 j).1.mdifferentiable (by norm_num))
      (fun t => ((hγ.1 j).2 t).2.1) ((hcd j).differentiable (by norm_num)) (hc j) t⟩

end BareCurves
