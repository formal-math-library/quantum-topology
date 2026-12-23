/-
The identification of the surfaces of a Heegaard diagram and of its image.
-/
import Canon.FloerAnalysis.Naturality.DiagramImage
import Canon.Lemmas.Manifold.ImmersionRetraction

/-!
# Images of embedded Heegaard diagrams

A diffeomorphism `d` of three-manifolds that carries a diagram to another identifies their
surfaces.  The identification is a diffeomorphism, and it is the only map of the surfaces that is
the restriction of `d`.

## Main results

* `Checks.ImageDiagrams.exists_diffeomorph`: the identification as a diffeomorphism.
-/

open scoped Manifold ContDiff
open FloerAnalysis

namespace Checks.ImageDiagrams

variable {X X' : BasedThreeManifold} {d : X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X'.carrier}
  {D : HeegaardFloer.AnalyticDiagram X.orientation}
  {D' : HeegaardFloer.AnalyticDiagram X'.orientation} {h : D.Surface ≃ₜ D'.Surface}

/-- The identification of the surface of a diagram with that of its image under `d` is a
diffeomorphism of real surfaces, and no other map of the surfaces is the restriction of `d`. -/
theorem exists_diffeomorph (hh : IsImageDiagram d D D' h) :
    (∃ e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface, ⇑e = h) ∧
      ∀ k : D.Surface → D'.Surface, D'.inclusion ∘ k = d ∘ D.inclusion → k = h := by
  have hD := D.isDiagram.complexStructure
  have hD' := D'.isDiagram.complexStructure
  have hc := hh.2.2.2.1
  have hinv : D.inclusion ∘ h.symm = d.symm ∘ D'.inclusion := by
    funext y
    have := congrFun hc (h.symm y)
    simp only [Function.comp_apply, h.apply_symm_apply] at this
    rw [Function.comp_apply, Function.comp_apply, this, d.symm_apply_apply]
  refine ⟨⟨⟨h.toEquiv, fun x => ?_, fun y => ?_⟩, rfl⟩, fun k hk => funext fun x => ?_⟩
  · refine Manifold.contMDiffAt_of_immersion_comp hD'.contMDiff hD'.isEmbedding.isInducing
      (hD'.injective_mfderiv _) ?_
    exact hc ▸ (d.contMDiff.comp hD.contMDiff) x
  · refine Manifold.contMDiffAt_of_immersion_comp hD.contMDiff hD.isEmbedding.isInducing
      (hD.injective_mfderiv _) ?_
    exact hinv ▸ (d.symm.contMDiff.comp hD'.contMDiff) y
  · exact hD'.isEmbedding.injective ((congrFun hk x).trans (congrFun hc x).symm)

end Checks.ImageDiagrams
