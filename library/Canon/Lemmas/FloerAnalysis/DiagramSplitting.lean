/-
Diagrams with one embedded Riemann surface have the same handlebodies.
-/
import Canon.HeegaardFloer.Holomorphic.AnalyticDiagram
import Canon.Lemmas.FloerAnalysis.CONT.Transport.SymmetricMap
import Canon.Lemmas.FloerAnalysis.INV.SurfaceCopy
import Canon.Lemmas.FloerAnalysis.SplittingUnique

/-!
# Diagrams with one embedded Riemann surface have the same handlebodies

Two analytic diagrams in an oriented three-manifold whose surfaces are identified by a
biholomorphism that commutes with the inclusions have the same two handlebodies, since the complex
structure orients the surface and the oriented surface determines the splitting.

## Main results

* `FloerAnalysis.bodies_eq_of_inclusion_eq`.
-/

open scoped Manifold ContDiff
open HeegaardFloer

namespace FloerAnalysis

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- Diagrams with one embedded Riemann surface have the same handlebodies. -/
theorem bodies_eq_of_inclusion_eq {D D' : AnalyticDiagram o} (e : D.Surface ≃ₜ D'.Surface)
    (he : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e.symm)
    (h : D'.inclusion ∘ e = D.inclusion) :
    D'.lowerBody = D.lowerBody ∧ D'.upperBody = D.upperBody := by
  let σ : D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ D'.Surface :=
    { toEquiv := e.toEquiv
      contMDiff_toFun := (Transport.contMDiff_omega he.1).of_le le_top
      contMDiff_invFun := (Transport.contMDiff_omega he.2).of_le le_top }
  have h' := INV.isSurfaceComplexStructure_comp σ D'.isDiagram.complexStructure
  rw [show D'.inclusion ∘ σ = D.inclusion from h] at h'
  exact splitting_eq_of_isSurfaceComplexStructure D.isDiagram.complexStructure h'

end FloerAnalysis
