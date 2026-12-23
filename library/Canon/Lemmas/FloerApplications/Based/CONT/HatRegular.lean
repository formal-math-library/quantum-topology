/-
Lemmas on holomorphic discs for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.Diagram
import Canon.Lemmas.FloerAnalysis.CONT.HatRegular

/-!
# Regularity for the hat complex, for based diagrams

The results of
`Canon.Lemmas.FloerAnalysis.CONT.HatRegular`
that concern the diagram, for a
`FarFloer.Based.BasedDiagram`, whose circles need not be `genus + k - 1` in number.
-/

open scoped Manifold ContDiff ENNReal
open Set Metric HeegaardFloer

noncomputable section

namespace FarFloer.Based.BasedDiagram

open FloerAnalysis

/-- The path `J` is regular for the hat complex of `D`: every non-constant disc of a class between
generators that avoids the basepoints is regular. -/
def IsHatRegular (D : BasedDiagram) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) : Prop :=
  ∀ (x y : D.Generator)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : SymmetricProductSpace D.Surface D.d) (y : SymmetricProductSpace D.Surface D.d)),
    IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
          (x : SymmetricProductSpace D.Surface D.d) y φ,
        (∃ z, u z ≠ x) →
          TR.IsRegularDisc p J (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
            (x : SymmetricProductSpace D.Surface D.d) y u

end FarFloer.Based.BasedDiagram
