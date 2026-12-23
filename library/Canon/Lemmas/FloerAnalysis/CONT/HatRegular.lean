/-
Paths that are regular for the hat complex of a diagram.
-/
import Canon.FloerAnalysis.Diagram
import Canon.FloerAnalysis.Domain
import Canon.Lemmas.FloerAnalysis.TR.DiscChart

/-!
# Regularity for the hat complex

The hat complex sees only the classes that avoid the basepoints: its differential counts discs of
these classes, and every member of a broken limit of such a class avoids them too, as domains are
not negative.  So regularity of a path is asked at the non-constant discs of these classes only;
this is what the split paths of a stabilised diagram satisfy.

## Main definitions

* `FloerAnalysis.PointedDiagram.IsHatRegular`: every non-constant disc of a class that avoids the
  basepoints is regular.
-/

open scoped Manifold ContDiff ENNReal
open Set Metric HeegaardFloer

noncomputable section

namespace FloerAnalysis.PointedDiagram

/-- The path `J` is regular for the hat complex of `D`: every non-constant disc of a class between
generators that avoids the basepoints is regular. -/
def IsHatRegular (D : PointedDiagram) (p : ℝ≥0∞) [Fact (1 ≤ p)]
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

end FloerAnalysis.PointedDiagram
