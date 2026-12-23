/-
Paths that are regular for the minus complex of a diagram.
-/
import Canon.Lemmas.FloerAnalysis.CONT.HatRegular

/-!
# Regularity for the minus complex

The minus complex counts discs of every multiplicity at the basepoints, so regularity of a path is
asked at the non-constant discs of all classes between generators.

## Main definitions

* `FloerAnalysis.PointedDiagram.IsMinusRegular`: every non-constant disc between generators is
  regular.

## Main results

* `FloerAnalysis.PointedDiagram.IsMinusRegular.isHatRegular`: such a path is regular for the hat
  complex.
-/

open scoped Manifold ContDiff ENNReal
open Set HeegaardFloer

noncomputable section

namespace FloerAnalysis.PointedDiagram

/-- The path `J` is regular for the minus complex of `D`: every non-constant disc between
generators is regular, whatever its multiplicities at the basepoints. -/
def IsMinusRegular (D : PointedDiagram) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) : Prop :=
  ∀ (x y : D.Generator)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : SymmetricProductSpace D.Surface D.d) (y : SymmetricProductSpace D.Surface D.d)),
    ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x : SymmetricProductSpace D.Surface D.d) y φ,
      (∃ z, u z ≠ x) →
        TR.IsRegularDisc p J (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
          (x : SymmetricProductSpace D.Surface D.d) y u

/-- A path regular for the minus complex is regular for the hat complex. -/
theorem IsMinusRegular.isHatRegular {D : PointedDiagram} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (h : D.IsMinusRegular p J) : D.IsHatRegular p J :=
  fun x y φ _ => h x y φ

end FloerAnalysis.PointedDiagram
