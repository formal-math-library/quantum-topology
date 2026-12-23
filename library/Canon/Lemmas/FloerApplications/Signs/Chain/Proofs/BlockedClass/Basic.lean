/-
The class has index one and meets neither the basepoints nor the further points.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Tamed.NearlySymmetric
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.TorusFraming

/-!
# The class has index one and meets neither the basepoints nor the further points

## Main results

* `FarFloer.Signs.IsBlockedClass`: the classes.
-/

open Set Function HeegaardFloer FloerAnalysis  FloerAnalysis.Orientation
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Signs

/-- The class has index one and meets neither the basepoints nor the further points. -/
def IsBlockedClass (D : PointedDiagram) (z : Finset D.Surface) (x y : D.Generator)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : SymmetricProductSpace D.Surface D.d) y) : Prop :=
  (∀ μ, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ → μ = 1) ∧
    (∀ i n, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) φ n ↔ n = 0) ∧
    ∀ p ∈ z, ∀ n, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) p φ n ↔ n = 0

end FarFloer.Signs

end
