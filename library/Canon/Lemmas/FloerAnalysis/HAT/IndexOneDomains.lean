/-
Two properties of the domains of index one of a nice diagram.
-/
import Canon.FloerAnalysis.Diagram
import Canon.FloerAnalysis.Domain

/-!
# Counts and domains of index one

In a nice diagram a non-negative domain of index one that avoids the basepoints is an empty bigon or
square, and a generic path counts an odd number over the classes with such a domain.  These are the
two properties of a pointed diagram under which its hat differential is combinatorial.

## Main definitions

* `FloerAnalysis.CodeCells.CountsPolygons`: the counts of a path.
* `FloerAnalysis.CodeCells.IndexOneDomainsArePolygons`: the shape of the domains.
-/

noncomputable section

open Set HeegaardFloer
open scoped Manifold

namespace FloerAnalysis.CodeCells

variable (D : PointedDiagram)
  (J : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p)

/-- The path counts as in a nice diagram: an odd number over all classes with one empty bigon or
square as domain, and nothing for the other classes of index one avoiding the basepoints. -/
def CountsPolygons : Prop :=
  ∀ (x y : D.Generator)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
    IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ →
    IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
      (∀ f, IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
          (IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 1 x.1 y.1 f ∨
            IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 2 x.1 y.1 f) →
        Odd (⋃ (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
            (_ : IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ f),
          unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
            (torus (range ∘ D.upper)) x.1 y.1 ψ).ncard) ∧
      ((¬ ∃ f, IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f ∧
          (IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 1 x.1 y.1 f ∨
            IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 2 x.1 y.1 f)) →
        moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 φ = ∅)

/-- A non-negative domain of index one avoiding the basepoints is an empty bigon or square. -/
def IndexOneDomainsArePolygons : Prop :=
  ∀ (x y : D.Generator)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) f,
    IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
    IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ →
    IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
    (∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f p) →
    IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 1 x.1 y.1 f ∨
      IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 2 x.1 y.1 f

end FloerAnalysis.CodeCells
