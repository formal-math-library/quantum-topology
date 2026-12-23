/-
The holomorphic discs of index one in a nice pointed Heegaard diagram.
-/
import Canon.FloerAnalysis.Diagram
import Canon.FloerAnalysis.Domain
import Canon.Geometry.Manifold.SymmetricProduct.HolomorphicStructure

/-!
# Disc counts in nice diagrams

A pointed diagram is nice when every region without a basepoint is a bigon or a square.  In such a
diagram the index one holomorphic discs that avoid the basepoints are counted by combinatorics.

## Main statement

* `FloerAnalysis.counts_in_nice_diagrams`: for a generic path the count is odd for the empty
  embedded bigons and squares, and every other moduli space of these discs is empty.
-/

namespace FloerAnalysis

open HeegaardFloer
open scoped Manifold ContDiff

/-- **Disc counts in nice diagrams.** Let every region of the pointed diagram `D` that contains
no basepoint be a bigon or a square, and let `A` be analytic data for it.  For a generic path `J`
of nearly symmetric structures, the smooth structure of `Sym^d(Σ)` being that of `Sym^d(j)`,
`SymmetricProductSpace.holomorphicStructure`, for all generators `x`, `y` and every class `φ`
from `x` to `y` with multiplicity zero at all basepoints and Maslov index one:
* if the domain `f` of `φ` is an embedded bigon or square with no point of `x` or `y` in its
  interior, then the number of points of `M(φ)/ℝ` is odd, unless `g = 2` and `k = 1`; and in every
  case, that one included, the union of the `M(ψ)/ℝ` over the classes `ψ` with domain `f` has an
  odd, hence finite, number of points;
* otherwise `M(φ)` is empty.

Catalogue: qt-thm-w-step-floer-counts-in-nice-diagrams
See more: sarkar-wang-algorithm-heegaard-floer p.5 ; ozsvath-szabo-holomorphic-disks p.12
Convention: for g = 2, k = 1 classes share domains and the count is false class by class, so there it is claimed by domain, as the first source counts (this is asserted for every (g, k)); A's metric is Hermitian, as IsNearlySymmetric asks in exists_isNearlySymmetric, so η is Kähler. -/
theorem counts_in_nice_diagrams (D : PointedDiagram) (A : AnalyticData D)
    (hnice : Manifold3.IsNiceDiagram (Set.univ : Set D.Surface) D.lower D.upper (Set.range D.w)) :
    letI := SymmetricProductSpace.holomorphicStructure D.Surface D.d
    A.HoldsForGenericPath fun (J : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
        TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p) =>
      ∀ (x y : D.Generator)
        (φ : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper)) x.1 y.1),
      IsWFree (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.w φ →
      IsMaslovIndex (Set.range ∘ D.lower) (Set.range ∘ D.upper) φ 1 →
        (∀ f, IsDomain (Set.range ∘ D.lower) (Set.range ∘ D.upper) φ f →
            (IsEmptyPolygon (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.w 1 x.1 y.1 f ∨
              IsEmptyPolygon (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.w 2 x.1 y.1 f) →
          (¬ (D.genus = 2 ∧ D.k = 1) →
            Odd (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (Set.range ∘ D.lower))
              (torus (Set.range ∘ D.upper)) x.1 y.1 φ).ncard) ∧
          Odd (⋃ (ψ : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper))
              x.1 y.1) (_ : IsDomain (Set.range ∘ D.lower) (Set.range ∘ D.upper) ψ f),
            unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (Set.range ∘ D.lower))
              (torus (Set.range ∘ D.upper)) x.1 y.1 ψ).ncard) ∧
        ((¬ ∃ f, IsDomain (Set.range ∘ D.lower) (Set.range ∘ D.upper) φ f ∧
            (IsEmptyPolygon (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.w 1 x.1 y.1 f ∨
              IsEmptyPolygon (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.w 2 x.1 y.1 f)) →
          moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (Set.range ∘ D.lower))
            (torus (Set.range ∘ D.upper)) x.1 y.1 φ = ∅) := sorry

end FloerAnalysis
