/-
Positivity of the domains of holomorphic discs and the energy bound: statements.
-/
import Canon.FloerAnalysis.Diagram
import Canon.FloerAnalysis.Domain
import Canon.FloerAnalysis.Energy
import Canon.Geometry.Manifold.SymmetricProduct.HolomorphicStructure

/-!
# Positivity of domains and the energy bound

For a path of nearly symmetric almost complex structures a holomorphic disc has a domain without
negative coefficients, which vanishes for constant discs alone, and the discs of one class have
bounded energy.

## Main statement

* `FloerAnalysis.exists_metric_forall_domain_nonneg_and_energy_le`
-/

open scoped Manifold ContDiff

namespace FloerAnalysis

/-- **Positivity of domains and the energy bound.**  Let `D` be a pointed diagram.  There is a
Riemannian metric `G` on `Sym^d(Σ)` such that, for all data `A` for nearly symmetric structures,
every path `J` of them, all generators `x`, `y` and every class `φ` of Whitney discs from `x` to
`y`, the following hold.  Every `J`-holomorphic disc `u` in the class `φ` has a domain, all of its
coefficients off the curves are non-negative, and if all of them are zero then `u` is constant at
`x`.  The energies for `G` of these discs on the open unit disc, which is conformally the strip,
have a common finite bound.  The smooth structure of `Sym^d(Σ)`, in which the metrics and the
tangent spaces are taken, is that of `Sym^d(j)`, `SymmetricProductSpace.holomorphicStructure`.

Convention: a path `J` of data `A` (`IsPath`) is nearly symmetric: every `J_s` is `Sym^d(j)` on the open `V`, which holds the diagonal and each divisor `{z} × Sym^(d-1)` of a marked point, and tamed off it by a Kähler form of `Σ^d`; energies are taken on the open disc.
Catalogue: qt-thm-w-step-floer-positivity-and-energy-bound -/
theorem exists_metric_forall_domain_nonneg_and_energy_le (D : PointedDiagram) :
    letI := SymmetricProductSpace.holomorphicStructure D.Surface D.d
    ∃ G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
        fun p : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p,
      ∀ (A : AnalyticData D)
        (J : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
          TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p),
        A.IsPath J → ∀ (x y : D.Generator)
          (φ : HeegaardFloer.WhitneyClass (HeegaardFloer.torus (Set.range ∘ D.lower))
            (HeegaardFloer.torus (Set.range ∘ D.upper))
            (x : SymmetricProductSpace D.Surface D.d) (y : SymmetricProductSpace D.Surface D.d)),
          (∀ u ∈ HeegaardFloer.moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J
              (HeegaardFloer.torus (Set.range ∘ D.lower))
              (HeegaardFloer.torus (Set.range ∘ D.upper)) x y φ,
            ∃ f : D.Surface → ℤ, IsDomain (Set.range ∘ D.lower) (Set.range ∘ D.upper) φ f ∧
              (∀ p ∉ (⋃ i, Set.range (D.lower i)) ∪ ⋃ j, Set.range (D.upper j), 0 ≤ f p) ∧
              ((∀ p ∉ (⋃ i, Set.range (D.lower i)) ∪ ⋃ j, Set.range (D.upper j), f p = 0) →
                ∀ z, u z = x)) ∧
            ∃ C : NNReal, ∀ u ∈ HeegaardFloer.moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J
                (HeegaardFloer.torus (Set.range ∘ D.lower))
                (HeegaardFloer.torus (Set.range ∘ D.upper)) x y φ,
              ∀ v : ℂ → SymmetricProductSpace D.Surface D.d,
                (∀ z : Metric.closedBall (0 : ℂ) 1, v z = u z) →
                energy G (Metric.ball 0 1) v ≤ C :=
  sorry

end FloerAnalysis
