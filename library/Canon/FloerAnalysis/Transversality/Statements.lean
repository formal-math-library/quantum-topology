/-
Transversality of the moduli spaces of holomorphic discs for generic paths of nearly symmetric
almost complex structures.
-/
import Canon.FloerAnalysis.Diagram
import Canon.FloerAnalysis.Translation
import Canon.Geometry.Manifold.SymmetricProduct.HolomorphicStructure
import Canon.HeegaardFloer.Holomorphic.LinkComplex
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Transversality for discs

The non-constant holomorphic discs of a pointed diagram are cut out transversally for a generic
path of nearly symmetric almost complex structures.
-/

open scoped Manifold ContDiff

open HeegaardFloer Metric

namespace FloerAnalysis

/-- Let `A` be data for nearly symmetric almost complex structures on a pointed diagram `D`.  For
a generic path `J` of them, that is, on a dense countable intersection of open sets of paths, the
following holds for all generators `x`, `y` and every class `φ` of Whitney discs from `x` to `y`,
whose one Maslov index is `μ`.  In the topology of uniform convergence on the closed disc (the
compact-open topology) the non-constant `J`-holomorphic discs in `φ` form a topological manifold
of dimension `μ` without boundary; there are none when `μ ≤ 0`; the translations of the strip
preserve them and act on them freely and properly, that is, `(τ, u) ↦ (τ · u, u)` is a proper
map.
The smooth structure of `Sym^d(Σ)`, in which the discs are holomorphic, is that of `Sym^d(j)`,
`SymmetricProductSpace.holomorphicStructure`.

Catalogue: qt-thm-w-step-floer-transversality-for-discs -/
theorem transversality_for_discs (D : PointedDiagram) (A : AnalyticData D) :
    letI := SymmetricProductSpace.holomorphicStructure D.Surface D.d
    A.HoldsForGenericPath fun (J : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
        TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p) =>
      ∀ (x y : D.Generator)
        (φ : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper)) x.1 y.1),
        ∃ μ : ℤ,
          (∀ ν, IsMaslovIndex (Set.range ∘ D.lower) (Set.range ∘ D.upper) φ ν ↔ ν = μ) ∧
          let M := {u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (Set.range ∘ D.lower))
              (torus (Set.range ∘ D.upper)) x.1 y.1 φ |
            ∃ z z' : closedBall (0 : ℂ) 1, u z ≠ u z'}
          (μ ≤ 0 → M = ∅) ∧
          (∀ n : ℕ, μ = n → T2Space M ∧ SecondCountableTopology M ∧
            Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin n)) M)) ∧
          (∀ τ : ℝ, ∀ u ∈ M, translate τ u = u → τ = 0) ∧
          ∃ h : ∀ τ : ℝ, ∀ u ∈ M, translate τ u ∈ M,
            IsProperMap fun p : ℝ × M =>
              ((⟨translate p.1 p.2, h p.1 p.2 p.2.2⟩ : M), p.2) := sorry

end FloerAnalysis
