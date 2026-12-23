/-
Statement: the unparametrised moduli spaces of index one are finite for a generic path.
-/
import Canon.FloerAnalysis.Diagram
import Canon.FloerAnalysis.Domain
import Canon.Geometry.Manifold.SymmetricProduct.HolomorphicStructure
import Canon.HeegaardFloer.Holomorphic.LinkComplex

/-!
# Finitely many holomorphic disks of index one

For a pointed diagram with data `(j, η, V)` and a generic path of nearly symmetric almost complex
structures, every `w`-free class of Whitney disks of Maslov index one between two generators has
only finitely many holomorphic disks up to translation.
-/

open scoped Manifold ContDiff

open HeegaardFloer

namespace FloerAnalysis

/-- For every pointed diagram and data for nearly symmetric almost complex structures on it, a
generic path `J_s` of these structures, one from a dense countable intersection of open sets of
paths, has finitely many unparametrised holomorphic disks in every `w`-free class of Maslov index
one between any two generators: `M(φ) / ℝ` is finite.  The paths and the disks live on
`Sym^d(Σ)` with the structure `Sym^d(j)`, `SymmetricProductSpace.holomorphicStructure`.

Catalogue: qt-thm-w-step-floer-compactness-in-index-one -/
theorem finite_unparametrizedModuli_of_index_one (D : PointedDiagram) (A : AnalyticData D) :
    letI := SymmetricProductSpace.holomorphicStructure D.Surface D.d
    A.HoldsForGenericPath fun (J : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
        TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p) =>
      ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper)) x.1 y.1),
      IsWFree (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.w φ →
      IsMaslovIndex (Set.range ∘ D.lower) (Set.range ∘ D.upper) φ 1 →
        (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (Set.range ∘ D.lower))
          (torus (Set.range ∘ D.upper)) x.1 y.1 φ).Finite :=
  sorry

end FloerAnalysis
