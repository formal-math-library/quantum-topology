/-
Statement: the ends of the unparametrised moduli spaces of index two are broken pairs of index one.
-/
import Canon.FloerAnalysis.Diagram
import Canon.FloerAnalysis.Domain
import Canon.FloerAnalysis.Juxtaposition
import Canon.FloerAnalysis.ModuliTopology
import Canon.Geometry.Manifold.SymmetricProduct.HolomorphicStructure
import Canon.HeegaardFloer.Holomorphic.LinkComplex
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The ends of the moduli spaces of index two

For a pointed diagram with data `(j, η, V)` and a generic path of nearly symmetric almost complex
structures, the unparametrised holomorphic disks in a `w`-free class of Maslov index two form the
interior of a compact one-manifold, whose boundary points correspond to the broken pairs of
unparametrised disks of index one.
-/

open scoped Manifold ContDiff

open HeegaardFloer

namespace FloerAnalysis

/-- For every pointed diagram and data for nearly symmetric almost complex structures on it, a
generic path `J_s` of these structures has the following property.  For every `w`-free class `φ`
of Maslov index two from a generator `x` to a generator `z` there is a compact one-manifold with
boundary `W` whose interior is homeomorphic to the space `M(φ) / ℝ` and whose boundary is in
bijection with the pairs in `M(φ₁) / ℝ × M(φ₂) / ℝ`, taken over all generators `y` and all
`w`-free classes `φ₁` from `x` to `y` and `φ₂` from `y` to `z`, both of Maslov index one, whose
juxtaposition is `φ`.

Catalogue: qt-thm-w-step-floer-ends-in-index-two -/
theorem exists_compactification_of_index_two (D : PointedDiagram) (A : AnalyticData D) :
    letI := SymmetricProductSpace.holomorphicStructure D.Surface D.d
    A.HoldsForGenericPath fun (J : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
        TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p) =>
      ∀ (x z : D.Generator)
      (φ : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper)) x.1 z.1),
      IsWFree (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.w φ →
      IsMaslovIndex (Set.range ∘ D.lower) (Set.range ∘ D.upper) φ 2 →
        ∃ (W : Type) (_ : TopologicalSpace W) (_ : CompactSpace W) (_ : T2Space W)
          (_ : ChartedSpace (EuclideanHalfSpace 1) W),
          Nonempty (UnparametrizedModuliSpace 𝓘(ℝ, Fin D.d → ℂ) J
            (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper)) x.1 z.1 φ ≃ₜ
              ↥((𝓡∂ 1).interior W)) ∧
          Nonempty (↥((𝓡∂ 1).boundary W) ≃
            Σ (y : D.Generator)
              (φ₁ : {φ₁ : WhitneyClass (torus (Set.range ∘ D.lower))
                  (torus (Set.range ∘ D.upper)) x.1 y.1 //
                IsWFree (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.w φ₁ ∧
                IsMaslovIndex (Set.range ∘ D.lower) (Set.range ∘ D.upper) φ₁ 1})
              (φ₂ : {φ₂ : WhitneyClass (torus (Set.range ∘ D.lower))
                  (torus (Set.range ∘ D.upper)) y.1 z.1 //
                IsWFree (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.w φ₂ ∧
                IsMaslovIndex (Set.range ∘ D.lower) (Set.range ∘ D.upper) φ₂ 1 ∧
                juxtapose φ₁.1 φ₂ = φ}),
              ↥(unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (Set.range ∘ D.lower))
                  (torus (Set.range ∘ D.upper)) x.1 y.1 φ₁.1) ×
                ↥(unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (Set.range ∘ D.lower))
                  (torus (Set.range ∘ D.upper)) y.1 z.1 φ₂.1)) :=
  sorry

end FloerAnalysis
