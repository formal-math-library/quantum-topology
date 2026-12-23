/-
Regularity and decay of holomorphic disks.
-/
import Canon.FloerAnalysis.Diagram
import Canon.FloerAnalysis.DiskRegularity
import Canon.Geometry.Manifold.SymmetricProduct.HolomorphicStructure

/-!
# Holomorphic disks are smooth and decay exponentially

For a nearly symmetric path of almost complex structures on the symmetric product of a pointed
diagram, a holomorphic Whitney disk, which by definition is only continuous on the closed disk and
smooth inside, is smooth up to the boundary away from `±i` and converges exponentially to its two
generators at the ends of the strip.
-/

open scoped Manifold ContDiff

namespace FloerAnalysis

/-- For every path of nearly symmetric almost complex structures, every holomorphic disk between
two generators is smooth up to the boundary away from `±i` and, on the strip, converges to the two
generators exponentially fast with all derivatives.  The smooth structure of `Sym^d(Σ)` is that
of `Sym^d(j)`, `SymmetricProductSpace.holomorphicStructure`.

Catalogue: qt-thm-w-step-floer-holomorphic-discs-are-smooth-and-decay -/
theorem holomorphicDisk_isSmooth_and_decays (D : PointedDiagram) (A : AnalyticData D) :
    letI := SymmetricProductSpace.holomorphicStructure D.Surface D.d
    ∀ (J : ℝ → ∀ z : SymmetricProductSpace D.Surface D.d,
        TangentSpace 𝓘(ℝ, Fin D.d → ℂ) z →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) z),
      A.IsPath J → ∀ (x y : D.Generator)
        (φ : HeegaardFloer.WhitneyClass (HeegaardFloer.torus (Set.range ∘ D.lower))
          (HeegaardFloer.torus (Set.range ∘ D.upper)) x.1 y.1)
        (u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)),
        u ∈ HeegaardFloer.moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J
          (HeegaardFloer.torus (Set.range ∘ D.lower)) (HeegaardFloer.torus (Set.range ∘ D.upper))
          x.1 y.1 φ →
        IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) u ∧
          HasExponentialEnds 𝓘(ℝ, Fin D.d → ℂ) u x.1 y.1 := sorry

end FloerAnalysis
