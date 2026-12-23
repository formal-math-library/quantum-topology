/-
The count of rigid triangles in all Spin^c structures.
-/
import Canon.FloerAnalysis.Naturality.TriangleStep.LevelCount

/-!
# Counts in all `Spin^c` structures

## Main results

* `FloerAnalysis.triangleLevelCount_univ`: the count in all structures is that of the triangles in
  the classes of index zero with the given multiplicity.
-/

open scoped Manifold ContDiff

open HeegaardFloer

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

/-- The count in all `Spin^c` structures at once puts no condition on the structure of a class. -/
theorem triangleLevelCount_univ (a b c : Fin d → Set S) (z : S)
    (J : ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (x y v : SymmetricProductSpace S d) (n : ℤ) :
    triangleLevelCount a b c z J x y v n =
      ({u | ∃ ψ : TriangleClass (torus a) (torus b) (torus c) x y v,
          (∀ μ, IsTriangleIndex a b c ψ μ ↔ μ = 0) ∧ (∀ m, IsTriangleMultiplicity z ψ m ↔ m = n) ∧
          u ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) J ψ} :
        Set C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S d)).ncard :=
  rfl

end FloerAnalysis
