/-
Subsets that are the real vectors in charts.
-/
import Canon.HeegaardFloer.Holomorphic.StripOperator
import Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Flattened subsets

Bookkeeping for the chart families along discs: a subset of a manifold modelled on `ℂ^d` is
flattened when around each of its points a chart of the smooth structure makes it `ℝ^d`.
-/

open scoped Manifold ContDiff

namespace FloerAnalysis.GLUB

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- Near each of its points the subset `T` is `ℝ^d` in some smooth chart. -/
def IsFlattened (T : Set X) : Prop :=
  ∀ z ∈ T, ∃ φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin d → ℂ) (∞ : ℕ∞ω) X,
    z ∈ φ.source ∧ ∀ x ∈ φ.source, x ∈ T ↔ φ x ∈ HeegaardFloer.realVectors d

end FloerAnalysis.GLUB
