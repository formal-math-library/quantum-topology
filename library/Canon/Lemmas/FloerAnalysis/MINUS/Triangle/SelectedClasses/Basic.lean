/-
The rigid triangles of the selected classes.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.ChainMap

/-!
# The rigid triangles of the selected classes

## Main results

* `FloerAnalysis.MinusTriangle.SelectedTriangles`: the rigid triangles of selected classes.
-/

open scoped Manifold ContDiff

open HeegaardFloer HeegaardFloer.CurveFamily Set

noncomputable section

namespace FloerAnalysis.MinusTriangle

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d l : ℕ} (a b c : Fin d → Set S)
  (Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
  (K : ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
  (P : ∀ x y v : SymmetricProductSpace S d,
    TriangleClass (torus a) (torus b) (torus c) x y v → Prop)

/-- The rigid triangles of the selected classes. -/
abbrev SelectedTriangles (x y v : SymmetricProductSpace S d) : Type _ :=
  {t : RigidTriangles a b c K x y v // P x y v t.1.1}

end FloerAnalysis.MinusTriangle
