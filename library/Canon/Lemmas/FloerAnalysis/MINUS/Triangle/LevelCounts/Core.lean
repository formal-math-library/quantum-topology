/-
The counts of discs and triangles of each multiplicity at the basepoint obey the Leibniz rule.
-/
import Canon.FloerAnalysis.Naturality.TriangleStep.LevelCount
import Canon.Lemmas.FloerAnalysis.Flavours.DiscCounts
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.ChainMap.Basic
import Canon.Lemmas.FloerAnalysis.TRI.TriangleClassIndex

/-!
# Triangles of each multiplicity at a basepoint

* `FloerAnalysis.MinusTriangle.LevelTriangle`: the rigid triangles between three generators of
  multiplicity `n` at the point.
-/

open scoped Manifold ContDiff

open HeegaardFloer HeegaardFloer.CurveFamily Set FloerAnalysis.Degeneration

noncomputable section

namespace FloerAnalysis.MinusTriangle

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} (α β γ : Fin d → Circle → S) (p : S)
  (Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
  (K : ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)

/-- The rigid triangles between three generators of multiplicity `n` at the point. -/
abbrev LevelTriangle (x : Gen α β) (y : Gen β γ) (v : Gen α γ) (n : ℤ) : Type _ :=
  {t : RigidTriangles (range ∘ α) (range ∘ β) (range ∘ γ) K
      (x : SymmetricProductSpace S d) y v // IsTriangleMultiplicity p t.1.1 n}

end FloerAnalysis.MinusTriangle
