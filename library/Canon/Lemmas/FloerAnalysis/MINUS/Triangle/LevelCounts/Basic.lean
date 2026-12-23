/-
Finitely many discs and triangles of each multiplicity at the point, none of negative multiplicity,
and evenly many configurations over each class of index one.
-/
import Canon.FloerAnalysis.Naturality.TriangleStep
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.LevelCounts.Core

/-!
# Triangles of each multiplicity at the basepoint

## Main results

* `FloerAnalysis.MinusTriangle.LevelEnds`: finitely many points of each multiplicity, none
  negative, evenly many configurations.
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

/-- Finitely many discs and triangles of each multiplicity at the point, none of negative
multiplicity, and evenly many configurations over each class of index one: what holds for
admissible diagrams and generic structures. -/
structure LevelEnds : Prop where
  /-- The point lies off the circles. -/
  off : ∀ k, p ∉ range (α k) ∧ p ∉ range (β k) ∧ p ∉ range (γ k)
  /-- The discs of the first pair of each multiplicity are finitely many. -/
  finite_ab : ∀ x x' n, Finite (DiscLevels.LevelDisc α β p Jab x x' n)
  /-- The discs of the second pair of each multiplicity are finitely many. -/
  finite_bc : ∀ y y' n, Finite (DiscLevels.LevelDisc β γ p Jbc y y' n)
  /-- The discs of the third pair of each multiplicity are finitely many. -/
  finite_ac : ∀ v v' n, Finite (DiscLevels.LevelDisc α γ p Jac v v' n)
  /-- The triangles of each multiplicity are finitely many. -/
  finite : ∀ x y v n, Finite (LevelTriangle α β γ p K x y v n)
  /-- The discs of the first pair are non-negative at the point. -/
  nonneg_ab : ∀ (x x' : Gen α β) (t : Disc α β Jab x x') (n : ℤ),
    IsClassMultiplicity (range ∘ α) (range ∘ β) p t.1.1 n → 0 ≤ n
  /-- The discs of the second pair are non-negative at the point. -/
  nonneg_bc : ∀ (y y' : Gen β γ) (t : Disc β γ Jbc y y') (n : ℤ),
    IsClassMultiplicity (range ∘ β) (range ∘ γ) p t.1.1 n → 0 ≤ n
  /-- The discs of the third pair are non-negative at the point. -/
  nonneg_ac : ∀ (v v' : Gen α γ) (t : Disc α γ Jac v v') (n : ℤ),
    IsClassMultiplicity (range ∘ α) (range ∘ γ) p t.1.1 n → 0 ≤ n
  /-- The rigid triangles are non-negative at the point. -/
  nonneg : ∀ (x : Gen α β) (y : Gen β γ) (v : Gen α γ)
    (t : RigidTriangles (range ∘ α) (range ∘ β) (range ∘ γ) K (x : SymmetricProductSpace S d) y v)
    (n : ℤ), IsTriangleMultiplicity p t.1.1 n → 0 ≤ n
  /-- The configurations over a class of index one are evenly many. -/
  even : ∀ (x : Gen α β) (y : Gen β γ) (v : Gen α γ) ψ,
    IsTriangleIndex (range ∘ α) (range ∘ β) (range ∘ γ) ψ 1 →
    (Nat.card {t // glue (range ∘ α) (range ∘ β) (range ∘ γ) Jab Jbc Jac K x y v t = ψ} :
      ZMod 2) = 0

end FloerAnalysis.MinusTriangle
