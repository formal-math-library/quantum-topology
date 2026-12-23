/-
Definitions and first lemmas: operators and labels of weighted sums.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Plus.WeightedValues.Basic
import Mathlib.Algebra.Group.Int.Even
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Operators and labels of weighted sums: definitions and first lemmas

## Main definitions

* `FloerAnalysis.Weighted.loopOperator`: the derivative of the disc sums along a functional.
-/

open scoped Manifold ContDiff
open Function HeegaardFloer HeegaardFloer.CurveFamily Set

noncomputable section

namespace FloerAnalysis.Weighted

/-! ### Sums of derived weights -/

variable {Λ : Type*} [CommRing Λ] {l : ℕ} {u : Fin l → Λ}

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {α β γ : Fin d → Circle → S} {w : Fin l → S}
  {J Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {K : ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

variable (u α β w J) in
/-- The derivative of the disc sums along a functional: the operator of a loop. -/
def loopOperator (a : Fin l → Λ) : Matrix (Degeneration.Gen α β) (Degeneration.Gen α β) Λ :=
  Matrix.of fun x y => ∑ᶠ t : Degeneration.Disc α β J x y,
    derivedWeight u a (Degeneration.exponent α β w t.1.1)

end FloerAnalysis.Weighted
