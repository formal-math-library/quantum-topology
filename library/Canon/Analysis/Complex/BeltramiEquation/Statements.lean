/-
The measurable Riemann mapping theorem.
-/
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Canon.Analysis.Complex.BeltramiEquation

/-!
# The measurable Riemann mapping theorem

Existence and uniqueness of normalised homeomorphic solutions of the Beltrami equation, and their
holomorphic dependence on the coefficient.
-/

open MeasureTheory
open scoped ENNReal

namespace Complex

/-- The measurable Riemann mapping theorem. A measurable coefficient `μ` with essential supremum
of `|μ|` less than one has exactly one normalised homeomorphic solution of its Beltrami equation.
If the coefficient, as a point `m t` of `L^∞`, depends holomorphically on `t` in an open set `Λ`
of `ℂ`, then at each `z` the value of the solution is a holomorphic function of `t` on `Λ`.

Catalogue: qt-thm-w-step-measurable-riemann-mapping -/
theorem measurableRiemannMapping :
    (∀ μ : ℂ → ℂ, AEMeasurable μ volume → eLpNormEssSup μ volume < 1 →
      ∃! f : OnePoint ℂ ≃ₜ OnePoint ℂ, IsNormalisedBeltramiHomeomorph μ f) ∧
    ∀ (Λ : Set ℂ) (m : ℂ → Lp ℂ ∞ (volume : Measure ℂ)) (F : ℂ → OnePoint ℂ ≃ₜ OnePoint ℂ),
      IsOpen Λ → DifferentiableOn ℂ m Λ → (∀ t ∈ Λ, ‖m t‖ < 1) →
      (∀ t ∈ Λ, IsNormalisedBeltramiHomeomorph (m t : ℂ → ℂ) (F t)) →
      ∀ z : ℂ, ∃ h : ℂ → ℂ, DifferentiableOn ℂ h Λ ∧
        ∀ t ∈ Λ, F t (z : OnePoint ℂ) = (h t : OnePoint ℂ) :=
  sorry

end Complex
