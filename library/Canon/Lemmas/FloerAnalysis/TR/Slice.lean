/-
The equation at a fixed parameter.
-/
import Canon.Lemmas.FloerAnalysis.TR.DiscChart
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The equation at a fixed parameter

For a family of paths the equation at the parameter `c` is the equation of the constant family at
that path, so regularity in the sections does not depend on which of the two is used.

## Main results

* `FloerAnalysis.TR.stripMap_const`: the two equations agree.
* `FloerAnalysis.TR.isRegularZero_iff_const`: so do their regular zeros.
* `FloerAnalysis.TR.isRegularDisc_of_family`: a regular zero of a family gives a regular disc.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric HeegaardFloer

noncomputable section

namespace FloerAnalysis.TR

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {P Q : Type*}

/-- At a fixed parameter the equation of a family is that of the constant family. -/
theorem stripMap_const [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q]
    [NormedSpace ℝ Q] (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X)
    (J : P → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (c : P) (c' : Q) (ξ : StripSections d p) :
    stripMap (chartLead Φ fun _ : Q => J c) (chartZero Φ fun _ : Q => J c) (c', ξ) =
      stripMap (chartLead Φ J) (chartZero Φ J) (c, ξ) :=
  rfl

variable [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- Where both equations are differentiable the regular zeros of the family at the parameter `c`
are those of the constant family. -/
theorem isRegularZero_iff_const (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X)
    (J : P → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (c : P) (c' : Q) (ξ : StripSections d p)
    (h : DifferentiableAt ℝ (stripMap (chartLead Φ J) (chartZero Φ J)) (c, ξ))
    (h' : DifferentiableAt ℝ
      (stripMap (chartLead Φ fun _ : Q => J c) (chartZero Φ fun _ : Q => J c)) (c', ξ)) :
    IsRegularZero (chartLead Φ fun _ : Q => J c) (chartZero Φ fun _ : Q => J c) (c', ξ) ↔
      IsRegularZero (chartLead Φ J) (chartZero Φ J) (c, ξ) := by
  set f := stripMap (p := p) (chartLead Φ J) (chartZero Φ J)
  set g := stripMap (p := p) (chartLead Φ fun _ : Q => J c) (chartZero Φ fun _ : Q => J c)
  have h₁ : HasFDerivAt (fun η => f (c, η))
      ((fderiv ℝ f (c, ξ)).comp (ContinuousLinearMap.inr ℝ P (StripSections d p))) ξ :=
    h.hasFDerivAt.comp ξ (hasFDerivAt_prodMk_right c ξ)
  have h₂ : HasFDerivAt (fun η => g (c', η))
      ((fderiv ℝ g (c', ξ)).comp (ContinuousLinearMap.inr ℝ Q (StripSections d p))) ξ :=
    h'.hasFDerivAt.comp ξ (hasFDerivAt_prodMk_right c' ξ)
  rw [IsRegularZero, IsRegularZero]
  change g (c', ξ) = 0 ∧ Function.Surjective _ ↔ f (c, ξ) = 0 ∧ _
  rw [h₂.unique h₁]
  rfl

/-- A regular zero of a family in a chart makes the disc of its section regular. -/
theorem isRegularDisc_of_family {Tα Tβ : Set X} {x y : X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
    {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)}
    {ρ R : ℝ} (hΦ : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    {J : P → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {c : P} {ξ : StripSections d p}
    {u : C(closedBall (0 : ℂ) 1, X)} (hu : IsSectionOf Φ ρ ξ u)
    (hreg : IsRegularZero (chartLead Φ J) (chartZero Φ J) (c, ξ))
    (h : DifferentiableAt ℝ (stripMap (chartLead Φ J) (chartZero Φ J)) (c, ξ))
    (h' : DifferentiableAt ℝ (stripMap (chartLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => J c)
      (chartZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => J c)) (0, ξ)) :
    IsRegularDisc p (J c) Tα Tβ x y u :=
  ⟨Φ, Ψ, V, W, ρ, R, hΦ, ξ, hu, (isRegularZero_iff_const Φ J c 0 ξ h h').2 hreg⟩

end FloerAnalysis.TR
