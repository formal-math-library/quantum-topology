/-
Discs of a pointed diagram in chart families.
-/
import Canon.Lemmas.FloerAnalysis.REG.TorusChart.Diagram
import Canon.Lemmas.FloerAnalysis.TR.ChartStripCoeff
import Canon.Lemmas.FloerAnalysis.TR.NearlySymmetricFamily
import Canon.Lemmas.FloerAnalysis.TR.Slice
import Canon.HeegaardFloer.Holomorphic.LinkComplex
import Mathlib.Algebra.Module.LinearMap.Index
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic

/-!
# Discs of a diagram in chart families

The equation of discs of a pointed diagram read in a chart family: the linearisation at a
section, and the hypotheses on the coefficients for a family of nearly symmetric paths.  Two
properties of a diagram that the proof of transversality uses from elsewhere are named: every
disc has a chart family, and its linearisation is Fredholm of the Maslov index.

## Main definitions and results

* `FloerAnalysis.TR.linearisation Φ J ξ`: the derivative of the equation in the section.
* `FloerAnalysis.TR.fderiv_slice`: the same derivative for a family, at a parameter.
* `FloerAnalysis.TR.isStripCoeff_of_paths`: the coefficients of a family of nearly symmetric
  paths.
* `FloerAnalysis.TR.IsDisc`, `FloerAnalysis.TR.HasDiscCharts`, `FloerAnalysis.TR.HasDiscIndex`:
  the discs and the two properties.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric HeegaardFloer HeegaardFloer.PathCoefficients

noncomputable section

namespace FloerAnalysis.TR

section General

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] {p : ℝ≥0∞}
  [Fact (1 ≤ p)]

/-- The linearised equation at the section `ξ` for the path `J`, as a map of the sections. -/
def linearisation (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (ξ : StripSections d p) :
    StripSections d p →L[ℝ] MeasureTheory.Lp (Fin d → ℂ) p (MeasureTheory.volume.restrict strip) :=
  (fderiv ℝ (stripMap (chartLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => J)
    (chartZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => J)) ((0 : EuclideanSpace ℝ (Fin 0)), ξ)).comp
    (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0)) (StripSections d p))

/-- The derivative in the section of the equation of a family is the linearisation at the path
of the parameter. -/
theorem fderiv_slice {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (J : P → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (c : P)
    (ξ : StripSections d p)
    (h : DifferentiableAt ℝ (stripMap (chartLead Φ J) (chartZero Φ J)) (c, ξ))
    (h' : DifferentiableAt ℝ (stripMap (chartLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => J c)
      (chartZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => J c))
      ((0 : EuclideanSpace ℝ (Fin 0)), ξ)) :
    (fderiv ℝ (stripMap (chartLead Φ J) (chartZero Φ J)) (c, ξ)).comp
      (ContinuousLinearMap.inr ℝ P (StripSections d p)) = linearisation Φ (J c) ξ := by
  have h₁ := h.hasFDerivAt.comp ξ (hasFDerivAt_prodMk_right c ξ)
  have h₂ := h'.hasFDerivAt.comp ξ (hasFDerivAt_prodMk_right (0 : EuclideanSpace ℝ (Fin 0)) ξ)
  exact h₁.unique (h₂.congr_of_eventuallyEq (Filter.Eventually.of_forall fun η => rfl))

end General

variable {D : PointedDiagram} (A : AnalyticData D)

/-- The torus of the lower circles. -/
abbrev lowerTorus (D : PointedDiagram) : Set (SymmetricProductSpace D.Surface D.d) :=
  torus (range ∘ D.lower)

/-- The torus of the upper circles. -/
abbrev upperTorus (D : PointedDiagram) : Set (SymmetricProductSpace D.Surface D.d) :=
  torus (range ∘ D.upper)

variable {A}

/-- In a chart family, a family of nearly symmetric paths with smooth coefficients gives
coefficients of the strip equation. -/
theorem isStripCoeff_of_paths {x y : SymmetricProductSpace D.Surface D.d}
    {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
    {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R : ℝ}
    (h : IsDiscChart (lowerTorus D) (upperTorus D) x y Φ Ψ V W ρ R) {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] {U : Set P} (hU : IsOpen U)
    (F : P → A.PathsOf)
    (hsm : ∀ x₀ : SymmetricProductSpace D.Surface D.d, ContDiffOn ℝ ∞
      (fun b : P × (ℝ × (Fin D.d → ℂ)) => coefficients (F b.1).1 x₀ b.2)
      (U ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀).target))) :
    IsStripCoeff U ρ (R + 1) (chartLead Φ fun c => (F c).1) (chartZero Φ fun c => (F c).1) :=
  isStripCoeff_chart h hU (fun c => (F c).1) (fun c _ => (F c).2.1) hsm
    (fun c _ _ hz => TorusChart.exists_straightening_upper A.toNearlySymmetricData (F c).2 hz)
    (fun c _ _ hz => TorusChart.exists_straightening_lower A.toNearlySymmetricData (F c).2 hz)

/-- In a chart family one nearly symmetric path gives coefficients of the strip equation, as a
family with any space of parameters. -/
theorem isStripCoeff_const {x y : SymmetricProductSpace D.Surface D.d}
    {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
    {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R : ℝ}
    (h : IsDiscChart (lowerTorus D) (upperTorus D) x y Φ Ψ V W ρ R) (P : Type*)
    [NormedAddCommGroup P] [NormedSpace ℝ P] (J : A.PathsOf) :
    IsStripCoeff (univ : Set P) ρ (R + 1) (chartLead Φ fun _ : P => J.1)
      (chartZero Φ fun _ : P => J.1) :=
  isStripCoeff_of_paths h isOpen_univ (fun _ => J) fun x₀ =>
    ((isAlmostComplexPath_iff_contDiffOn_coefficients.1 J.2.1).2 x₀).comp
      contDiff_snd.contDiffOn fun _ hb => hb.2

variable (A)

/-- A holomorphic Whitney disc between two generators, for a path of the data. -/
def IsDisc (J : A.PathsOf) (x y : D.Generator)
    (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)) : Prop :=
  IsWhitneyDisk (lowerTorus D) (upperTorus D) x.1 y.1 u ∧
    IsHolomorphicDisk 𝓘(ℝ, Fin D.d → ℂ) J.1 u

/-- Every disc is a section of some chart family. -/
def HasDiscCharts (p : ℝ≥0∞) [Fact (1 ≤ p)] : Prop :=
  ∀ (J : A.PathsOf) (x y : D.Generator)
    (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)), IsDisc A J x y u →
    ∃ Φ Ψ V W ρ R, IsDiscChart (lowerTorus D) (upperTorus D) x.1 y.1 Φ Ψ V W ρ R ∧
      ∃ ξ : StripSections D.d p, IsSectionOf Φ ρ ξ u

/-- In every chart family the linearisation at a disc is Fredholm with index the Maslov index. -/
def HasDiscIndex (p : ℝ≥0∞) [Fact (1 ≤ p)] : Prop :=
  ∀ (J : A.PathsOf) (x y : D.Generator)
    (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
    (hu : IsDisc A J x y u) (Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d)
    (Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ)
    (V : Set ((ℝ × ℝ) × (Fin D.d → ℂ)))
    (W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)) (ρ R : ℝ),
    IsDiscChart (lowerTorus D) (upperTorus D) x.1 y.1 Φ Ψ V W ρ R →
    ∀ ξ : StripSections D.d p, IsSectionOf Φ ρ ξ u →
      (linearisation Φ J.1 ξ).IsFredholm ∧
        ∀ μ : ℤ, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper)
          (Quot.mk _ ⟨u, hu.1⟩ : WhitneyClass (lowerTorus D) (upperTorus D) x.1 y.1) μ →
          LinearMap.index (linearisation Φ J.1 ξ : StripSections D.d p →ₗ[ℝ]
            MeasureTheory.Lp (Fin D.d → ℂ) p (MeasureTheory.volume.restrict strip)) = μ

end FloerAnalysis.TR
