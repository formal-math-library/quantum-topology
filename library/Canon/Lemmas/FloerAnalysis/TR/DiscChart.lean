/-
Charts along the strip of a disc and regularity of a disc.
-/
import Canon.FloerAnalysis.DiskRegularity
import Canon.Lemmas.FloerAnalysis.GLUB.ChartEquation
import Canon.Lemmas.FloerAnalysis.TR.StripEquation

/-!
# Charts along a disc

A chart family along a reference map of the strip is a family `Φ (p, v)` of inverse charts, with
inverse `Ψ (p, z)`, that does not depend on `t` beyond a time `R`, has the zero section at the
generators there, and in which the tori are the real vectors on the two edges.  In it a disc near
the reference is a section of class `W^{1,p}`, and the disc is regular when the linearised
equation at this section is onto `L^p`.  This is bookkeeping for the proof of transversality.

## Main definitions

* `FloerAnalysis.TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R`: the hypotheses on a chart family.
* `FloerAnalysis.TR.chartLead Φ J`, `FloerAnalysis.TR.chartZero Φ J`: its coefficients, for a
  family `J` of paths with parameters.
* `FloerAnalysis.TR.IsSectionOf Φ ρ ξ u`: the disc `u` is the section `ξ`.
* `FloerAnalysis.TR.IsRegularDisc p J Tα Tβ x y u`: the disc is regular in some chart.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric HeegaardFloer

noncomputable section

namespace FloerAnalysis.TR

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The hypotheses on a chart family `Φ` with inverse `Ψ` along the strip of a disc from `x` to
`y`: on the open sets `V` and `W` it is smooth with invertible fibre derivative and smooth
inverse; `V` contains the ball of radius `ρ` over the strip; beyond `R` nothing depends on `t`
and the zero section is `x`, respectively `y`; on the edges `Tβ` at `s = 0` and `Tα` at `s = 1`
are exactly the real vectors. -/
structure IsDiscChart (Tα Tβ : Set X) (x y : X) (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X)
    (Ψ : (ℝ × ℝ) × X → Fin d → ℂ) (V : Set ((ℝ × ℝ) × (Fin d → ℂ))) (W : Set ((ℝ × ℝ) × X))
    (ρ R : ℝ) : Prop where
  radius_pos : 0 < ρ
  time_nonneg : 0 ≤ R
  isOpen_source : IsOpen V
  isOpen_target : IsOpen W
  subset_source : strip ×ˢ ball 0 ρ ⊆ V
  contMDiffOn : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ Φ V
  isInvertible : ∀ q ∈ V, (GLUB.fibreDeriv Φ q).IsInvertible
  contMDiffOn_inverse :
    ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ Ψ W
  left_inv : ∀ q ∈ V, (q.1, Φ q) ∈ W ∧ Ψ (q.1, Φ q) = q.2
  right_inv : ∀ q ∈ W, (q.1, Ψ q) ∈ V ∧ Φ (q.1, Ψ q) = q.2
  static_pos : ∀ (q : (ℝ × ℝ) × (Fin d → ℂ)) (t : ℝ), q ∈ V → R < q.1.2 → R < t →
    ((q.1.1, t), q.2) ∈ V ∧ Φ q = Φ ((q.1.1, t), q.2)
  static_neg : ∀ (q : (ℝ × ℝ) × (Fin d → ℂ)) (t : ℝ), q ∈ V → q.1.2 < -R → t < -R →
    ((q.1.1, t), q.2) ∈ V ∧ Φ q = Φ ((q.1.1, t), q.2)
  zero_pos : ∀ p : ℝ × ℝ, (p, (0 : Fin d → ℂ)) ∈ V → R < p.2 → Φ (p, 0) = y
  zero_neg : ∀ p : ℝ × ℝ, (p, (0 : Fin d → ℂ)) ∈ V → p.2 < -R → Φ (p, 0) = x
  edge_zero : ∀ t : ℝ, ∀ v ∈ ball (0 : Fin d → ℂ) ρ,
    Φ ((0, t), v) ∈ Tβ ↔ v ∈ realVectors d
  edge_one : ∀ t : ℝ, ∀ v ∈ ball (0 : Fin d → ℂ) ρ,
    Φ ((1, t), v) ∈ Tα ↔ v ∈ realVectors d

variable {P : Type*}

/-- The coefficient of `∂ξ/∂t` in the chart, for a family of paths with parameters. -/
def chartLead (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X)
    (J : P → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) : LeadCoeff d P :=
  fun x z => GLUB.chartA Φ (J z.1) (x, z.2)

/-- The term of order zero in the chart, for a family of paths with parameters. -/
def chartZero (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X)
    (J : P → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) : ZeroCoeff d P :=
  fun x z => GLUB.chartB Φ (J z.1) (x, z.2)

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The disc `u` is the section `ξ` of the chart family: the values of `ξ` stay in a ball of
radius less than `ρ`, and on the strip `u` is their image. -/
def IsSectionOf (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (ρ : ℝ) (ξ : StripSections d p)
    (u : C(closedBall (0 : ℂ) 1, X)) : Prop :=
  (∃ r < ρ, ∀ q, ‖CR.rep ξ q‖ ≤ r) ∧ ∀ q ∈ strip, stripForm u q = Φ (q, CR.rep ξ q)

/-- The disc `u` from `x` to `y` is regular for the path `J`: in some chart family it is a section
at which the linearised equation is onto `L^p`. -/
def IsRegularDisc (p : ℝ≥0∞) [Fact (1 ≤ p)] (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (Tα Tβ : Set X) (x y : X) (u : C(closedBall (0 : ℂ) 1, X)) : Prop :=
  ∃ Φ Ψ V W ρ R, IsDiscChart Tα Tβ x y Φ Ψ V W ρ R ∧
    ∃ ξ : StripSections d p, IsSectionOf Φ ρ ξ u ∧
      IsRegularZero (chartLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => J)
        (chartZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => J) (0, ξ)

end FloerAnalysis.TR
