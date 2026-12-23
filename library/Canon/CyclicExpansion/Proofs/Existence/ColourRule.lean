import Canon.Other.Proofs.Skein.Curves
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Coloured curves on a surface and the rules of their values

Disjoint simple closed curves cut a surface into regions. A colouring gives an integer to every
region, two regions on the two sides of a curve having neighbouring integers. In the product of the
surface with the circle such a configuration stands for the curves in one slice beside circle
fibres coloured by idempotents of the colours, and its value obeys three local rules: it vanishes
at a colour divisible by the level, a circle round a free disc is a ratio of quantum dimensions,
and two strands beside a strip may be replaced by two turns.

## Main definitions

* `Canon.CurveSystem`: finitely many disjoint simple closed curves.
* `Canon.CurveSystem.IsColouring`: the colourings.
* `Canon.CurveSystem.regions`: the regions.
* `Canon.quantumDim`: the quantum dimension of a colour, the number `1` being the trivial one.
* `Canon.IsColourRule`: the rules.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]

variable (X) in
/-- Finitely many disjoint simple closed curves, which may bound discs. -/
structure CurveSystem where
  /-- The number of curves. -/
  numCurves : ℕ
  /-- The curves. -/
  curve : Fin numCurves → SimpleClosedCurve (𝓡 2) X
  disjoint : Pairwise fun i j => Disjoint (curve i).range (curve j).range

namespace CurveSystem

/-- The points of the curves. -/
def support (C : CurveSystem X) : Set X := ⋃ i, (C.curve i).range

/-- The regions: the components of the complement of the curves. -/
def regions (C : CurveSystem X) : Set (Set X) :=
  connectedComponentIn C.supportᶜ '' C.supportᶜ

/-- The number of curves next to a set. -/
def degree (C : CurveSystem X) (V : Set X) : ℕ :=
  {i | ((C.curve i).range ∩ closure V).Nonempty}.ncard

/-- An integer for every point off the curves, locally constant there, which takes two
neighbouring values next to every point of the curves. -/
structure IsColouring (C : CurveSystem X) (σ : X → ℤ) : Prop where
  eventually_eq : ∀ x ∉ C.support, ∀ᶠ y in 𝓝 x, σ y = σ x
  exists_step : ∀ x ∈ C.support, ∃ a : ℤ,
    (∀ᶠ y in 𝓝[C.supportᶜ] x, σ y = a ∨ σ y = a + 1) ∧
      (∃ᶠ y in 𝓝[C.supportᶜ] x, σ y = a) ∧ ∃ᶠ y in 𝓝[C.supportᶜ] x, σ y = a + 1

end CurveSystem

/-- The quantum dimension of the colour `s`, the colour `1` being the trivial one. -/
def quantumDim (A : ℂˣ) (s : ℤ) : ℂ :=
  (Polynomial.Chebyshev.S ℂ (s - 1)).eval (-((A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2))

/-- The height profile of two turns: `1` for `|y| ≥ 1/√2`, negative for `|y| < 1/2`. -/
def saddleProfile (y : ℝ) : ℝ := 2 * Real.smoothTransition (2 * y ^ 2) - 1

/-- Two vertical strands in the plane, at the abscissae `±1/2`. -/
def strandPair : Set (ℝ × ℝ) := {p | 4 * p.1 ^ 2 = 1}

/-- The two turns that replace the strands, equal to them for `|y| ≥ 1/√2`. -/
def turnPair : Set (ℝ × ℝ) := {p | 4 * p.1 ^ 2 = saddleProfile p.2}

/-- The rules for the values of coloured curve systems at the level `r`. -/
structure IsColourRule (A : ℂˣ) (r : ℕ) (val : CurveSystem X → (X → ℤ) → ℂ) : Prop where
  congr : ∀ C C' σ σ', C.support = C'.support → EqOn σ σ' C.supportᶜ → val C σ = val C' σ'
  vanish : ∀ C σ, C.IsColouring σ → ∀ x ∉ C.support, (r : ℤ) ∣ σ x → val C σ = 0
  circle : ∀ (C C' : CurveSystem X) (σ σ' : X → ℤ) (f : ℂ → X),
    ContinuousOn f (Metric.closedBall 0 1) → InjOn f (Metric.closedBall 0 1) →
    C.IsColouring σ → C'.IsColouring σ' →
    C.support = C'.support ∪ f '' Metric.sphere 0 1 →
    Disjoint C'.support (f '' Metric.closedBall 0 1) →
    EqOn σ σ' (C.support ∪ f '' Metric.closedBall 0 1)ᶜ →
    quantumDim A (σ' (f 0)) * val C σ = quantumDim A (σ (f 0)) * val C' σ'
  saddle : ∀ (C C' : CurveSystem X) (σ σ' : X → ℤ) (w : ℝ × ℝ → X),
    IsOpenEmbedding w → ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ w →
    (∀ p, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) w p)) →
    C.IsColouring σ → C'.IsColouring σ' →
    w ⁻¹' C.support = strandPair → w ⁻¹' C'.support = turnPair →
    C.support \ range w = C'.support \ range w →
    EqOn σ σ' (C.support ∪ w '' (Icc (-1) 1 ×ˢ Icc (-1) 1))ᶜ →
    σ (w (-1, 0)) = σ' (w (0, 0)) → σ (w (1, 0)) = σ' (w (0, 0)) →
    quantumDim A (σ (w (0, 0))) * val C σ = quantumDim A (σ' (w (0, 0))) * val C' σ'

end Canon

end
