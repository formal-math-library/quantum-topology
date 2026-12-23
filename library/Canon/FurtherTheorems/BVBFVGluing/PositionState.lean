/-
Quantum mechanics on an interval with the positions given at both ends.
-/
import Canon.FurtherTheorems.BVBFVGluing.Mechanics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Quantum mechanics between two positions

If `q` is given at both ends of the interval, there are residual fields: `a = z v` for a one-form
`v` of integral one, and the constant `b = z⁺`.  The choice of `v` is the gauge fixing.  The state
is a function of the two positions and of `z⁺`.

## Main definitions

* `FurtherTheorems.BVBFVGluing.endVertices`: the contractions of the Hamiltonian at given times.
* `FurtherTheorems.BVBFVGluing.timeIntegral`: the integral over the times.
* `FurtherTheorems.BVBFVGluing.positionState`: the state.
-/

open MeasureTheory MvPolynomial

noncomputable section

namespace FurtherTheorems.BVBFVGluing

open BVBFV

variable {κ : Type} [Fintype κ]

variable (κ) in
/-- The state `exp ((i/ħ) ∑ z⁺ᵢ (q₂ⁱ - q₁ⁱ))` of the free theory.  The variables `(0, i)`, `(1, i)`
and `(2, i)` are `q₁ⁱ`, `q₂ⁱ` and `z⁺ᵢ`.

See more: cmr-perturbative-quantum-gauge p.66 -/
def positionPhase : MvPowerSeries (Fin 3 × κ) (LaurentPolynomial ℂ) :=
  (PowerSeries.exp (LaurentPolynomial ℂ)).subst (hbarMonomial Complex.I (-1) •
    ∑ i, (MvPowerSeries.X (2, i) * (MvPowerSeries.X (1, i) - MvPowerSeries.X (0, i)) :
      MvPowerSeries (Fin 3 × κ) (LaurentPolynomial ℂ)))

/-- The contraction `iħ ∑ η (s_l, s_m) ∂/∂Qⁱ(s_l) ∂/∂Pᵢ(s_m)` of the fields at the times
`s₀ < ⋯ < s_(k-1)` with the propagator `η (s, t) = Θ (s - t) - ∫_{t₁}^s v`.  The variable `l` is
`∫_{t₁}^{s_l} v`, and the others are the `Qⁱ(s_l)` and `Pᵢ(s_l)`.

See more: cmr-perturbative-quantum-gauge p.66
Convention: at equal times the step is zero, so that a short loop carries `-∫ v`, as on p.51. -/
def fieldContraction {k : ℕ}
    (f : MvPolynomial (Fin k ⊕ Fin k × (κ ⊕ κ)) (LaurentPolynomial ℂ)) :
    MvPolynomial (Fin k ⊕ Fin k × (κ ⊕ κ)) (LaurentPolynomial ℂ) :=
  ∑ l, ∑ m, ∑ i, ((if m < l then 1 else 0) - X (Sum.inl l)) * (hbarMonomial Complex.I 1 •
    pderiv (Sum.inr (l, Sum.inl i)) (pderiv (Sum.inr (m, Sum.inr i)) f))

/-- The values of the fields in the state: `Qⁱ(s_l) = q₁ⁱ + (q₂ⁱ - q₁ⁱ) ∫_{t₁}^{s_l} v` and
`Pᵢ(s_l) = z⁺ᵢ`.

See more: cmr-perturbative-quantum-gauge p.66 -/
def fieldValue {k : ℕ} :
    Fin k ⊕ Fin k × (κ ⊕ κ) → MvPolynomial (Fin k ⊕ Fin 3 × κ) (LaurentPolynomial ℂ)
  | Sum.inl l => X (Sum.inl l)
  | Sum.inr (l, Sum.inl i) => X (Sum.inr (0, i)) +
      X (Sum.inl l) * (X (Sum.inr (1, i)) - X (Sum.inr (0, i)))
  | Sum.inr (_, Sum.inr i) => X (Sum.inr (2, i))

/-- The expectation value of the product of the Hamiltonians at `k` times, without the phase: the
exponential of the contraction acts on the product, by Wick's rule. -/
def endVertices (H : MvPolynomial (κ ⊕ κ) ℂ) (k : ℕ) :
    MvPolynomial (Fin k ⊕ Fin 3 × κ) (LaurentPolynomial ℂ) :=
  let F : MvPolynomial (Fin k ⊕ Fin k × (κ ⊕ κ)) (LaurentPolynomial ℂ) :=
    ∏ l, rename (fun x => Sum.inr (l, x)) (H.map LaurentPolynomial.C)
  aeval fieldValue (∑ j ∈ Finset.range (F.totalDegree + 1),
    hbarMonomial ((j.factorial : ℂ)⁻¹) 0 • fieldContraction^[j] F)

/-- The integral over the times `t₁ < s₀ < ⋯ < s_(k-1) < t₂` of a polynomial in the numbers
`∫_{t₁}^{s_l} v`, the variables `l`, with other variables as parameters. -/
def timeIntegral {σ : Type} (v : ℝ → ℝ) (t₁ t₂ : ℝ) (k : ℕ) :
    MvPolynomial (Fin k ⊕ σ) (LaurentPolynomial ℂ) →ₗ[LaurentPolynomial ℂ]
      MvPolynomial σ (LaurentPolynomial ℂ) :=
  (basisMonomials (Fin k ⊕ σ) (LaurentPolynomial ℂ)).constr (LaurentPolynomial ℂ) fun a =>
    monomial (Finsupp.sumFinsuppEquivProdFinsupp a).2 (hbarMonomial
      ((∫ s in {s : Fin k → ℝ | StrictMono s ∧ ∀ j, s j ∈ Set.Ioo t₁ t₂},
        ∏ l, (∫ u in t₁..s l, v u) ^ (Finsupp.sumFinsuppEquivProdFinsupp a).1 l : ℝ) : ℂ) 0)

/-- The **state of quantum mechanics between two positions**, with the Hamiltonian `H` on the
interval `[t₁, t₂]`, for the gauge fixing given by the one-form `v dt` of integral one.  It is a
function of `q₁`, `q₂` and the residual field `z⁺`.

See more: cmr-perturbative-quantum-gauge p.66
Convention: a formal variable counts the vertices, as in `mechanicsState`. -/
def positionState (H : MvPolynomial (κ ⊕ κ) ℂ) (v : ℝ → ℝ) (t₁ t₂ : ℝ) :
    MvPowerSeries (Fin 3 × κ) StateRing :=
  fun a => PowerSeries.mk fun k => MvPowerSeries.coeff a (positionPhase κ *
    toMvPowerSeries (hbarMonomial (Complex.I ^ k) (-k) • timeIntegral v t₁ t₂ k (endVertices H k)))

/-- The function `φ` is at each order a polynomial times the phase, as the states are. -/
def IsPositionFunction (φ : MvPowerSeries (Fin 3 × κ) StateRing) : Prop :=
  ∀ k, ∃ g : MvPolynomial (Fin 3 × κ) (LaurentPolynomial ℂ), ∀ a,
    PowerSeries.coeff k (MvPowerSeries.coeff a φ) =
      MvPowerSeries.coeff a (positionPhase κ * toMvPowerSeries g)

end FurtherTheorems.BVBFVGluing
