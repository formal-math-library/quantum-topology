/-
First-order quantum mechanics on an interval: perturbative states and their pairing.
-/
import Canon.FieldTheory.BVBFV.FeynmanState
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# First-order quantum mechanics

Mechanics with the action `∫ (∑ pᵢ dqⁱ + H (q, p) dt)` is a BF-like theory in dimension one, both of
whose fields have degree zero.  Its states on an interval, with `q` given at the start and `p` at
the end, are formal functions of `q` and `p`.  There are no residual fields, the propagator is the
step function, and the boundary operator is zero.

## Main definitions

* `FurtherTheorems.BVBFVGluing.starProduct`: the star product of polynomials in `q` and `p`.
* `FurtherTheorems.BVBFVGluing.mechanicsState`: the state on an interval.
* `FurtherTheorems.BVBFVGluing.IsMechanicsPairing`: the pairing of states at a common end.
-/

open MeasureTheory

noncomputable section

namespace FurtherTheorems.BVBFVGluing

open BVBFV

variable {κ : Type} [Fintype κ]

/-- The **star product** `f ⋆ g = f exp (∑ i ħ ∂/∂qⁱ ∂/∂pᵢ) g` of polynomials in `q` and `p`: the
derivatives by `q` act on `f`, those by `p` on `g`.  It is the product of the operators with the
symbols `f` and `g`, where `p` stands to the left of `q`.

See more: cmr-perturbative-quantum-gauge p.66 -/
def starProduct (f g : MvPolynomial (κ ⊕ κ) (LaurentPolynomial ℂ)) :
    MvPolynomial (κ ⊕ κ) (LaurentPolynomial ℂ) :=
  ∑ m ∈ Finset.range (f.totalDegree + 1), hbarMonomial (Complex.I ^ m / m.factorial) m •
    LinearMap.mul' (LaurentPolynomial ℂ) _
      (((∑ i, TensorProduct.map (MvPolynomial.pderiv (Sum.inl i)).toLinearMap
        (MvPolynomial.pderiv (Sum.inr i)).toLinearMap) ^ m) (f ⊗ₜ g))

variable (κ) in
/-- The exponential `exp (-(i/ħ) ∑ pᵢ qⁱ)`. -/
def phaseFactor : MvPowerSeries (κ ⊕ κ) (LaurentPolynomial ℂ) :=
  (PowerSeries.exp (LaurentPolynomial ℂ)).subst (hbarMonomial (-Complex.I) (-1) •
    ∑ i, (MvPowerSeries.X (Sum.inr i) * MvPowerSeries.X (Sum.inl i) :
      MvPowerSeries (κ ⊕ κ) (LaurentPolynomial ℂ)))

/-- The **state of quantum mechanics** with the Hamiltonian `H` on the interval `[t₁, t₂]`, as a
function of `q` at `t₁` and of `p` at `t₂`.  It is `exp (-(i/ħ) ∑ pᵢ qⁱ)` times the sum over `k` of
`(i/ħ) ^ k` times the integral of `H ⋆ ⋯ ⋆ H` over the configurations `t₁ < s₁ < ⋯ < s_k < t₂`.

See more: cmr-perturbative-quantum-gauge p.66
Convention: a formal variable counts the vertices, as in `BVBFV.feynmanState`. -/
def mechanicsState (H : MvPolynomial (κ ⊕ κ) ℂ) (t₁ t₂ : ℝ) : MvPowerSeries (κ ⊕ κ) StateRing :=
  fun a => PowerSeries.mk fun k =>
    hbarMonomial (Complex.I ^ k * (volume.real
      {s : Fin k → ℝ | StrictMono s ∧ ∀ j, s j ∈ Set.Ioo t₁ t₂} : ℂ)) (-k) *
      MvPowerSeries.coeff a (phaseFactor κ *
        MvPolynomial.toMvPowerSeries ((starProduct (H.map LaurentPolynomial.C))^[k] 1))

/-- The series `ψ` is the **pairing of the states** `ψ₁` of `[t₁, t₂]` and `ψ₂` of `[t₂, t₃]`: their
product is integrated over `p` and `q` at `t₂` with the weight `exp ((i/ħ) ∑ pᵢ qⁱ)`.  By Wick's
rule this keeps the products of a monomial in `p` with the same one in `q`, with the factor
`(i ħ) ^ m m!` for `p ^ m q ^ m`.

See more: cmr-perturbative-quantum-gauge p.43 -/
def IsMechanicsPairing (ψ₁ ψ₂ ψ : MvPowerSeries (κ ⊕ κ) StateRing) : Prop :=
  ∀ (a b : κ →₀ ℕ) (k : ℕ),
    let term := fun m : κ →₀ ℕ => hbarMonomial (∏ i, Complex.I ^ m i * (m i).factorial) m.degree *
      PowerSeries.coeff k (MvPowerSeries.coeff (Finsupp.sumElim a m) ψ₁ *
        MvPowerSeries.coeff (Finsupp.sumElim m b) ψ₂)
    (Function.support term).Finite ∧
      PowerSeries.coeff k (MvPowerSeries.coeff (Finsupp.sumElim a b) ψ) = ∑ᶠ m, term m

end FurtherTheorems.BVBFVGluing

end
