/-
Labels and derivatives as values of weights.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Plus.WeightedSums
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# Labelled and derived weights

The identities of weighted sums hold for new values as soon as they hold for values whose weights
vanish only where the new ones do.  Values in a monoid algebra attach a label to every weight,
the sum of the steps of the points counted with multiplicities; values in the dual numbers attach
its derivative along a functional of the points.  So the analytic input is needed for the values
at the basepoints alone.

## Main definitions

* `FloerAnalysis.Weighted.labelledValue`, `FloerAnalysis.Weighted.derivedValue`: the new values.
* `FloerAnalysis.Weighted.derivedWeight`: the derivative of a weight.

## Main results

* `FloerAnalysis.Weighted.weight_labelledValue`, `FloerAnalysis.Weighted.weight_derivedValue`:
  their weights.
* `FloerAnalysis.Weighted.DiscEnds.of_values`, `FloerAnalysis.Weighted.TriangleEnds.of_values`: the
  transfer of the inputs.
-/

open scoped Manifold ContDiff
open Function HeegaardFloer

noncomputable section

namespace FloerAnalysis.Weighted

variable {Λ : Type*} [CommRing Λ] {l : ℕ} {M : Type*} [AddCommMonoid M]

/-- The values that also record the step `m i` of the point `i`. -/
def labelledValue (u : Fin l → Λ) (m : Fin l → M) (i : Fin l) : AddMonoidAlgebra Λ M :=
  AddMonoidAlgebra.single (m i) (u i)

/-- **A labelled weight** is the weight at the sum of the steps. -/
theorem weight_labelledValue (u : Fin l → Λ) (m : Fin l → M) (e : Fin l →₀ ℕ) :
    weight (labelledValue u m) e = AddMonoidAlgebra.single (∑ i, e i • m i) (weight u e) := by
  classical
  simp only [weight, labelledValue]
  induction (Finset.univ : Finset (Fin l)) using Finset.induction_on with
  | empty => simp [AddMonoidAlgebra.one_def]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, ih, AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single,
      Finset.sum_insert hi, Finset.prod_insert hi]

/-- The derivative of a weight along the functional with the values `a` at the points. -/
def derivedWeight (u a : Fin l → Λ) (e : Fin l →₀ ℕ) : Λ :=
  weight u e * ∑ i, e i • a i

/-- The values that also record the derivative along `a`. -/
def derivedValue (u a : Fin l → Λ) (i : Fin l) : DualNumber Λ :=
  TrivSqZeroExt.inl (u i) + TrivSqZeroExt.inr (u i * a i)

/-- The powers of a derived value. -/
theorem derivedValue_pow (u a : Fin l → Λ) (i : Fin l) (n : ℕ) :
    derivedValue u a i ^ n =
      TrivSqZeroExt.inl (u i ^ n) + TrivSqZeroExt.inr (u i ^ n * (n • a i)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih]
    ext
    · simp [derivedValue, pow_succ]
    · simp [derivedValue, pow_succ, add_smul]
      ring

/-- **A derived weight** is the weight with its derivative. -/
theorem weight_derivedValue (u a : Fin l → Λ) (e : Fin l →₀ ℕ) :
    weight (derivedValue u a) e =
      TrivSqZeroExt.inl (weight u e) + TrivSqZeroExt.inr (derivedWeight u a e) := by
  classical
  simp only [weight, derivedWeight]
  induction (Finset.univ : Finset (Fin l)) using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, ih, derivedValue_pow, Finset.sum_insert hi, Finset.prod_insert hi]
    ext
    · simp
    · simp
      ring

/-- A derived weight vanishes with the weight. -/
theorem weight_derivedValue_eq_zero (u a : Fin l → Λ) {e : Fin l →₀ ℕ} (h : weight u e = 0) :
    weight (derivedValue u a) e = 0 := by
  simp [weight_derivedValue, derivedWeight, h]

/-- A labelled weight vanishes with the weight. -/
theorem weight_labelledValue_eq_zero (u : Fin l → Λ) (m : Fin l → M) {e : Fin l →₀ ℕ}
    (h : weight u e = 0) : weight (labelledValue u m) e = 0 := by
  simp [weight_labelledValue, h]

variable {Λ' : Type*} [CommRing Λ'] {u : Fin l → Λ} {u' : Fin l → Λ'}
  {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ}
  {α β γ δ : Fin d → Circle → S} {w : Fin l → S}
  {J Jab Jbc Jcd Jac Jad : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {K K₁ K₂ K₃ K₄ : ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {Jr : ℝ × ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  (hu : ∀ e, weight u e = 0 → weight u' e = 0)

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
include hu in
/-- Fewer weights are non-zero for the new values. -/
theorem finite_support_of_values {T : Type*} {g : T → Fin l →₀ ℕ}
    (h : (support fun t => weight u (g t)).Finite) : (support fun t => weight u' (g t)).Finite :=
  h.subset fun _ ht h0 => ht (hu _ h0)

include hu in
/-- The inputs of the square of the disc sums for new values. -/
theorem DiscEnds.of_values (h : DiscEnds u α β w J) : DiscEnds u' α β w J :=
  { h with
    finite := fun x y => finite_support_of_values hu (h.finite x y)
    even := fun x z χ h2 hχ => h.even x z χ h2 fun h0 => hχ (hu _ h0)
    parity := fun x hx => h.parity x fun h0 => hx (hu _ h0) }

include hu in
/-- The inputs of the chain map identity for new values. -/
theorem TriangleEnds.of_values (h : TriangleEnds u α β γ w Jab Jbc Jac K) :
    TriangleEnds u' α β γ w Jab Jbc Jac K :=
  { h with
    finite_ab := fun x x' => finite_support_of_values hu (h.finite_ab x x')
    finite_bc := fun y y' => finite_support_of_values hu (h.finite_bc y y')
    finite_ac := fun v v' => finite_support_of_values hu (h.finite_ac v v')
    finite := fun x y v => finite_support_of_values hu (h.finite x y v)
    even := fun x y v ψ h1 hψ => h.even x y v ψ h1 fun h0 => hψ (hu _ h0) }

end FloerAnalysis.Weighted
