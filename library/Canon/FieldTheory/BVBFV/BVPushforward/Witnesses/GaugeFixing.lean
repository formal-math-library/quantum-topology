/-
The data from which fibre BV integrals are made in the tests.
-/
import Canon.FieldTheory.BVBFV.BVPushforward
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.RingTheory.LaurentSeries

/-!
# Gauge fixings, actions and oscillatory integrals

* `IsGaugeFixing b b₀ Φ L`: a symplectic subspace and a Lagrangian subspace of its orthogonal.
* `HasCriticalPoint L Q A`: an action with a simple critical point on the Lagrangian subspace.
* `actionDensity T hA P`: the half-density `T exp (i A / ħ) P`.
* `IsTaylorSeries e g P`: a function on `V` with given partial derivatives along some vectors.
* `oscillatoryIntegral q g ħ`: the integral of a Schwartz function against `exp (i xᵀqx / 2ħ)`.
-/

open BVBFV MeasureTheory
open scoped Matrix SchwartzMap

noncomputable section

namespace Supplements.BVPushforwardSanity

variable {V V₀ : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
  [∀ g, AddCommGroup (V₀ g)] [∀ g, Module ℝ (V₀ g)] {B : GradedSpace.{0}}

/-- The map `Φ` embeds the odd symplectic space `(V₀, b₀)` into `(V, b)`, and `L` is a Lagrangian
subspace of the orthogonal of the image. -/
structure IsGaugeFixing (b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ) (b₀ : ∀ g h, V₀ g →ₗ[ℝ] V₀ h →ₗ[ℝ] ℝ)
    (Φ : ∀ g, V₀ g →ₗ[ℝ] V g) (L : ∀ g, Submodule ℝ (V g)) : Prop where
  total : IsOddSymplectic b
  base : IsOddSymplectic b₀
  form : ∀ g h x y, b g h (Φ g x) (Φ h y) = b₀ g h x y
  lagrangian : IsLagrangianIn b L (orthogonal b fun k => LinearMap.range (Φ k))

/-- The action `A = S₀ + √ħ S₁ + ħ S₂ + ⋯`, with formal functions of degree zero as coefficients,
has a simple critical point at the origin of `L`: there `S₀` has no linear term and the
nondegenerate quadratic term `Q`, and `S₁` has no linear term. -/
structure HasCriticalPoint (L : ∀ g, Submodule ℝ (V g)) (Q : ∀ g h, V g → V h → ℝ)
    (A : List ((GradedSpace.ofDegrees V).prod B).Point → LaurentSeries ℂ) : Prop where
  mem : ∀ n, (fun l => (A l).coeff n) ∈ formalFunctions _ ℂ
  degree : HasDegree 0 A
  nil : A [] = 0
  coeff_neg : ∀ l, ∀ n < 0, (A l).coeff n = 0
  linear : ∀ g, ∀ x ∈ L g, ∀ n < 2, (A [leftPoint B x]).coeff n = 0
  quadratic : ∀ g h, ∀ x ∈ L g, ∀ y ∈ L h, (A [leftPoint B x, leftPoint B y]).coeff 0 = Q g h x y
  nondegenerate : ∀ g, ∀ x ∈ L g, (∀ h, ∀ y ∈ L h, Q g h x y = 0) → x = 0

/-- The half-density `T exp (i A / ħ) P` with a formal `ħ`. -/
def actionDensity (T : GradedBasis V → ℂ)
    {A : List ((GradedSpace.ofDegrees V).prod B).Point → LaurentSeries ℂ} (hA : A [] = 0)
    (P : List ((GradedSpace.ofDegrees V).prod B).Point → LaurentSeries ℂ) (v : GradedBasis V) :
    List ((GradedSpace.ofDegrees V).prod B).Point → LaurentSeries ℂ :=
  T v • mul (exponential ((HahnSeries.single (-2) Complex.I : LaurentSeries ℂ) • A)
    (by simp [hA])) P

/-- In the coordinates of the vectors `e` the formal function `P` is the Taylor series of `g`. -/
def IsTaylorSeries {m : ℕ} (e : Fin m → Σ g, V g) (g : EuclideanSpace ℝ (Fin m) → ℂ)
    (P : List ((GradedSpace.ofDegrees V).prod B).Point → LaurentSeries ℂ) : Prop :=
  (∀ n, (fun l => (P l).coeff n) ∈ formalFunctions _ ℂ) ∧
    ∀ l : List (Fin m), P (l.map fun r => leftPoint B (e r).2) = HahnSeries.C
      (iteratedFDeriv ℝ l.length g 0 fun i => EuclideanSpace.single (l.get i) 1)

/-- The **oscillatory integral** `∫ exp (i xᵀqx / 2ħ) g(x) dx` of a Schwartz function `g`, which
converges absolutely (`integrable_exp_mul`). -/
def oscillatoryIntegral {m : ℕ} (q : Matrix (Fin m) (Fin m) ℝ)
    (g : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) (ħ : ℝ) : ℂ :=
  ∫ x : EuclideanSpace ℝ (Fin m), Complex.exp (Complex.I / (2 * ħ) * (x ⬝ᵥ q *ᵥ x : ℝ)) * g x

/-- The integrand of the oscillatory integral is integrable, as its first factor has modulus one. -/
theorem integrable_exp_mul {m : ℕ} (q : Matrix (Fin m) (Fin m) ℝ)
    (g : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) (ħ : ℝ) :
    Integrable fun x : EuclideanSpace ℝ (Fin m) =>
      Complex.exp (Complex.I / (2 * ħ) * (x ⬝ᵥ q *ᵥ x : ℝ)) * g x := by
  refine g.integrable.bdd_mul (c := 1) (by fun_prop) (.of_forall fun x => ?_)
  rw [show Complex.I / (2 * ħ) * (x ⬝ᵥ q *ᵥ x : ℝ) = (x ⬝ᵥ q *ᵥ x / (2 * ħ) : ℝ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

end Supplements.BVPushforwardSanity
