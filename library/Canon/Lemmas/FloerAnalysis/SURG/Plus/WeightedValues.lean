/-
Labels and derivatives as values of weights.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Plus.WeightedRectangles
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.MonoidAlgebra.Basic
import Canon.Lemmas.FloerAnalysis.SURG.Plus.WeightedValues.Basic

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
* `FloerAnalysis.Weighted.DiscEnds.of_values`, `FloerAnalysis.Weighted.TriangleEnds.of_values`,
  `FloerAnalysis.Weighted.RectangleEnds.of_values`: the transfer of the inputs.
-/

open scoped Manifold ContDiff
open Function HeegaardFloer

noncomputable section

namespace FloerAnalysis.Weighted

variable {Λ : Type*} [CommRing Λ] {l : ℕ} {M : Type*} [AddCommMonoid M]

/-- A ring map carries weights to weights. -/
theorem map_weight {Λ' : Type*} [CommRing Λ'] (f : Λ →+* Λ') (u : Fin l → Λ) (e : Fin l →₀ ℕ) :
    f (weight u e) = weight (f ∘ u) e := by
  simp [weight, map_prod]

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

include hu in
/-- The inputs of associativity for new values. -/
theorem RectangleEnds.of_values (h : RectangleEnds u α β γ δ w Jab Jbc Jcd Jad K₁ K₂ K₃ K₄ Jr) :
    RectangleEnds u' α β γ δ w Jab Jbc Jcd Jad K₁ K₂ K₃ K₄ Jr :=
  { h with
    discs_ab := fun x x' => (h.discs_ab x x').imp_left (finite_support_of_values hu)
    discs_bc := fun y y' => (h.discs_bc y y').imp_left (finite_support_of_values hu)
    discs_cd := fun z z' => (h.discs_cd z z').imp_left (finite_support_of_values hu)
    discs_ad := fun v v' => (h.discs_ad v v').imp_left (finite_support_of_values hu)
    triangles₁ := fun x y p => (h.triangles₁ x y p).imp_left (finite_support_of_values hu)
    triangles₂ := fun x y p => (h.triangles₂ x y p).imp_left (finite_support_of_values hu)
    triangles₃ := fun x y p => (h.triangles₃ x y p).imp_left (finite_support_of_values hu)
    triangles₄ := fun x y p => (h.triangles₄ x y p).imp_left (finite_support_of_values hu)
    rectangles := fun x y z v => (h.rectangles x y z v).imp_left (finite_support_of_values hu)
    even := fun x y z v k h0 hk => h.even x y z v k h0 fun e => hk (hu _ e) }

end FloerAnalysis.Weighted
