/-
The affinity of two classes of errors.
-/
import Canon.Lemmas.FerromagneticPoint.Smoothing
import Mathlib.Analysis.Real.Sqrt

/-!
# The affinity of two classes of errors

The observation of a point of `G` cannot tell the class `0` from the class `g` when its laws for the
two classes overlap.  Their affinity measures the overlap: it lies between `0`, when the classes can
always be told apart, and `1`, when the observation says nothing.

## Main definitions

* `ComparisonTheorems.RandomBond.affinity`: the affinity of the classes `0` and `g`.

## Main results

* `ComparisonTheorems.RandomBond.affinity_eq_sum`: the affinity in terms of the likelihood ratio.
-/

open Finset

namespace ComparisonTheorems.RandomBond

variable {A G : Type*} [AddCommGroup A] [AddCommGroup G] [Fintype A] [Fintype G]

/-- The affinity of the classes `0` and `g`, when a point of `G` is observed with an error of law
`ω`: the sum over all observations of the geometric mean of their probabilities for the two
classes. -/
noncomputable def affinity (ω : A → ℝ) (d : G →+ A) (g : A) : ℝ :=
  (∑ t, √(likelihood ω d t * likelihood ω d (t + g))) / Fintype.card G

/-- The affinity is not negative. -/
theorem affinity_nonneg (ω : A → ℝ) (d : G →+ A) (g : A) : 0 ≤ affinity ω d g :=
  div_nonneg (sum_nonneg fun _ _ => Real.sqrt_nonneg _) (Nat.cast_nonneg _)

/-- The affinity is the mean square root of the likelihood ratio. -/
theorem affinity_eq_sum {ω : A → ℝ} (hω : ∀ a, 0 ≤ ω a) (d : G →+ A) (g : A) :
    affinity ω d g = ∑ a, ω a * √(likelihood ω d (a + g) / likelihood ω d a) := by
  rw [sum_mul_eq_sum_likelihood (d := d) ω fun a x => by
    simp only [likelihood_add, add_right_comm a (d x) g], affinity]
  refine congrArg (· / _) (sum_congr rfl fun t _ => ?_)
  have h : 0 ≤ likelihood ω d t := sum_nonneg fun x _ => hω _
  rcases h.eq_or_lt with h₀ | h₀
  · rw [← h₀, zero_mul, zero_mul, Real.sqrt_zero]
  · rw [← Real.sqrt_sq h, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h, pow_two, mul_assoc,
      mul_div_cancel₀ _ h₀.ne']

end ComparisonTheorems.RandomBond
