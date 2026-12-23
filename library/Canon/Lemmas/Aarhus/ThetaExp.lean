/-
The exponentials of multiples of the theta graph.
-/
import Canon.Aarhus.LensPairing
import Canon.Lemmas.RingTheory.GradedCompletionLogExp

/-!
# The series `exp (c θ)`

## Main results

* `Aarhus.thetaExp_add`: `exp ((a + b) θ) = exp (a θ) exp (b θ)`.
* `Aarhus.thetaExp_sum`, `Aarhus.thetaExp_pow`: the sums and the multiples.
* `Aarhus.isUnit_thetaExp`: the series is a unit.
-/

noncomputable section

namespace Aarhus

open Jacobi GradedCompletion

/-- The exponential of zero times `θ` is one. -/
theorem thetaExp_zero : thetaExp 0 = 1 := by
  refine GradedCompletion.ext fun d => ?_
  rw [thetaExp, component_exp_ofHomogeneous_one, component_one]
  rcases d with - | d <;> simp

/-- The exponential of a sum is the product of the exponentials. -/
theorem thetaExp_add (a b : ℂ) : thetaExp (a + b) = thetaExp a * thetaExp b := by
  have h0 : ∀ x : Space.degreePart ℂ 1,
      component (Space.degreePart ℂ) 0 (ofHomogeneous _ 1 x) = 0 := fun x => by
    rw [component_ofHomogeneous, if_neg (by norm_num)]
  rw [thetaExp, thetaExp, thetaExp, ← exp_add (h0 _) (h0 _) (Commute.all _ _)]
  congr 1
  refine GradedCompletion.ext fun d => ?_
  rw [map_add, component_ofHomogeneous, component_ofHomogeneous, component_ofHomogeneous]
  split_ifs with hd
  · exact add_smul a b _
  · rw [add_zero]

/-- The exponential of a finite sum is the product of the exponentials. -/
theorem thetaExp_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    thetaExp (∑ i ∈ s, f i) = ∏ i ∈ s, thetaExp (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using thetaExp_zero
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, thetaExp_add, ih]

/-- The exponential of a natural multiple is the power of the exponential. -/
theorem thetaExp_pow (c : ℂ) (n : ℕ) : thetaExp c ^ n = thetaExp (n * c) := by
  induction n with
  | zero => simp [thetaExp_zero]
  | succ n ih => rw [pow_succ, ih, ← thetaExp_add]; push_cast; ring_nf

/-- The exponential of a multiple of `θ` is a unit. -/
theorem isUnit_thetaExp (c : ℂ) : IsUnit (thetaExp c) :=
  .of_mul_eq_one (thetaExp (-c)) (by rw [← thetaExp_add, add_neg_cancel, thetaExp_zero])

/-- The inverse of the exponential has the opposite exponent. -/
theorem inverse_thetaExp (c : ℂ) : Ring.inverse (thetaExp c) = thetaExp (-c) := by
  rw [← mul_one (Ring.inverse (thetaExp c)), ← thetaExp_zero, ← add_neg_cancel c, thetaExp_add,
    Ring.inverse_mul_cancel_left _ _ (isUnit_thetaExp c)]

end Aarhus

end
