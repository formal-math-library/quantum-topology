import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Power series whose derivatives at zero lie in a subring

The power series over the complex numbers whose derivatives at zero all lie in a subring `S` are a
ring. It contains the exponential series `e ^ x`, and the inverses of its elements whose constant
term has its inverse in `S`.

## Main definitions

* `ComplementaryLemmas.GeneralizedBernoulli.taylorSubring`: this ring.

## Main results

* `ComplementaryLemmas.GeneralizedBernoulli.inv_mem_taylorSubring`: the inverses.
-/

open Finset PowerSeries

open scoped Nat

namespace ComplementaryLemmas.GeneralizedBernoulli

variable {S : Subring ℂ} {f g : ℂ⟦X⟧}

/-- A factorial times a product, with the factorials of two summands given to the factors. -/
theorem factorial_mul_mul {n : ℕ} {x : ℕ × ℕ} (hx : x ∈ antidiagonal n) (a b : ℂ) :
    (n ! : ℂ) * (a * b) = (n.choose x.2 : ℂ) * ((x.1 ! * a) * (x.2 ! * b)) := by
  rw [← mem_antidiagonal.1 hx, ← Nat.add_choose_mul_factorial_mul_factorial]
  push_cast
  ring

/-- The power series whose derivatives at zero all lie in a subring. -/
def taylorSubring (S : Subring ℂ) : Subring ℂ⟦X⟧ where
  carrier := {f | ∀ n, (n ! : ℂ) * coeff n f ∈ S}
  mul_mem' {f g} hf hg n := by
    rw [coeff_mul, mul_sum]
    refine sum_mem fun x hx => ?_
    rw [factorial_mul_mul hx]
    exact mul_mem (natCast_mem S _) (mul_mem (hf _) (hg _))
  one_mem' n := by
    rw [coeff_one]
    split_ifs with h
    · exact mul_mem (natCast_mem S _) (one_mem S)
    · rw [mul_zero]
      exact zero_mem S
  add_mem' {f g} hf hg n := by
    rw [map_add, mul_add]
    exact add_mem (hf n) (hg n)
  zero_mem' n := by
    rw [map_zero, mul_zero]
    exact zero_mem S
  neg_mem' {f} hf n := by
    rw [map_neg, mul_neg]
    exact neg_mem (hf n)

/-- The exponential series has integral derivatives. -/
theorem exp_mem_taylorSubring (S : Subring ℂ) : exp ℂ ∈ taylorSubring S := fun n => by
  rw [coeff_exp, one_div, map_inv₀, map_natCast,
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 n.factorial_ne_zero)]
  exact one_mem S

/-- The constants in a subring are power series with derivatives in the subring. -/
theorem C_mem_taylorSubring {a : ℂ} (ha : a ∈ S) : C a ∈ taylorSubring S := fun n => by
  rw [coeff_C]
  split_ifs with h
  · exact mul_mem (natCast_mem S _) ha
  · rw [mul_zero]
    exact zero_mem S

/-- The inverse of a power series with derivatives in a subring is again one, if the inverse of its
constant term lies in the subring. -/
theorem inv_mem_taylorSubring (hf : f ∈ taylorSubring S) (h : (constantCoeff f)⁻¹ ∈ S) :
    f⁻¹ ∈ taylorSubring S := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [coeff_inv]
    split_ifs with hn
    · exact mul_mem (natCast_mem S _) h
    · rw [mul_left_comm, neg_mul, mul_sum]
      refine neg_mem (mul_mem h (sum_mem fun x hx => ?_))
      split_ifs with hx'
      · rw [factorial_mul_mul hx]
        exact mul_mem (natCast_mem S _) (mul_mem (hf _) (ih _ hx'))
      · rw [mul_zero]
        exact zero_mem S

end ComplementaryLemmas.GeneralizedBernoulli
