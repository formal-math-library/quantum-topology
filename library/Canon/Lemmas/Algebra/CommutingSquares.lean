/-
Squares of sums of commuting operators modulo two.
-/
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Algebra.Module.ZMod
import Mathlib.Data.Matrix.Mul

/-!
# Squares of sums of commuting operators modulo two

Modulo two the square of a sum of commuting operators is the sum of their squares.  Operators on the
variables of a function of several variables commute.  So if their sum kills a function, the sum of
their squares does too.

## Main results

* `Finset.sum_mul_sum_of_commute`: **squares of sums** of commuting operators.
* `Matrix.sum_mul_self_update_eq_zero`: operators on the variables of a function.
-/

open Function Finset

variable {κ : Type*}

/-- **Modulo two the square of a sum** of commuting elements is the sum of their squares. -/
theorem Finset.sum_mul_sum_of_commute {R : Type*} [Ring R] [Module (ZMod 2) R] (s : Finset κ)
    {a : κ → R} (h : ∀ j k, Commute (a j) (a k)) :
    (∑ k ∈ s, a k) * ∑ k ∈ s, a k = ∑ k ∈ s, a k * a k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [sum_insert hk, sum_insert hk, add_mul, mul_add, mul_add, ih,
      (Commute.sum_left s a (a k) fun j _ => h j k).eq, ← add_assoc, add_assoc (_ * a k),
      ZModModule.add_self, add_zero]

variable [Fintype κ] [DecidableEq κ] {V : κ → Type*} [∀ k, Fintype (V k)]
  (d : ∀ k, Matrix (V k) (V k) (ZMod 2))

/-- The operator of a matrix on one variable of functions of several variables. -/
private def onVariable (k : κ) : Module.End (ZMod 2) ((∀ k, V k) → ZMod 2) where
  toFun f x := ∑ s, d k s (x k) * f (update x k s)
  map_add' f g := funext fun x => by simp [mul_add, sum_add_distrib]
  map_smul' c f := funext fun x => by simp [mul_sum, mul_left_comm]

/-- **Operators on the variables.**  If the sum of the operators of the matrices `d k` on the
variables kills a function modulo two, then so does the sum of the operators of their squares. -/
theorem Matrix.sum_mul_self_update_eq_zero {f : (∀ k, V k) → ZMod 2}
    (hf : ∀ x, ∑ k, ∑ s, d k s (x k) * f (update x k s) = 0) (x : ∀ k, V k) :
    ∑ k, ∑ s, (d k * d k) s (x k) * f (update x k s) = 0 := by
  have h0 (a : κ → Module.End (ZMod 2) ((∀ k, V k) → ZMod 2)) (x) :
      (∑ k, a k) f x = ∑ k, a k f x := by
    rw [LinearMap.sum_apply, Finset.sum_apply]
  have h1 : (∑ k, onVariable d k) f = 0 := funext fun x => (h0 _ x).trans (hf x)
  have h2 (j k) : Commute (onVariable d j) (onVariable d k) := by
    rcases eq_or_ne j k with rfl | h
    · rfl
    refine LinearMap.ext fun f => funext fun x => ?_
    simp only [Module.End.mul_apply, onVariable, LinearMap.coe_mk, AddHom.coe_mk, mul_sum,
      update_of_ne h, update_of_ne h.symm]
    rw [sum_comm]
    exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => by rw [update_comm h]; ring
  have h3 := congrFun (DFunLike.congr_fun (Finset.sum_mul_sum_of_commute univ h2) f) x
  rw [Module.End.mul_apply, h1, map_zero] at h3
  have h4 (k) : (onVariable d k * onVariable d k) f x =
      ∑ s, (d k * d k) s (x k) * f (update x k s) := by
    simp only [Module.End.mul_apply, onVariable, LinearMap.coe_mk, AddHom.coe_mk, update_self,
      update_idem, Matrix.mul_apply, mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => by ring
  exact (sum_congr rfl fun k _ => (h4 k).symm).trans ((h0 _ x).symm.trans h3.symm)
