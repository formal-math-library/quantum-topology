/-
A commutative ring of characteristic three in which minus one is a square.
-/
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Field.ZMod

/-!
# A ring with `3 = 0` and a square root of `-1`

In the integers modulo `3` the element `-1` is not a square.  Adjoining a root of the polynomial
`X ^ 2 + 1` gives the field with nine elements, in which `3 = 0` and the adjoined root is a unit
whose square is `-1`.  This shows that the hypotheses `3 = 0` and `v ^ 2 = -1` on a unit `v` of a
commutative ring can be satisfied in a ring that is not the zero ring.
-/

open Polynomial

/-- There is a commutative ring, not the zero ring, in which `3 = 0` and `-1` is the square of a
unit: the integers modulo `3` with a root of `X ^ 2 + 1` adjoined. -/
theorem exists_unit_sq_eq_neg_one_of_three_eq_zero :
    ∃ (R : Type) (_ : CommRing R) (_ : Nontrivial R) (v : Rˣ),
      (3 : R) = 0 ∧ ((v ^ 2 : Rˣ) : R) = -1 := by
  let f : (ZMod 3)[X] := X ^ 2 + C 1
  have hdeg : f.degree ≠ 0 := by
    rw [degree_X_pow_add_C (by norm_num) (1 : ZMod 3)]
    decide
  have hroot : AdjoinRoot.root f ^ 2 = -1 := by
    have h := AdjoinRoot.mk_self (f := f)
    rw [map_add, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, map_one] at h
    exact eq_neg_of_add_eq_zero_left h
  have hunit : AdjoinRoot.root f * -AdjoinRoot.root f = 1 := by
    rw [mul_neg, ← sq, hroot, neg_neg]
  refine ⟨AdjoinRoot f, inferInstance, AdjoinRoot.nontrivial f hdeg,
    Units.mkOfMulEqOne _ _ hunit, ?_, ?_⟩
  · have h : (3 : ZMod 3) = 0 := by decide
    have h' := congrArg (AdjoinRoot.of f) h
    rwa [map_ofNat, map_zero] at h'
  · rw [Units.val_pow_eq_pow_val]
    exact hroot
