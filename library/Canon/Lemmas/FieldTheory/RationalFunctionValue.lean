/-
The arithmetic of values of rational functions in several variables.
-/
import Canon.FieldTheory.RationalFunctionValue
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.Prod
import Mathlib.Tactic.LinearCombination

/-!
# The arithmetic of values of rational functions

The rational functions that are regular at a point form a ring and their values depend
homomorphically on them: the pairs of a regular function and its value are a subring of the
product, the graph of a homomorphism.

## Main results

* `MvPolynomial.IsRationalValue.unique`: a value is unique.
* `MvPolynomial.valuePairs`: the subring of pairs.
* `MvPolynomial.IsRationalValue.inv`, `MvPolynomial.IsRationalValue.zpow`: inverses and powers,
  for a value other than zero.
-/

namespace MvPolynomial

variable {σ k L : Type*} [Field k] [Field L] [Algebra k L] {p : σ → L}
  {x y : FractionRing (MvPolynomial σ k)} {z w : L}

variable (p) in
/-- A polynomial is regular everywhere. -/
theorem isRationalValue_algebraMap (A : MvPolynomial σ k) :
    IsRationalValue p (algebraMap _ (FractionRing (MvPolynomial σ k)) A) (aeval p A) :=
  ⟨A, 1, by simp, by simp, by simp⟩

variable (p) in
/-- A constant has itself as its value. -/
theorem isRationalValue_C (c : k) :
    IsRationalValue p (algebraMap _ (FractionRing (MvPolynomial σ k)) (C c : MvPolynomial σ k)) (algebraMap k L c) := by
  simpa using isRationalValue_algebraMap p (C c)

variable (p) in
/-- A variable has the coordinate as its value. -/
theorem isRationalValue_X (i : σ) :
    IsRationalValue p (algebraMap _ (FractionRing (MvPolynomial σ k)) (X i : MvPolynomial σ k)) (p i) := by
  simpa using isRationalValue_algebraMap p (X i)

variable (p) in
/-- The value of `0`. -/
theorem isRationalValue_zero :
    IsRationalValue p (0 : FractionRing (MvPolynomial σ k)) (0 : L) :=
  ⟨0, 1, by simp, by simp, by simp⟩

variable (p) in
/-- The value of `1`. -/
theorem isRationalValue_one :
    IsRationalValue p (1 : FractionRing (MvPolynomial σ k)) (1 : L) :=
  ⟨1, 1, by simp, by simp, by simp⟩

namespace IsRationalValue

/-- A rational function has at most one value at a point. -/
theorem unique {z' : L} (h : IsRationalValue p x z) (h' : IsRationalValue p x z') : z = z' := by
  obtain ⟨A, B, hB, hx, hz⟩ := h
  obtain ⟨A', B', hB', hx', hz'⟩ := h'
  have e : A * B' = A' * B := IsFractionRing.injective (MvPolynomial σ k)
    (FractionRing (MvPolynomial σ k)) (by rw [map_mul, map_mul, ← hx, ← hx']; ring)
  have e' := congrArg (aeval p) e
  simp only [map_mul, ← hz, ← hz'] at e'
  exact mul_right_cancel₀ (mul_ne_zero hB hB') (by linear_combination e')

/-- Values add. -/
theorem add (h : IsRationalValue p x z) (h' : IsRationalValue p y w) :
    IsRationalValue p (x + y) (z + w) := by
  obtain ⟨A, B, hB, hx, hz⟩ := h
  obtain ⟨A', B', hB', hy, hw⟩ := h'
  refine ⟨A * B' + A' * B, B * B', by rw [map_mul]; exact mul_ne_zero hB hB', ?_, ?_⟩ <;>
    simp only [map_add, map_mul, ← hx, ← hy, ← hz, ← hw] <;> ring

/-- Values of negatives. -/
theorem neg (h : IsRationalValue p x z) : IsRationalValue p (-x) (-z) := by
  obtain ⟨A, B, hB, hx, hz⟩ := h
  exact ⟨-A, B, hB, by rw [neg_mul, hx, map_neg], by rw [neg_mul, hz, map_neg]⟩

/-- Values subtract. -/
theorem sub (h : IsRationalValue p x z) (h' : IsRationalValue p y w) :
    IsRationalValue p (x - y) (z - w) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

/-- Values multiply. -/
theorem mul (h : IsRationalValue p x z) (h' : IsRationalValue p y w) :
    IsRationalValue p (x * y) (z * w) := by
  obtain ⟨A, B, hB, hx, hz⟩ := h
  obtain ⟨A', B', hB', hy, hw⟩ := h'
  refine ⟨A * A', B * B', by rw [map_mul]; exact mul_ne_zero hB hB', ?_, ?_⟩ <;>
    simp only [map_mul, ← hx, ← hy, ← hz, ← hw] <;> ring

/-- A function with a value other than zero is not zero. -/
theorem ne_zero (h : IsRationalValue p x z) (hz : z ≠ 0) : x ≠ 0 := by
  rintro rfl
  exact hz (h.unique (isRationalValue_zero p))

/-- The inverse of a function with a value other than zero. -/
theorem inv (h : IsRationalValue p x z) (hz : z ≠ 0) : IsRationalValue p x⁻¹ z⁻¹ := by
  have hx0 := h.ne_zero hz
  obtain ⟨A, B, hB, hx, hA⟩ := h
  exact ⟨B, A, hA ▸ mul_ne_zero hz hB, by rw [← hx, inv_mul_cancel_left₀ hx0],
    by rw [← hA, inv_mul_cancel_left₀ hz]⟩

/-- A quotient by a function with a value other than zero. -/
theorem div (h : IsRationalValue p x z) (h' : IsRationalValue p y w) (hw : w ≠ 0) :
    IsRationalValue p (x / y) (z / w) := by
  simpa only [div_eq_mul_inv] using h.mul (h'.inv hw)

/-- Powers. -/
theorem pow (h : IsRationalValue p x z) (m : ℕ) : IsRationalValue p (x ^ m) (z ^ m) := by
  induction m with
  | zero => simpa using isRationalValue_one (k := k) p
  | succ m ih => simpa only [pow_succ] using ih.mul h

/-- Integral powers of a function with a value other than zero. -/
theorem zpow (h : IsRationalValue p x z) (hz : z ≠ 0) (m : ℤ) :
    IsRationalValue p (x ^ m) (z ^ m) := by
  cases m with
  | ofNat m => simpa using h.pow m
  | negSucc m => simpa using (h.pow (m + 1)).inv (pow_ne_zero _ hz)

/-- Finite sums. -/
theorem sum {ι : Type*} {s : Finset ι} {f : ι → FractionRing (MvPolynomial σ k)} {g : ι → L}
    (h : ∀ i ∈ s, IsRationalValue p (f i) (g i)) :
    IsRationalValue p (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using isRationalValue_zero (k := k) p
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Finite products. -/
theorem prod {ι : Type*} {s : Finset ι} {f : ι → FractionRing (MvPolynomial σ k)} {g : ι → L}
    (h : ∀ i ∈ s, IsRationalValue p (f i) (g i)) :
    IsRationalValue p (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using isRationalValue_one (k := k) p
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end IsRationalValue

variable (p) in
/-- The pairs of a regular rational function and its value form a subring of the product. -/
def valuePairs : Subring (FractionRing (MvPolynomial σ k) × L) where
  carrier := {a | IsRationalValue p a.1 a.2}
  zero_mem' := isRationalValue_zero p
  one_mem' := isRationalValue_one p
  add_mem' := fun ha hb => IsRationalValue.add ha hb
  mul_mem' := fun ha hb => IsRationalValue.mul ha hb
  neg_mem' := fun ha => IsRationalValue.neg ha

/-- The pairs of a regular function and its value, as a membership. -/
theorem mem_valuePairs {a : FractionRing (MvPolynomial σ k) × L} :
    a ∈ valuePairs p ↔ IsRationalValue p a.1 a.2 :=
  Iff.rfl

end MvPolynomial
