import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Values of fractions under a ring homomorphism

A ring homomorphism `φ` from a subring of a field to a second field gives a value to every
fraction whose denominator `φ` does not send to zero. This is the value at a positive point of a
subtraction-free expression in the cluster of a seed.
-/

namespace Cluster.FiniteType

variable {A F K : Type*} [CommRing A] [Field F] [Field K]

/-- The element `w` of `F` is a fraction of two images under `f` whose denominator is not sent to
zero by `φ`, and `r` is the quotient of the images under `φ` of numerator and denominator. -/
def HasValue (f : A →+* F) (φ : A →+* K) (w : F) (r : K) : Prop :=
  ∃ a b : A, φ b ≠ 0 ∧ f b * w = f a ∧ r * φ b = φ a

variable {f : A →+* F} {φ : A →+* K} {w w' : F} {r r' : K}

/-- The image of an element has its value. -/
theorem hasValue_map (a : A) : HasValue f φ (f a) (φ a) :=
  ⟨a, 1, by simp, by simp, by simp⟩

/-- One has the value one. -/
theorem hasValue_one : HasValue f φ 1 1 :=
  ⟨1, 1, by simp, by simp, by simp⟩

/-- When `f` is injective an element has at most one value. -/
theorem HasValue.unique (hf : Function.Injective f) (h : HasValue f φ w r)
    (h' : HasValue f φ w r') : r = r' := by
  obtain ⟨a, b, hb, hw, hr⟩ := h
  obtain ⟨a', b', hb', hw', hr'⟩ := h'
  have hab : a * b' = a' * b := by
    apply hf
    rw [map_mul, map_mul, ← hw, ← hw']
    ring
  have h1 : φ a * φ b' = φ a' * φ b := by rw [← map_mul, hab, map_mul]
  refine mul_right_cancel₀ (mul_ne_zero hb hb') ?_
  linear_combination φ b' * hr - φ b * hr' + h1

/-- Values are additive. -/
theorem HasValue.add (h : HasValue f φ w r) (h' : HasValue f φ w' r') :
    HasValue f φ (w + w') (r + r') := by
  obtain ⟨a, b, hb, hw, hr⟩ := h
  obtain ⟨a', b', hb', hw', hr'⟩ := h'
  refine ⟨a * b' + b * a', b * b', by simpa using mul_ne_zero hb hb', ?_, ?_⟩
  · rw [map_mul, map_add, map_mul, map_mul, ← hw, ← hw']
    ring
  · rw [map_mul, map_add, map_mul, map_mul, ← hr, ← hr']
    ring

/-- Values are multiplicative. -/
theorem HasValue.mul (h : HasValue f φ w r) (h' : HasValue f φ w' r') :
    HasValue f φ (w * w') (r * r') := by
  obtain ⟨a, b, hb, hw, hr⟩ := h
  obtain ⟨a', b', hb', hw', hr'⟩ := h'
  refine ⟨a * a', b * b', by simpa using mul_ne_zero hb hb', ?_, ?_⟩
  · rw [map_mul, map_mul, ← hw, ← hw']
    ring
  · rw [map_mul, map_mul, ← hr, ← hr']
    ring

/-- Values of powers are powers of values. -/
theorem HasValue.pow (h : HasValue f φ w r) (n : ℕ) : HasValue f φ (w ^ n) (r ^ n) := by
  induction n with
  | zero => simpa using hasValue_one
  | succ n ih => simpa [pow_succ] using ih.mul h

/-- Values of products are products of values. -/
theorem hasValue_prod {ι : Type*} (s : Finset ι) {w : ι → F} {r : ι → K}
    (h : ∀ i ∈ s, HasValue f φ (w i) (r i)) : HasValue f φ (∏ i ∈ s, w i) (∏ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasValue_one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self i s)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- An element with non-zero value is not zero and its inverse has the inverse value. -/
theorem HasValue.inv (hf : Function.Injective f) (h : HasValue f φ w r) (hr : r ≠ 0) :
    HasValue f φ w⁻¹ r⁻¹ := by
  obtain ⟨a, b, hb, hw, hra⟩ := h
  have ha : φ a ≠ 0 := hra ▸ mul_ne_zero hr hb
  have ha0 : a ≠ 0 := fun h0 => ha (by rw [h0, map_zero])
  have hfa : f a ≠ 0 := (map_ne_zero_iff f hf).2 ha0
  have hw0 : w ≠ 0 := fun h0 => hfa (by rw [← hw, h0, mul_zero])
  exact ⟨b, a, ha, by rw [← hw, mul_assoc, mul_inv_cancel₀ hw0, mul_one],
    by rw [← hra, ← mul_assoc, inv_mul_cancel₀ hr, one_mul]⟩

/-- Values of quotients are quotients of values. -/
theorem HasValue.div (hf : Function.Injective f) (h : HasValue f φ w r)
    (h' : HasValue f φ w' r') (hr : r' ≠ 0) : HasValue f φ (w / w') (r / r') := by
  simpa [div_eq_mul_inv] using h.mul (h'.inv hf hr)

/-- Finitely many elements have only finitely many values. -/
theorem finite_values (hf : Function.Injective f) {W : Set F} (hW : W.Finite) :
    {r : K | ∃ w ∈ W, HasValue f φ w r}.Finite := by
  have : {r : K | ∃ w ∈ W, HasValue f φ w r} = ⋃ w ∈ W, {r | HasValue f φ w r} := by
    ext r
    simp
  rw [this]
  exact hW.biUnion fun w _ => Set.Subsingleton.finite fun _ h _ h' => h.unique hf h'

end Cluster.FiniteType
