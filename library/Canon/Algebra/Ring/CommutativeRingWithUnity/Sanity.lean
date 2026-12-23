import Canon.Algebra.Ring.CommutativeRingWithUnity
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.Ring.Ext
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Ring

/-!
# Tests of commutative rings with unity

* the five requirements of the definition hold in every commutative ring with unity;
* conversely two binary operations meeting the five requirements, in which the neutral element
  and the identity are only asked to exist, carry exactly one such structure with these
  operations;
* examples: the integers, the two-element ring built by hand from its operations, and the ring
  with one element, in which the identity is zero;
* non-examples: the natural numbers under their addition (no negatives), the even integers (no
  identity) and the two-by-two integer matrices (multiplication is not commutative).
-/

namespace CommutativeRingWithUnity

universe u

section Requirements

variable {R : Type u} [CommutativeRingWithUnity R]

/-- Property. Requirement (1): under addition, with neutral element `0`, the set is an abelian
group. -/
theorem isAbelianGroup_add :
    (∀ a b c : R, a + b + c = a + (b + c)) ∧ (∀ a : R, 0 + a = a) ∧
      (∀ a : R, ∃ b : R, b + a = 0) ∧ ∀ a b : R, a + b = b + a :=
  ⟨add_assoc, zero_add, fun a => ⟨-a, neg_add_cancel a⟩, add_comm⟩

/-- Property. Requirement (2): multiplication is associative. -/
theorem mul_assoc_apply (a b c : R) : a * b * c = a * (b * c) :=
  mul_assoc a b c

/-- Property. Requirement (3): multiplication distributes over addition on both sides. -/
theorem distrib_apply (a b c : R) : a * (b + c) = a * b + a * c ∧ (b + c) * a = b * a + c * a :=
  ⟨mul_add a b c, add_mul b c a⟩

/-- Property. Requirement (4): `1` is a two-sided identity, and it is the only one. -/
theorem one_isIdentity_unique :
    (∀ a : R, a * 1 = a ∧ 1 * a = a) ∧ ∀ e : R, (∀ a : R, a * e = a) → e = 1 :=
  ⟨fun a => ⟨mul_one a, one_mul a⟩, fun e he => by simpa using he 1⟩

/-- Property. Requirement (5): multiplication is commutative. -/
theorem mul_comm_apply (a b : R) : a * b = b * a :=
  mul_comm a b

end Requirements

section SpelledOut

/-- The five requirements on two binary operations `add` and `mul` on a set, with the neutral
element of addition and the identity of multiplication only asked to exist. -/
structure Requirements {R : Type u} (add mul : R → R → R) : Prop where
  /-- Addition is associative. -/
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  /-- Addition is commutative. -/
  add_comm : ∀ a b, add a b = add b a
  /-- Addition has a neutral element, and every element has a negative with respect to it. -/
  exists_zero : ∃ z, (∀ a, add z a = a) ∧ ∀ a, ∃ b, add b a = z
  /-- Multiplication is associative. -/
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  /-- Multiplication distributes over addition from the left. -/
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  /-- Multiplication distributes over addition from the right. -/
  right_distrib : ∀ a b c, mul (add b c) a = add (mul b a) (mul c a)
  /-- Multiplication has a two-sided identity. -/
  exists_one : ∃ e, ∀ a, mul a e = a ∧ mul e a = a
  /-- Multiplication is commutative. -/
  mul_comm : ∀ a b, mul a b = mul b a

/-- Property. The operations of a commutative ring with unity meet the five requirements. -/
theorem requirements (R : Type u) [CommutativeRingWithUnity R] :
    Requirements (fun a b : R => a + b) (fun a b : R => a * b) where
  add_assoc := _root_.add_assoc
  add_comm := _root_.add_comm
  exists_zero := ⟨0, zero_add, fun a => ⟨-a, neg_add_cancel a⟩⟩
  mul_assoc := _root_.mul_assoc
  left_distrib := mul_add
  right_distrib a b c := add_mul b c a
  exists_one := ⟨1, fun a => ⟨mul_one a, one_mul a⟩⟩
  mul_comm := _root_.mul_comm

/-- The commutative ring with unity carried by two operations that meet the five requirements.
Its zero, negatives and identity are the ones that exist by the requirements. -/
noncomputable abbrev ofRequirements {R : Type u} {add mul : R → R → R}
    (h : Requirements add mul) : CommutativeRingWithUnity R :=
  letI : Add R := ⟨add⟩
  letI : Mul R := ⟨mul⟩
  letI : Zero R := ⟨h.exists_zero.choose⟩
  letI : Neg R := ⟨fun a => (h.exists_zero.choose_spec.2 a).choose⟩
  letI : One R := ⟨h.exists_one.choose⟩
  CommRing.ofMinimalAxioms h.add_assoc h.exists_zero.choose_spec.1
    (fun a => (h.exists_zero.choose_spec.2 a).choose_spec) h.mul_assoc h.mul_comm
    (fun a => (h.exists_one.choose_spec a).2) h.left_distrib

/-- Property. The structure built from two operations has these operations. -/
theorem ofRequirements_add_mul {R : Type u} {add mul : R → R → R} (h : Requirements add mul)
    (a b : R) :
    (ofRequirements h).add a b = add a b ∧ (ofRequirements h).mul a b = mul a b :=
  ⟨rfl, rfl⟩

/-- Property. A commutative ring with unity is determined by its two operations: two
structures on the same set with the same sums and the same products are equal. Together with
`ofRequirements` this says that the structures on a set correspond to the pairs of operations
meeting the five requirements. -/
theorem eq_of_add_mul {R : Type u} (r s : CommutativeRingWithUnity R)
    (hadd : ∀ a b : R, r.add a b = s.add a b) (hmul : ∀ a b : R, r.mul a b = s.mul a b) :
    r = s :=
  CommRing.ext (funext fun a => funext fun b => hadd a b)
    (funext fun a => funext fun b => hmul a b)

end SpelledOut

section Examples

/-- Example. The integers, with their usual addition and multiplication. -/
abbrev int : CommutativeRingWithUnity ℤ :=
  inferInstance

/-- Value. In the ring of integers the operations are the usual ones. -/
theorem int_add_mul : int.add 2 3 = 5 ∧ int.mul 2 3 = 6 ∧ int.zero = 0 ∧ int.one = 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Example. The ring with two elements, built from its operations alone: addition is exclusive
or and multiplication is conjunction. -/
noncomputable abbrev bool : CommutativeRingWithUnity Bool :=
  ofRequirements (add := xor) (mul := and)
    { add_assoc := by decide
      add_comm := by decide
      exists_zero := ⟨false, by decide, fun a => ⟨a, by cases a <;> rfl⟩⟩
      mul_assoc := by decide
      left_distrib := by decide
      right_distrib := by decide
      exists_one := ⟨true, by decide⟩
      mul_comm := by decide }

/-- Value. In the two-element ring the neutral element is `false`, the identity is `true`, and
`1 + 1 = 0`. -/
theorem bool_zero_one : bool.zero = false ∧ bool.one = true ∧ bool.add true true = false := by
  have h0 : xor bool.zero bool.zero = bool.zero := bool.add_zero bool.zero
  have h1 : (true && bool.one) = true := bool.mul_one true
  refine ⟨?_, ?_, rfl⟩
  · rw [← h0]
    exact Bool.xor_self _
  · simpa using h1

/-- Example. The identity is allowed to equal zero: the one-element set is a commutative ring
with unity, and in it `1 = 0`. -/
theorem exists_one_eq_zero : ∃ r : CommutativeRingWithUnity PUnit.{u + 1}, r.one = r.zero :=
  ⟨inferInstance, rfl⟩

/-- Non-example. The natural numbers with their usual addition are not a commutative ring with
unity, whatever the multiplication: `1` has no negative. -/
theorem not_nat : ¬ ∃ r : CommutativeRingWithUnity ℕ, ∀ a b : ℕ, r.add a b = a + b := by
  rintro ⟨r, hr⟩
  have h0 : r.zero = 0 := by
    have h := hr r.zero r.zero
    have h' : r.add r.zero r.zero = r.zero := r.add_zero r.zero
    omega
  have h1 := hr (r.neg 1) 1
  have h2 : r.add (r.neg 1) 1 = r.zero := r.neg_add_cancel 1
  omega

/-- Non-example. The even integers with their usual addition and multiplication are not a
commutative ring with unity: there is no identity. -/
theorem not_even_int :
    ¬ ∃ r : CommutativeRingWithUnity {n : ℤ // Even n},
      ∀ a b : {n : ℤ // Even n}, (r.mul a b : ℤ) = a * b := by
  rintro ⟨r, hr⟩
  have h := hr r.one ⟨2, even_two⟩
  have h' : r.mul r.one ⟨2, even_two⟩ = ⟨2, even_two⟩ := r.one_mul _
  rw [h'] at h
  obtain ⟨k, hk⟩ := (r.one : {n : ℤ // Even n}).2
  have h2 : (2 : ℤ) = (k + k) * 2 := by rw [← hk]; exact h
  omega

/-- Non-example. The two-by-two integer matrices with their usual multiplication are not a
commutative ring with unity: two of them do not commute. -/
theorem not_matrix :
    ¬ ∃ r : CommutativeRingWithUnity (Matrix (Fin 2) (Fin 2) ℤ),
      ∀ a b : Matrix (Fin 2) (Fin 2) ℤ, r.mul a b = a * b := by
  rintro ⟨r, hr⟩
  have h : r.mul !![0, 1; 0, 0] !![0, 0; 1, 0] = r.mul !![0, 0; 1, 0] !![0, 1; 0, 0] :=
    r.mul_comm _ _
  rw [hr, hr] at h
  have h00 := congrFun (congrFun h 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00

end Examples

end CommutativeRingWithUnity
