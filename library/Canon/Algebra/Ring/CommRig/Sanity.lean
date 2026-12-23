import Canon.Algebra.Ring.CommRig
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Fintype.Basic
import Mathlib.Order.Lattice
import Mathlib.Tactic.Ring

namespace IsCommRig

section General

variable {R : Type*}

/-- The link with Mathlib, one way: the addition and multiplication of a commutative semiring
make it a commutative rig. -/
theorem of_commSemiring (R : Type*) [CommSemiring R] :
    IsCommRig (fun a b : R => a + b) (fun a b : R => a * b) 0 1 :=
  ⟨⟨add_assoc, add_comm, zero_add⟩, ⟨mul_assoc, mul_comm, one_mul⟩, mul_add, zero_mul⟩

/-- The right-handed laws follow from the left-handed ones: `a + 0 = a`, `a · 1 = a`,
`a · 0 = 0` and `(a + b) · c = a · c + b · c`. -/
theorem right_laws {add mul : R → R → R} {zero one : R} (h : IsCommRig add mul zero one) :
    (∀ a, add a zero = a) ∧ (∀ a, mul a one = a) ∧ (∀ a, mul a zero = zero) ∧
      ∀ a b c, mul (add a b) c = add (mul a c) (mul b c) := by
  obtain ⟨⟨-, hac, hz⟩, ⟨-, hmc, ho⟩, hd, h0⟩ := h
  refine ⟨fun a => (hac a zero).trans (hz a), fun a => (hmc a one).trans (ho a),
    fun a => (hmc a zero).trans (h0 a), fun a b c => ?_⟩
  rw [hmc (add a b) c, hd, hmc c a, hmc c b]

/-- The link with Mathlib, the other way: a commutative rig carries a `CommSemiring` structure
with the same sum, product, zero and one. -/
theorem exists_commSemiring {add mul : R → R → R} {zero one : R}
    (h : IsCommRig add mul zero one) :
    ∃ _ : CommSemiring R, (∀ a b : R, a + b = add a b) ∧ (∀ a b : R, a * b = mul a b) ∧
      (0 : R) = zero ∧ (1 : R) = one := by
  obtain ⟨hr1, hr2, hr3, hr4⟩ := h.right_laws
  obtain ⟨⟨haa, hac, hz⟩, ⟨hma, hmc, ho⟩, hd, h0⟩ := h
  let _ : Add R := ⟨add⟩
  let _ : Mul R := ⟨mul⟩
  let _ : Zero R := ⟨zero⟩
  let _ : One R := ⟨one⟩
  exact ⟨{ add_assoc := haa
           zero_add := hz
           add_zero := hr1
           add_comm := hac
           left_distrib := hd
           right_distrib := hr4
           zero_mul := h0
           mul_zero := hr3
           mul_assoc := hma
           one_mul := ho
           mul_one := hr2
           mul_comm := hmc
           nsmul := nsmulRec
           npow := npowRec }, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩

/-- The identities of a commutative rig are determined by its two operations. -/
theorem identities_unique {add mul : R → R → R} {zero one zero' one' : R}
    (h : IsCommRig add mul zero one) (h' : IsCommRig add mul zero' one') :
    zero = zero' ∧ one = one' := by
  obtain ⟨hr1, hr2, -, -⟩ := h.right_laws
  exact ⟨(h'.1.2.2 zero).symm.trans (hr1 zero'), (h'.2.1.2.2 one).symm.trans (hr2 one')⟩

end General

/-- Example: the natural numbers with their sum and product. -/
theorem nat : IsCommRig (fun a b : ℕ => a + b) (fun a b : ℕ => a * b) 0 1 :=
  ⟨⟨Nat.add_assoc, Nat.add_comm, Nat.zero_add⟩, ⟨Nat.mul_assoc, Nat.mul_comm, Nat.one_mul⟩,
    Nat.mul_add, Nat.zero_mul⟩

/-- Example: the natural numbers with `max` as sum and the usual product; here `a + a = a`, so
this rig does not embed in a ring. -/
theorem nat_max_mul : IsCommRig (fun a b : ℕ => max a b) (fun a b : ℕ => a * b) 0 1 :=
  ⟨⟨max_assoc, max_comm, Nat.zero_max⟩, ⟨Nat.mul_assoc, Nat.mul_comm, Nat.one_mul⟩,
    fun a b c => Nat.mul_max_mul_left a b c |>.symm, Nat.zero_mul⟩

/-- Example: the truth values with `or` as sum and `and` as product. -/
theorem bool_or_and : IsCommRig (fun a b : Bool => a || b) (fun a b : Bool => a && b) false true :=
  ⟨⟨by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide⟩, by decide, by decide⟩

/-- Example: a commutative ring, here the integers, is a commutative rig. -/
theorem int : IsCommRig (fun a b : ℤ => a + b) (fun a b : ℤ => a * b) 0 1 :=
  of_commSemiring ℤ

/-- Absorption does not follow from the other laws: on the natural numbers, `max` and `+` are
commutative monoid structures with identity `0`, and `+` distributes over `max`, but
`0 + 1 ≠ 0`. -/
theorem max_add_laws :
    ((∀ a b c : ℕ, max (max a b) c = max a (max b c)) ∧ (∀ a b : ℕ, max a b = max b a) ∧
        ∀ a : ℕ, max 0 a = a) ∧
      ((∀ a b c : ℕ, a + b + c = a + (b + c)) ∧ (∀ a b : ℕ, a + b = b + a) ∧
        ∀ a : ℕ, 0 + a = a) ∧
      (∀ a b c : ℕ, a + max b c = max (a + b) (a + c)) ∧ (0 : ℕ) + 1 ≠ 0 :=
  ⟨⟨max_assoc, max_comm, Nat.zero_max⟩, ⟨Nat.add_assoc, Nat.add_comm, Nat.zero_add⟩,
    fun a b c => Nat.add_max_add_left a b c |>.symm, by decide⟩

/-- Non-example: the natural numbers with `max` as sum and `+` as product, both with identity
`0`, are not a commutative rig, because `0` is not absorbing. -/
theorem not_nat_max_add : ¬ IsCommRig (fun a b : ℕ => max a b) (fun a b : ℕ => a + b) 0 0 :=
  fun h => absurd (h.2.2.2 1) (by decide)

/-- Non-example: the natural numbers with `+` and the product `(a, b) ↦ 2ab`, which has no
identity. -/
theorem not_nat_add_twice_mul :
    ¬ IsCommRig (fun a b : ℕ => a + b) (fun a b : ℕ => 2 * a * b) 0 1 :=
  fun h => absurd (h.2.1.2.2 1) (by decide)

/-- Non-example: the natural numbers with `+` and the least common multiple, which does not
distribute over `+`: `lcm 2 (1 + 1) = 2` but `lcm 2 1 + lcm 2 1 = 4`. -/
theorem not_nat_add_lcm : ¬ IsCommRig (fun a b : ℕ => a + b) Nat.lcm 0 1 :=
  fun h => absurd (h.2.2.1 2 1 1) (by decide)

/-- Non-example: the two by two matrices of natural numbers, with their sum and product, are a
rig which is not commutative. -/
theorem not_matrix :
    ¬ IsCommRig (fun a b : Matrix (Fin 2) (Fin 2) ℕ => a + b)
      (fun a b : Matrix (Fin 2) (Fin 2) ℕ => a * b) 0 1 :=
  fun h => absurd (h.2.1.2.1 !![0, 1; 0, 0] !![0, 0; 1, 0]) (by decide)

end IsCommRig
