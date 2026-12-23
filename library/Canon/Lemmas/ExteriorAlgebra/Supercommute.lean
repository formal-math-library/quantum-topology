/-
Supercommutativity of exterior algebras.
-/
import Canon.Lemmas.ExteriorAlgebra.Annihilator
import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation

/-!
# Supercommutativity of an exterior algebra

An element fixed by the grade involution is central, and an element sent to its negative
anticommutes with the elements of this kind.

## Main results

* `ExteriorAlgebra.commute_of_involute_eq_self`: even elements are central.
* `ExteriorAlgebra.mul_eq_mul_involute_of_involute_eq_neg`: odd elements pass any element by its
  grade involution.
-/

namespace ExteriorAlgebra

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- An element passes an even element unchanged and an odd element by its grade involution. -/
theorem mul_comm_aux (a : ExteriorAlgebra R M) :
    ∀ b : ExteriorAlgebra R M,
      (CliffordAlgebra.involute b = b → a * b = b * a) ∧
        (CliffordAlgebra.involute b = -b → a * b = b * CliffordAlgebra.involute a) := by
  induction a using ExteriorAlgebra.induction with
  | algebraMap r =>
    intro b
    rw [AlgHom.commutes]
    exact ⟨fun _ => Algebra.commutes r b, fun _ => Algebra.commutes r b⟩
  | ι v =>
    intro b
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [ι_mul_eq_involute_mul, h]
    · rw [ι_mul_eq_involute_mul, h, CliffordAlgebra.involute_ι, mul_neg, neg_mul]
  | mul a a' ha ha' =>
    intro b
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [mul_assoc, (ha' b).1 h, ← mul_assoc, (ha b).1 h, mul_assoc]
    · rw [mul_assoc, (ha' b).2 h, ← mul_assoc, (ha b).2 h, mul_assoc, map_mul]
  | add a a' ha ha' =>
    intro b
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [add_mul, mul_add, (ha b).1 h, (ha' b).1 h]
    · rw [add_mul, map_add, mul_add, (ha b).2 h, (ha' b).2 h]

/-- **Even elements are central.** -/
theorem commute_of_involute_eq_self (a : ExteriorAlgebra R M) {b : ExteriorAlgebra R M}
    (hb : CliffordAlgebra.involute b = b) : Commute a b :=
  (mul_comm_aux a b).1 hb

/-- **An odd element passes any element by its grade involution**; in particular two odd
elements anticommute. -/
theorem mul_eq_mul_involute_of_involute_eq_neg (a : ExteriorAlgebra R M)
    {b : ExteriorAlgebra R M} (hb : CliffordAlgebra.involute b = -b) :
    a * b = b * CliffordAlgebra.involute a :=
  (mul_comm_aux a b).2 hb

/-- Two odd elements anticommute. -/
theorem mul_eq_neg_mul_of_involute_eq_neg {a b : ExteriorAlgebra R M}
    (ha : CliffordAlgebra.involute a = -a) (hb : CliffordAlgebra.involute b = -b) :
    a * b = -(b * a) := by
  rw [mul_eq_mul_involute_of_involute_eq_neg a hb, ha, mul_neg]

end ExteriorAlgebra
