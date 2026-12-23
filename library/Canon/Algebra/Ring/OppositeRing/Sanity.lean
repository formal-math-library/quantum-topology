import Canon.Algebra.Ring.OppositeRing
import Mathlib.Algebra.Ring.Opposite
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.Ring.Ext
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum

/-!
# Tests for the opposite ring

Values in the ring of `2 × 2` integer matrices, where the opposite product differs from the
product; the agreement with Mathlib's `Rᵐᵒᵖ`; and the first properties: the additive group is
kept, the opposite of the opposite is the ring itself, a ring is its own opposite exactly when it
is commutative, and transposition identifies a matrix ring with its opposite.
-/

namespace Ring.opposite

section Values

/-- In the opposite of the ring of `2 × 2` integer matrices, the product of the matrix units
`E₁₂` and `E₂₁` is `E₂₁ * E₁₂ = E₂₂`. -/
theorem mul_matrix_units :
    (Ring.opposite (Matrix (Fin 2) (Fin 2) ℤ)).mul !![0, 1; 0, 0] !![0, 0; 1, 0] =
      !![0, 0; 0, 1] := by
  decide

/-- The product of `E₁₂` and `E₂₁` in the matrix ring itself is `E₁₁`, which is not their
product in the opposite ring. -/
theorem mul_matrix_units_ne :
    (Ring.opposite (Matrix (Fin 2) (Fin 2) ℤ)).mul !![0, 1; 0, 0] !![0, 0; 1, 0] ≠
      !![0, 1; 0, 0] * !![0, 0; 1, 0] := by
  decide

/-- The ring of `2 × 2` integer matrices is not its own opposite. -/
theorem matrix_ne : Ring.opposite (Matrix (Fin 2) (Fin 2) ℤ) ≠ Matrix.instRing := by
  intro h
  apply mul_matrix_units_ne
  rw [h]
  rfl

/-- In the opposite of `ℤ` the product of `2` and `3` is `6`, as in `ℤ`. -/
theorem int_two_mul_three : (Ring.opposite ℤ).mul 2 3 = 6 := by
  change (3 : ℤ) * 2 = 6
  norm_num

end Values

section Properties

variable {R : Type*} [Ring R]

/-- The product of `a` and `b` in the opposite ring is `b * a`. -/
theorem mul_eq (a b : R) : (Ring.opposite R).mul a b = b * a :=
  rfl

/-- The sum of `a` and `b` in the opposite ring is `a + b`. -/
theorem add_eq (a b : R) : (Ring.opposite R).add a b = a + b :=
  rfl

/-- The unit and the zero of the opposite ring are those of `R`. -/
theorem one_eq_and_zero_eq : (Ring.opposite R).one = 1 ∧ (Ring.opposite R).zero = 0 :=
  ⟨rfl, rfl⟩

/-- The additive group of the opposite ring is the additive group of `R`. -/
theorem toAddCommGroup_eq : (Ring.opposite R).toAddCommGroup = Ring.toAddCommGroup :=
  rfl

/-- The opposite of the opposite ring is the ring itself. -/
theorem opposite_opposite : @Ring.opposite R (Ring.opposite R) = ‹Ring R› :=
  rfl

/-- A ring is its own opposite exactly when it is commutative. -/
theorem eq_self_iff : Ring.opposite R = ‹Ring R› ↔ ∀ a b : R, a * b = b * a := by
  constructor
  · intro h a b
    have h' : (Ring.opposite R).mul b a = b * a := by rw [h]; rfl
    exact h'
  · intro h
    refine Ring.ext rfl ?_
    funext a b
    exact h b a

/-- The opposite of a commutative ring is that ring. -/
theorem eq_of_commRing (S : Type*) [CommRing S] : Ring.opposite S = CommRing.toRing :=
  eq_self_iff.2 mul_comm

/-- The opposite ring structure is the only ring structure on `R` with the addition of `R` and
with the product of `R` taken in the other order. -/
theorem eq_of_add_of_mul {S : Type*} [instS : Ring S] (inst : Ring S)
    (hadd : ∀ a b : S, inst.add a b = instS.add a b)
    (hmul : ∀ a b : S, inst.mul a b = instS.mul b a) : inst = @Ring.opposite S instS := by
  refine Ring.ext ?_ ?_
  · funext a b
    exact hadd a b
  · funext a b
    exact hmul a b

/-- The map `a ↦ op a` is an isomorphism from the opposite ring onto Mathlib's `Rᵐᵒᵖ`. -/
theorem exists_ringEquiv_mulOpposite :
    ∃ e : @RingEquiv R Rᵐᵒᵖ (Ring.opposite R).toMul _ (Ring.opposite R).toAdd _,
      ∀ a : R, e a = MulOpposite.op a :=
  ⟨@RingEquiv.mk R Rᵐᵒᵖ (Ring.opposite R).toMul _ (Ring.opposite R).toAdd _
    MulOpposite.opEquiv (fun _ _ => rfl) (fun _ _ => rfl), fun _ => rfl⟩

/-- An element is invertible in the opposite ring exactly when it is invertible in `R`. -/
theorem isUnit_iff (a : R) : @IsUnit R (Ring.opposite R).toMonoid a ↔ IsUnit a := by
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨@Units.mk R _ (@Units.val R (Ring.opposite R).toMonoid u)
      (@Units.inv R (Ring.opposite R).toMonoid u)
      (@Units.inv_val R (Ring.opposite R).toMonoid u)
      (@Units.val_inv R (Ring.opposite R).toMonoid u), rfl⟩
  · rintro ⟨u, rfl⟩
    exact ⟨@Units.mk R (Ring.opposite R).toMonoid u.val u.inv u.inv_val u.val_inv, rfl⟩

/-- Transposition sends the product of two square matrices over a commutative ring to the
product of the transposes in the opposite of the matrix ring. -/
theorem transpose_mul {n S : Type*} [Fintype n] [DecidableEq n] [CommRing S]
    (A B : Matrix n n S) :
    (A * B).transpose = (Ring.opposite (Matrix n n S)).mul A.transpose B.transpose :=
  Matrix.transpose_mul A B

end Properties

end Ring.opposite
