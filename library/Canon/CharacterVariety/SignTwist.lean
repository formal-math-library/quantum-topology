import Canon.CharacterVariety.Character
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The sign twist of a representation in `SL₂(ℂ)`

A homomorphism `u` from a group `Γ` to `{1, -1}`, for the fundamental group of a surface `F` an
element of `H¹(F; ℤ/2)`, twists a representation `ρ` of `Γ` in `SL₂(ℂ)` into the representation
`α ↦ u α • ρ α`.

## Main definitions

* `CharacterVariety.signTwistAction.twist u ρ`: the twisted representation `u ∗ ρ`.
-/

namespace CharacterVariety

/-- The twisted representation `u ∗ ρ` of a representation `ρ` of `Γ` in `SL₂(ℂ)` by a
homomorphism `u` from `Γ` to `{1, -1}`: it sends `α` to the matrix `ρ α` multiplied by the sign
`u α` as a scalar. -/
def signTwistAction.twist {Γ : Type*} [Group Γ] (u : Γ →* ℤˣ)
    (ρ : Γ →* Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    Γ →* Matrix.SpecialLinearGroup (Fin 2) ℂ where
  toFun α := ⟨(((u α : ℤˣ) : ℤ) : ℂ) • (ρ α).1, by
    rw [Matrix.det_smul, Fintype.card_fin, (ρ α).2, mul_one, ← Int.cast_pow,
      ← Units.val_pow_eq_pow_val, Int.units_sq, Units.val_one, Int.cast_one]⟩
  map_one' := Subtype.ext (by
    show (((u 1 : ℤˣ) : ℤ) : ℂ) • (ρ 1).1 = 1
    rw [map_one, map_one, Units.val_one, Int.cast_one, one_smul]
    rfl)
  map_mul' α β := Subtype.ext (by
    show (((u (α * β) : ℤˣ) : ℤ) : ℂ) • (ρ (α * β)).1 =
      ((((u α : ℤˣ) : ℤ) : ℂ) • (ρ α).1) * ((((u β : ℤˣ) : ℤ) : ℂ) • (ρ β).1)
    rw [map_mul, map_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Units.val_mul, Int.cast_mul])

end CharacterVariety
