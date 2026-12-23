import Canon.CharacterVariety.SignTwist
import Canon.CharacterVariety.InvariantRing
import Canon.Lemmas.CharacterVariety.CoordinateRings
import Canon.Lemmas.CharacterVariety.SL2
import Canon.Lemmas.Surface.SpinStructureChart
import Canon.Skein.CharacterVariety.Shadow
import Mathlib.Algebra.Group.Int.TypeTags

/-!
# Tests for the sign twist of a representation

The twisted representation keeps the matrices at the elements of sign `1` and replaces the
matrices at the elements of sign `-1` by their opposites; twisting by the trivial homomorphism
changes nothing, twisting by a product is twisting twice, and twisting commutes with
conjugation.  The character of the twisted representation is the product of the sign and the
character, so representations with the same character have twists with the same character.
For the infinite cyclic group and its nontrivial `u`, the representation sending the generator
to `A` is twisted into the one sending it to `-A`, and the representation sending the generator
to the quarter turn is not fixed.  The twist is the one of the library of skein modules, taken
over `ℂ`.
-/

namespace CharacterVariety.SignTwistSanity

open Matrix
open signTwistAction (twist)

/-! ### The twisted representation -/

/-- At an element of sign `1` the twisted representation has the same value. -/
theorem signTwist_apply_of_eq_one {Γ : Type*} [Group Γ] (u : Γ →* ℤˣ)
    (ρ : Γ →* SpecialLinearGroup (Fin 2) ℂ) {α : Γ} (h : u α = 1) :
    twist u ρ α = ρ α := by
  apply Subtype.ext
  show (((u α : ℤˣ) : ℤ) : ℂ) • (ρ α).1 = (ρ α).1
  rw [h, Units.val_one, Int.cast_one, one_smul]

/-- At an element of sign `-1` the twisted representation has the opposite value. -/
theorem signTwist_apply_of_eq_neg_one {Γ : Type*} [Group Γ] (u : Γ →* ℤˣ)
    (ρ : Γ →* SpecialLinearGroup (Fin 2) ℂ) {α : Γ} (h : u α = -1) :
    twist u ρ α = -ρ α := by
  apply Subtype.ext
  show (((u α : ℤˣ) : ℤ) : ℂ) • (ρ α).1 = -(ρ α).1
  rw [h, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_smul, one_smul]

/-- Twisting by the trivial homomorphism changes nothing. -/
theorem signTwist_one {Γ : Type*} [Group Γ] (ρ : Γ →* SpecialLinearGroup (Fin 2) ℂ) :
    twist 1 ρ = ρ :=
  MonoidHom.ext fun _ => signTwist_apply_of_eq_one 1 ρ rfl

/-- Twisting by a product of two homomorphisms is twisting twice. -/
theorem signTwist_mul {Γ : Type*} [Group Γ] (u v : Γ →* ℤˣ)
    (ρ : Γ →* SpecialLinearGroup (Fin 2) ℂ) :
    twist (u * v) ρ = twist u (twist v ρ) := by
  refine MonoidHom.ext fun α => Subtype.ext ?_
  show ((((u * v) α : ℤˣ) : ℤ) : ℂ) • (ρ α).1 =
    (((u α : ℤˣ) : ℤ) : ℂ) • ((((v α : ℤˣ) : ℤ) : ℂ) • (ρ α).1)
  rw [MonoidHom.mul_apply, Units.val_mul, Int.cast_mul, smul_smul]

/-- The character of the twisted representation is the product of the sign and the
character. -/
theorem character_signTwist {Γ : Type*} [Group Γ] (u : Γ →* ℤˣ)
    (ρ : Γ →* SpecialLinearGroup (Fin 2) ℂ) (α : Γ) :
    character (twist u ρ) α = (((u α : ℤˣ) : ℤ) : ℂ) * character ρ α := by
  show Matrix.trace ((((u α : ℤˣ) : ℤ) : ℂ) • (ρ α).1) =
    (((u α : ℤˣ) : ℤ) : ℂ) * Matrix.trace (ρ α).1
  rw [Matrix.trace_smul, smul_eq_mul]

/-- Twisting is compatible with passing to characters: representations with the same character
have twists with the same character. -/
theorem character_signTwist_congr {Γ : Type*} [Group Γ] (u : Γ →* ℤˣ)
    {ρ ρ' : Γ →* SpecialLinearGroup (Fin 2) ℂ} (h : character ρ = character ρ') :
    character (twist u ρ) = character (twist u ρ') := by
  funext α
  rw [character_signTwist, character_signTwist, h]

/-- Twisting commutes with conjugation. -/
theorem signTwist_conjRep {Γ : Type*} [Group Γ] (u : Γ →* ℤˣ)
    (A : SpecialLinearGroup (Fin 2) ℂ) (ρ : Γ →* SpecialLinearGroup (Fin 2) ℂ) :
    twist u (conjRep A ρ) = conjRep A (twist u ρ) := by
  refine MonoidHom.ext fun α => Subtype.ext ?_
  show (((u α : ℤˣ) : ℤ) : ℂ) • (A * ρ α * A⁻¹).1 =
    (A * twist u ρ α * A⁻¹).1
  rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul,
    SpecialLinearGroup.coe_mul]
  show (((u α : ℤˣ) : ℤ) : ℂ) • (A.1 * (ρ α).1 * (A⁻¹).1) =
    A.1 * ((((u α : ℤˣ) : ℤ) : ℂ) • (ρ α).1) * (A⁻¹).1
  rw [Matrix.mul_smul, Matrix.smul_mul]

/-- The nontrivial homomorphism from the infinite cyclic group to `{1, -1}`. -/
def parity : Multiplicative ℤ →* ℤˣ :=
  zpowersHom ℤˣ (-1)

/-- The nontrivial homomorphism has sign `-1` at the generator. -/
theorem parity_ofAdd_one : parity (Multiplicative.ofAdd 1) = -1 := by
  rw [parity, zpowersHom_apply, toAdd_ofAdd, zpow_one]

/-- An example: for the infinite cyclic group, twisting the representation sending the generator
to `A` by the nontrivial homomorphism gives the representation sending the generator to `-A`. -/
theorem signTwist_parity_zpowersHom (A : SpecialLinearGroup (Fin 2) ℂ) :
    twist parity (zpowersHom (SpecialLinearGroup (Fin 2) ℂ) A) =
      zpowersHom (SpecialLinearGroup (Fin 2) ℂ) (-A) := by
  refine MonoidHom.ext_mint ?_
  rw [signTwist_apply_of_eq_neg_one _ _ parity_ofAdd_one, zpowersHom_apply, zpowersHom_apply,
    toAdd_ofAdd, zpow_one, zpow_one]

/-- The twisted representation is the one of the library's lemmas on spin structures. -/
theorem signTwist_eq_signTwistRep {Γ : Type*} [Group Γ] (u : Γ →* ℤˣ)
    (ρ : Γ →* SpecialLinearGroup (Fin 2) ℂ) : twist u ρ = signTwistRep u ρ := by
  refine MonoidHom.ext fun α => ?_
  show twist u ρ α = if u α = 1 then ρ α else -ρ α
  rcases Int.units_eq_one_or (u α) with h | h
  · rw [if_pos h, signTwist_apply_of_eq_one u ρ h]
  · rw [if_neg (by rw [h]; decide), signTwist_apply_of_eq_neg_one u ρ h]

/-- The twisted representation is the twist of the library of skein modules, defined there over
every commutative ring, taken over `ℂ`. -/
theorem signTwist_eq_skein_signTwist {Γ : Type*} [Group Γ] (u : Γ →* ℤˣ)
    (ρ : Γ →* SpecialLinearGroup (Fin 2) ℂ) : twist u ρ = Skein.signTwist u ρ :=
  MonoidHom.ext fun _ => rfl

/-- The representation itself is not fixed: its twist sends the generator to another matrix. -/
theorem signTwist_parity_sl2Swap_ne :
    twist parity (zpowersHom (SpecialLinearGroup (Fin 2) ℂ) sl2Swap) ≠
      zpowersHom (SpecialLinearGroup (Fin 2) ℂ) sl2Swap := by
  intro h
  have h1 := congrArg (fun σ : Multiplicative ℤ →* SpecialLinearGroup (Fin 2) ℂ =>
    (σ (Multiplicative.ofAdd 1)).1 1 0) h
  simp only [signTwist_apply_of_eq_neg_one _ _ parity_ofAdd_one, zpowersHom_apply, toAdd_ofAdd,
    zpow_one, SpecialLinearGroup.coe_neg, coe_sl2Swap] at h1
  norm_num at h1

end CharacterVariety.SignTwistSanity
