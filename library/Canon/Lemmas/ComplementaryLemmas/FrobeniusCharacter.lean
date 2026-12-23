import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Characters of the Galois group of the field with two elements

## Main results

* `ComplementaryLemmas.FrobeniusCharacter.exists_apply_frobenius_eq`: a character of the absolute Galois
  group of the field with two elements, with values in an algebraically closed field, can take any
  non-zero value at the Frobenius.
-/

namespace ComplementaryLemmas.FrobeniusCharacter

open FiniteField (frobeniusAlgEquivOfAlgebraic coe_frobeniusAlgEquivOfAlgebraic)

/-- The algebraic closure of the field with two elements has all roots of unity of order a power
of three. -/
instance (i : ℕ) : HasEnoughRootsOfUnity (AlgebraicClosure (ZMod 2)) (3 ^ i) :=
  @AlgebraicClosure.hasEnoughRootsOfUnity_pow (ZMod 2) _ 3 i ⟨by decide⟩

/-- The `3`-adic cyclotomic character takes the value `2` at the Frobenius. -/
theorem cyclotomicCharacter_frobenius :
    (cyclotomicCharacter (AlgebraicClosure (ZMod 2)) 3
      (frobeniusAlgEquivOfAlgebraic (ZMod 2) (AlgebraicClosure (ZMod 2))).toRingEquiv : ℤ_[3]) =
        2 := by
  refine PadicInt.ext_of_toZModPow.mp fun n ↦ ?_
  rw [cyclotomicCharacter.toZModPow, map_ofNat]
  refine (modularCyclotomicCharacter.unique _ _ _ fun t ht ↦ ?_).symm
  have h1 : (t : AlgebraicClosure (ZMod 2)) ^ 3 ^ n = 1 := by
    rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity _ _).1 ht, Units.val_one]
  change frobeniusAlgEquivOfAlgebraic (ZMod 2) _ (t : AlgebraicClosure (ZMod 2)) = _
  simp only [coe_frobeniusAlgEquivOfAlgebraic, ZMod.card, ZMod.val_ofNat]
  have h2 : (t : AlgebraicClosure (ZMod 2)) ^ 2 = t ^ (2 % 3 ^ n + 3 ^ n * (2 / 3 ^ n)) := by
    rw [Nat.mod_add_div]
  rw [h2, pow_add, pow_mul, h1, one_pow, mul_one]

/-- A character of the absolute Galois group of the field with two elements, with values in an
algebraically closed field, can take any non-zero value at the Frobenius. -/
theorem exists_apply_frobenius_eq {F : Type*} [Field F] [IsAlgClosed F] (c : Fˣ) :
    ∃ χ : Gal(AlgebraicClosure (ZMod 2)/ZMod 2) →* Fˣ,
      χ (frobeniusAlgEquivOfAlgebraic (ZMod 2) _) = c := by
  have hsurj {n : ℕ} (hn : n ≠ 0) : Function.Surjective fun a : Additive Fˣ ↦ n • a := fun b ↦ by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (b.toMul : F) (Nat.pos_of_ne_zero hn)
    have hz0 : z ≠ 0 := fun h ↦ b.toMul.ne_zero (by rw [← hz, h, zero_pow hn])
    exact ⟨.ofMul (Units.mk0 z hz0), congrArg Additive.ofMul (Units.ext hz)⟩
  let _ : DivisibleBy (Additive Fˣ) ℕ := divisibleByOfSMulRightSurj _ _ hsurj
  let _ : DivisibleBy (Additive Fˣ) ℤ := AddGroup.divisibleByIntOfDivisibleByNat _
  let ψ : Gal(AlgebraicClosure (ZMod 2)/ZMod 2) →* ℤ_[3]ˣ :=
    (cyclotomicCharacter (AlgebraicClosure (ZMod 2)) 3).comp (MulSemiringAction.toRingAut _ _)
  let u : ℤ_[3]ˣ := ψ (frobeniusAlgEquivOfAlgebraic (ZMod 2) _)
  have hψ : (u : ℤ_[3]) = 2 := cyclotomicCharacter_frobenius
  have hinj : Function.Injective (zmultiplesHom (Additive ℤ_[3]ˣ) (.ofMul u)) := by
    refine injective_zsmul_iff_not_isOfFinAddOrder.2 fun h ↦ ?_
    obtain ⟨n, hn, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 (isOfFinAddOrder_ofMul_iff.1 h)
    have h2 : (2 : ℤ_[3]) ^ n = 1 := by rw [← hψ, ← Units.val_pow_eq_pow_val, h1, Units.val_one]
    have h3 : 2 ^ n = 1 := by exact_mod_cast h2
    exact (Nat.one_lt_two_pow hn.ne').ne' h3
  obtain ⟨h, hh⟩ := (Module.Baer.of_divisible (Additive Fˣ)).extension_property_addMonoidHom
    (zmultiplesHom (Additive ℤ_[3]ˣ) (.ofMul u)) hinj (zmultiplesHom _ (.ofMul c))
  refine ⟨(MonoidHom.toAdditive.symm h).comp ψ, ?_⟩
  have h1 := DFunLike.congr_fun hh 1
  simp only [AddMonoidHom.comp_apply, zmultiplesHom_apply, one_zsmul] at h1
  exact congrArg Additive.toMul h1

end ComplementaryLemmas.FrobeniusCharacter
