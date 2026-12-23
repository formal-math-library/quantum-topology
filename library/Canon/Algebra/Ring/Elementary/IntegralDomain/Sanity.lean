import Canon.Algebra.Ring.Elementary.IntegralDomain
import Canon.Algebra.Ring.Elementary.Domain
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.Int.Field
import Mathlib.Algebra.Ring.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

namespace IsIntegralDomain.Sanity

/-- The ring of integers is an integral domain. -/
theorem int : IsIntegralDomain ℤ :=
  ⟨one_ne_zero, fun _ _ ha hb ↦ mul_ne_zero ha hb⟩

/-- The notion agrees with Mathlib's `IsDomain` on commutative rings. -/
theorem iff_isDomain (R : Type*) [CommRing R] : IsIntegralDomain R ↔ IsDomain R := by
  constructor
  · rintro ⟨h₁, h₂⟩
    have : Nontrivial R := ⟨⟨1, 0, h₁⟩⟩
    have : NoZeroDivisors R :=
      ⟨fun {a b} hab ↦ by
        by_contra h
        rw [not_or] at h
        exact h₂ a b h.1 h.2 hab⟩
    exact NoZeroDivisors.to_isDomain R
  · intro h
    exact ⟨one_ne_zero, fun _ _ ha hb ↦ mul_ne_zero ha hb⟩

/-- Every field is an integral domain. -/
theorem of_field (K : Type*) [Field K] : IsIntegralDomain K :=
  ⟨one_ne_zero, fun _ _ ha hb ↦ mul_ne_zero ha hb⟩

/-- The zero ring is not an integral domain: there `1 = 0`. -/
theorem not_punit : ¬ IsIntegralDomain PUnit :=
  fun h ↦ h.1 rfl

/-- The integers modulo `6` are not an integral domain: `2 * 3 = 0` with both factors non-zero. -/
theorem not_zmod_six : ¬ IsIntegralDomain (ZMod 6) :=
  fun h ↦ h.2 2 3 (by decide) (by decide) (by decide)

/-- For `n > 1`, the integers modulo `n` are an integral domain exactly when `n` is prime. -/
theorem zmod_iff (n : ℕ) (hn : 1 < n) : IsIntegralDomain (ZMod n) ↔ n.Prime := by
  constructor
  · rintro ⟨-, h⟩
    by_contra hnp
    have hlt : n.minFac < n := (Nat.not_prime_iff_minFac_lt hn).mp hnp
    obtain ⟨k, hk⟩ := Nat.minFac_dvd n
    have hm : 1 < n.minFac := (Nat.minFac_prime (by omega)).one_lt
    have hk0 : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; omega)
    have hkn : k < n := by nlinarith
    have hne : ∀ j : ℕ, 0 < j → j < n → (j : ZMod n) ≠ 0 := fun j hj hjn h0 ↦
      absurd (Nat.le_of_dvd hj ((ZMod.natCast_eq_zero_iff j n).mp h0)) (by omega)
    refine h (n.minFac : ZMod n) (k : ZMod n) (hne _ (by omega) hlt) (hne _ hk0 hkn) ?_
    rw [← Nat.cast_mul, ← hk]
    exact ZMod.natCast_self n
  · intro hp
    have : Fact n.Prime := ⟨hp⟩
    exact of_field (ZMod n)

/-- A product of two non-zero commutative rings is not an integral domain: `(1, 0) * (0, 1) = 0`. -/
theorem not_prod (R₁ R₂ : Type*) [CommRing R₁] [CommRing R₂] [Nontrivial R₁] [Nontrivial R₂] :
    ¬ IsIntegralDomain (R₁ × R₂) := by
  intro h
  refine h.2 (1, 0) (0, 1) ?_ ?_ ?_
  · exact fun h0 ↦ one_ne_zero (congrArg Prod.fst h0)
  · exact fun h0 ↦ one_ne_zero (congrArg Prod.snd h0)
  · ext <;> simp

/-- Cancellation law: in an integral domain a non-zero factor can be cancelled. -/
theorem mul_left_cancel (R : Type*) [CommRing R] (h : IsIntegralDomain R) {a b c : R}
    (ha : a ≠ 0) (habc : a * b = a * c) : b = c := by
  by_contra hbc
  exact h.2 a (b - c) ha (sub_ne_zero.mpr hbc) (by rw [mul_sub, habc, sub_self])

/-- In terms of the library's zero divisors: a commutative ring is an integral domain exactly when
it is not the zero ring and no element is a zero divisor. -/
theorem iff_not_isZeroDivisor (R : Type*) [CommRing R] :
    IsIntegralDomain R ↔ Nontrivial R ∧ ∀ a : R, ¬ IsZeroDivisor a := by
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨⟨⟨1, 0, h₁⟩⟩, fun a ⟨ha, b, hb, hab⟩ ↦ h₂ a b ha hb hab⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨one_ne_zero, fun a b ha hb hab ↦ h₂ a ⟨ha, b, hb, hab⟩⟩

end IsIntegralDomain.Sanity
