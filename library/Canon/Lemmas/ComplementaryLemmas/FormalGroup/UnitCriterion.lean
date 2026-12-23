import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Units among the binomial coefficients and the elements `a - aⁿ`

Let `A` be a local ring with finite residue field of `q` elements. If `n > 1` is not a power of `q`,
then some binomial coefficient `(n choose i)` with `0 < i < n`, or some `a - aⁿ`, is a unit of `A`.
-/

open IsLocalRing

namespace ComplementaryLemmas.FunctionalEquation

/-- If `pᵗ - 1` divides `pᵐ - 1`, then `t` divides `m`. -/
theorem dvd_of_pow_sub_one_dvd {p t m : ℕ} (hp : 1 < p) (h : p ^ t - 1 ∣ p ^ m - 1) : t ∣ m := by
  have h1 := Nat.pow_sub_one_gcd_pow_sub_one p t m
  rw [Nat.gcd_eq_left h] at h1
  have h2 := Nat.pow_right_injective hp (a₁ := t) (a₂ := t.gcd m) (by
    have := Nat.one_le_pow t p (by omega)
    have := Nat.one_le_pow (t.gcd m) p (by omega)
    change p ^ t = p ^ t.gcd m
    omega)
  exact h2 ▸ Nat.gcd_dvd_right t m

/-- If `n > 1` is not a power of the number `q` of elements of the residue field, then some
`(n choose i)` with `0 < i < n` or some `a - aⁿ` is a unit. -/
theorem exists_isUnit_of_forall_ne_pow {A : Type*} [CommRing A] [IsLocalRing A]
    [Finite (ResidueField A)] {n : ℕ} (hn : 1 < n)
    (h : ∀ k, n ≠ Nat.card (ResidueField A) ^ k) :
    (∃ i, 0 < i ∧ i < n ∧ IsUnit (n.choose i : A)) ∨ ∃ a : A, IsUnit (a - a ^ n) := by
  by_contra! H
  have := Fintype.ofFinite (ResidueField A)
  obtain ⟨t, -, hq⟩ := FiniteField.card (ResidueField A) (ringChar (ResidueField A))
  have hp : (ringChar (ResidueField A)).Prime := CharP.char_is_prime (ResidueField A) _
  have : Fact (ringChar (ResidueField A)).Prime := ⟨hp⟩
  have hpow := Choose.eq_pow_multiplicity_of_choose_modEq_zero_nat (p := ringChar (ResidueField A))
    (n := n) (by omega) fun i hi ↦ by
      rw [Finset.mem_Icc] at hi
      have h1 := H.1 i (by omega) (by omega)
      rw [Nat.modEq_zero_iff_dvd, ← ringChar.spec, ← map_natCast (residue A), residue_eq_zero_iff]
      exact h1
  have hx (x : (ResidueField A)ˣ) : x ^ (n - 1) = 1 := by
    obtain ⟨a, ha⟩ := residue_surjective (x : ResidueField A)
    have h1 := H.2 a
    rw [← mem_nonunits_iff, ← mem_maximalIdeal, ← residue_eq_zero_iff, map_sub, map_pow, ha,
      sub_eq_zero] at h1
    refine mul_left_cancel (a := x) ?_
    rw [← pow_succ', Nat.sub_add_cancel (by omega), mul_one]
    exact Units.ext (by rw [Units.val_pow_eq_pow_val, ← h1])
  have hdvd := (FiniteField.forall_pow_eq_one_iff (ResidueField A) (n - 1)).1 hx
  rw [hq, hpow] at hdvd
  obtain ⟨s, hs⟩ := dvd_of_pow_sub_one_dvd hp.one_lt hdvd
  refine h s ?_
  rw [Nat.card_eq_fintype_card, hq, ← pow_mul, ← hs]
  exact hpow

end ComplementaryLemmas.FunctionalEquation
