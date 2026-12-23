import Canon.RingTheory.FormalGroup.FunctionalEquation.Integrality
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RingTheory.Valuation.Integers

/-!
# Functional equation ingredients at a prime number

The ring `ℤ_(p) ⊂ ℚ` of the rational numbers with denominator prime to `p`, the identity of `ℚ`, the
ideal `(p)` and `q = p` are functional equation ingredients. A rational number that lies in `ℤ_(p)`
for every prime `p` is an integer.
-/

noncomputable section

namespace ComplementaryLemmas.FunctionalEquation

variable (p : ℕ) [Fact p.Prime]

/-- The subring `ℤ_(p)` of `ℚ`: the denominator is prime to `p`. -/
abbrev localInt : Subring ℚ := (Rat.padicValuation p).integer

variable {p}

/-- `ℤ_(p)` consists of the rational numbers whose denominator is prime to `p`. -/
theorem mem_localInt {x : ℚ} : x ∈ localInt p ↔ ¬ p ∣ x.den := by
  rw [Valuation.mem_integer_iff, Rat.padicValuation_le_one_iff]

/-- Integers lie in `ℤ_(p)`. -/
theorem intCast_mem_localInt (n : ℤ) : (n : ℚ) ∈ localInt p := by
  rw [Valuation.mem_integer_iff, Rat.padicValuation_cast]
  exact Int.padicValuation_le_one p n

/-- The inverse of an integer prime to `p` lies in `ℤ_(p)`. -/
theorem inv_intCast_mem_localInt {n : ℤ} (h : ¬ (p : ℤ) ∣ n) : (n : ℚ)⁻¹ ∈ localInt p := by
  rw [Valuation.mem_integer_iff, map_inv₀, Rat.padicValuation_cast,
    Int.padicValuation_eq_one_iff.2 h, inv_one]

/-- Fermat's little theorem in `ℤ_(p)`. -/
theorem exists_pow_sub_eq (a : ℚ) (ha : a ∈ localInt p) :
    ∃ c ∈ localInt p, a - a ^ p = p * c := by
  have hp : p.Prime := Fact.out
  have hden : ¬ (p : ℤ) ∣ (a.den : ℤ) := by rw [Int.natCast_dvd_natCast]; exact mem_localInt.1 ha
  obtain ⟨t, ht⟩ : (p : ℤ) ∣ a.num * a.den ^ p - a.num ^ p * a.den := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.pow_card, ZMod.pow_card, sub_self]
  have hd0 : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 a.den_nz
  refine ⟨t * ((a.den : ℤ) : ℚ)⁻¹ ^ (p + 1), mul_mem (intCast_mem_localInt t)
    (pow_mem (inv_intCast_mem_localInt hden) _), ?_⟩
  have ht' : (a.num : ℚ) * a.den ^ p - a.num ^ p * a.den = p * t := by exact_mod_cast ht
  rw [← mul_assoc, ← ht']
  conv_lhs => rw [← Rat.num_div_den a]
  rw [Int.cast_natCast, div_pow, inv_pow, pow_succ]
  field_simp

/-- A rational number that lies in `ℤ_(p)` for every prime `p` is an integer. -/
theorem exists_intCast_eq_of_forall_mem {x : ℚ}
    (h : ∀ (p : ℕ) [Fact p.Prime], x ∈ localInt p) : ∃ n : ℤ, (n : ℚ) = x := by
  refine ⟨x.num, ?_⟩
  have hden : x.den = 1 := by
    by_contra hne
    obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hne
    have : Fact p.Prime := ⟨hp⟩
    exact mem_localInt.1 (h p) hdvd
  exact Rat.coe_int_num_of_den_eq_one hden

variable (p) in
/-- Functional equation ingredients over `ℤ_(p) ⊂ ℚ`: `σ = id`, `q = p`, `𝔞 = (p)`. -/
def localData : FunctionalEquationData (localInt p) ℚ where
  injective := Subtype.val_injective
  σ := RingHom.id ℚ
  p := p
  p_prime := Fact.out
  q := p
  exists_q_eq := ⟨1, one_pos, (pow_one p).symm⟩
  𝔞 := Ideal.span {(p : localInt p)}
  s := 0
  frobenius a := by
    obtain ⟨c, hc, h⟩ := exists_pow_sub_eq a.1 a.2
    refine ⟨p * ⟨c, hc⟩, Ideal.mul_mem_right _ _ (Ideal.subset_span rfl), ?_⟩
    change a.1 = a.1 ^ p + p * c
    rw [← h, add_sub_cancel]
  p_mem := Ideal.subset_span rfl
  s_mul_mem _ _ _ := ⟨0, by rw [Pi.zero_apply, zero_mul, map_zero]⟩
  σ_mul_mem _ _ h := h

end ComplementaryLemmas.FunctionalEquation
