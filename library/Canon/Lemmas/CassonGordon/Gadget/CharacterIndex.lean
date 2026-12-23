/-
The power of the standard character which restores an included character.
-/
import Canon.Lemmas.CassonGordon.Signature.EigenIdempotent
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# The index of an included character

Let `p` be an odd prime and `ι` embed `ℤ/p^(a+1)` in `ℤ/p^(b+1)`.  A power `i` prime to `p` of the
standard character of the larger group is on the image of `ι` the standard character of the
smaller one, and it is not its own inverse.

## Main results

* `CassonGordon.exists_index_of_injective`.
-/

open MonoidAlgebra

noncomputable section

namespace CassonGordon

/-- **The index.**  See the module docstring. -/
theorem exists_index_of_injective {p a b : ℕ} (hp : p.Prime) (hodd : Odd p)
    [NeZero (p ^ (a + 1))] [NeZero (p ^ (b + 1))]
    (ι : ZMod (p ^ (a + 1)) →+ ZMod (p ^ (b + 1))) (hι : Function.Injective ι) :
    ∃ i : ℕ, i < Fintype.card (Multiplicative (ZMod (p ^ (b + 1)))) ∧ ¬ p ∣ i ∧
      eigenMultiplicity (ZMod.toCircle (N := p ^ (b + 1))).toMonoidHom i = 2 ∧
      ∀ x, ((ZMod.toCircle (N := p ^ (b + 1))).toMonoidHom (Multiplicative.ofAdd (ι x)) : ℂ) ^ i =
        ZMod.stdAddChar x := by
  obtain ⟨v, hv⟩ : ∃ v : ℕ, (v : ZMod (p ^ (b + 1))) = ι 1 := ⟨(ι 1).val, ZMod.natCast_zmod_val _⟩
  have hmul : ∀ x : ℕ, ι (x : ZMod (p ^ (a + 1))) = ((x * v : ℕ) : ZMod (p ^ (b + 1))) := fun x => by
    rw [← nsmul_one, map_nsmul, nsmul_eq_mul, Nat.cast_mul, hv]
  have hker : ∀ x : ℕ, (p ^ (b + 1)) ∣ x * v ↔ p ^ (a + 1) ∣ x := fun x => by
    rw [← ZMod.natCast_eq_zero_iff, ← hmul, map_eq_zero_iff ι hι, ZMod.natCast_eq_zero_iff]
  have hab : a ≤ b := by
    have h := (hker (p ^ (b + 1))).1 (dvd_mul_right (p ^ (b + 1)) v)
    have := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 h
    omega
  -- the part prime to `p` of the image of one
  obtain ⟨u, hu⟩ : p ^ (b - a) ∣ v := by
    have h := (hker (p ^ (a + 1))).2 dvd_rfl
    rw [show p ^ (b + 1) = p ^ (a + 1) * p ^ (b - a) by rw [← pow_add]; exact congrArg _ (by omega),
      Nat.mul_dvd_mul_iff_left (pow_pos hp.pos _)] at h
    exact h
  have hpu : ¬ p ∣ u := fun ⟨w, hw⟩ => by
    have h := (hker (p ^ a)).1 ⟨w, by
      rw [hu, hw, show b + 1 = a + (b - a) + 1 by omega, pow_succ, pow_add]
      ring_nf⟩
    exact Nat.not_succ_le_self a ((Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 h)
  obtain ⟨i, hi, hiu⟩ : ∃ i, i < p ^ (a + 1) ∧ u * i ≡ 1 [MOD p ^ (a + 1)] := by
    obtain ⟨i, hi, h⟩ := Nat.exists_mul_mod_eq_one_of_coprime
      ((hp.coprime_iff_not_dvd.2 hpu).symm.pow_right (a + 1))
      (Nat.one_lt_pow a.succ_ne_zero hp.one_lt)
    exact ⟨i, hi, h.trans (Nat.mod_eq_of_lt (Nat.one_lt_pow a.succ_ne_zero hp.one_lt)).symm⟩
  have hpi : ¬ p ∣ i := fun h => hp.not_dvd_one
    ((Nat.ModEq.of_dvd (dvd_pow_self p a.succ_ne_zero) hiu).dvd_iff dvd_rfl |>.1 (h.mul_left u))
  have hchar : ∀ x : ℕ, ((ZMod.toCircle (N := (p ^ (b + 1)))).toMonoidHom
      (Multiplicative.ofAdd ((x : ℕ) : ZMod (p ^ (b + 1)))) : ℂ) ^ i = ZMod.stdAddChar ((x * i : ℕ) : ZMod (p ^ (b + 1))) :=
    fun x => by
    show (ZMod.toCircle (x : ZMod (p ^ (b + 1))) : ℂ) ^ i = _
    rw [← ZMod.stdAddChar_apply, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_comm]
    push_cast
    rfl
  refine ⟨i, ?_, hpi, if_neg fun h => hpi ?_, fun x => ?_⟩
  · rw [Fintype.card_multiplicative, ZMod.card]
    exact hi.trans_le (Nat.pow_le_pow_right hp.pos (by omega))
  · have h1 := h (Multiplicative.ofAdd ((1 : ℕ) : ZMod (p ^ (b + 1))))
    rw [pow_mul', hchar, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, one_mul, ← Nat.cast_mul,
      ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := (p ^ (b + 1))))] at h1
    have h2 := (ZMod.natCast_eq_zero_iff _ _).1 (ZMod.injective_stdAddChar h1)
    have h3 : p ∣ 2 * i := (dvd_pow_self p b.succ_ne_zero).trans h2
    exact (hp.dvd_mul.1 h3).resolve_left fun h4 => by
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h4
      exact absurd hodd (by decide)
  · obtain ⟨y, rfl⟩ : ∃ y : ℕ, (y : ZMod (p ^ (a + 1))) = x := ⟨x.val, ZMod.natCast_zmod_val x⟩
    rw [hmul, hchar, ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, ← Int.cast_natCast (y * v * i),
      ← Int.cast_natCast y, ZMod.toCircle_intCast, ZMod.toCircle_intCast]
    obtain ⟨w, hw⟩ := Nat.modEq_iff_dvd.1 hiu.symm
    rw [← Complex.exp_eq_exp_iff_exists_int.2 ⟨-((y : ℤ) * w), ?_⟩]
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
    have hw' : (u : ℂ) * i - 1 = (p : ℂ) ^ (a + 1) * w := by exact_mod_cast hw
    have hM : (((p ^ (b + 1)) : ℕ) : ℂ) = (p : ℂ) ^ (a + 1) * (p : ℂ) ^ (b - a) := by
      rw [← pow_add, show a + 1 + (b - a) = b + 1 by omega]
      push_cast
      rfl
    rw [hM, hu]
    push_cast
    field_simp
    linear_combination -(y : ℂ) * hw'

end CassonGordon

end
