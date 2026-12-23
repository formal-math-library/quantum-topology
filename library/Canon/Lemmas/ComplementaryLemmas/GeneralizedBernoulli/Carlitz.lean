import Canon.Lemmas.ComplementaryLemmas.GeneralizedBernoulli.Regularized
import Mathlib.NumberTheory.Basic
import Mathlib.NumberTheory.Multiplicity
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval

/-!
# Carlitz's theorem on the denominators of generalised Bernoulli numbers

Let `χ` be a primitive Dirichlet character modulo `N` and `n` a positive integer. The number
`B_{n,χ} / n` is an algebraic integer if two different primes divide `N`. If `N` is an odd prime
`p`, then `p B_{n,χ}` is an algebraic integer. If `N` is a higher power of `p`, then
`(1 - χ(1 + p)) B_{n,χ} / n` is one.

Original citation: Carlitz, Arithmetic properties of generalized Bernoulli numbers.
See more: Zhang, Analogs of Dirichlet L-functions in chromatic homotopy theory, arXiv:1910.14582,
Theorem 1.1.8 (after Carlitz, 1959).

## Main results

* `ComplementaryLemmas.GeneralizedBernoulli.isIntegral_bernoulli_div`: the case of two primes.
* `ComplementaryLemmas.GeneralizedBernoulli.isIntegral_prime_mul_bernoulli`: the case of an odd prime.
* `ComplementaryLemmas.GeneralizedBernoulli.isIntegral_one_sub_mul_bernoulli_div`: the case of a higher
  power of an odd prime.
-/

open Finset

namespace ComplementaryLemmas.GeneralizedBernoulli

/-- A number is an algebraic integer if its multiples by two coprime integers are. -/
theorem isIntegral_of_coprime {a b : ℕ} (h : a.Coprime b) {z : ℂ} (ha : IsIntegral ℤ (a * z))
    (hb : IsIntegral ℤ (b * z)) : IsIntegral ℤ z := by
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.2 h
  have huv' : (u : ℂ) * a + v * b = 1 := by exact_mod_cast huv
  have e : z = u * (a * z) + v * (b * z) := by linear_combination -z * huv'
  rw [e]
  exact ((isIntegral_intCast u).mul ha).add ((isIntegral_intCast v).mul hb)

/-- The complex numbers that become algebraic integers after multiplication with a power of `m`. -/
def integralAway (m : ℕ) : Subring ℂ where
  carrier := {z | ∃ k : ℕ, IsIntegral ℤ ((m ^ k : ℕ) * z)}
  mul_mem' := by
    rintro a b ⟨k, hk⟩ ⟨l, hl⟩
    refine ⟨k + l, ?_⟩
    rw [pow_add, Nat.cast_mul, mul_mul_mul_comm]
    exact hk.mul hl
  one_mem' := ⟨0, by simpa using isIntegral_one⟩
  add_mem' := by
    rintro a b ⟨k, hk⟩ ⟨l, hl⟩
    refine ⟨k + l, ?_⟩
    have e : ((m ^ (k + l) : ℕ) : ℂ) * (a + b) =
        (m ^ l : ℕ) * ((m ^ k : ℕ) * a) + (m ^ k : ℕ) * ((m ^ l : ℕ) * b) := by
      push_cast
      ring
    rw [e]
    exact ((isIntegral_natCast _).mul hk).add ((isIntegral_natCast _).mul hl)
  zero_mem' := ⟨0, by simpa using isIntegral_zero⟩
  neg_mem' := by
    rintro a ⟨k, hk⟩
    exact ⟨k, by rw [mul_neg]; exact hk.neg⟩

/-- The inverse of `m` becomes an integer after multiplication with `m`. -/
theorem inv_mem_integralAway {m : ℕ} (hm : m ≠ 0) : (m : ℂ)⁻¹ ∈ integralAway m :=
  ⟨1, by rw [pow_one, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hm)]; exact isIntegral_one⟩

variable {N : ℕ} {χ : DirichletCharacter ℂ N}

/-- The values of a Dirichlet character are algebraic integers. -/
theorem isIntegral_apply [NeZero N] (χ : DirichletCharacter ℂ N) (j : ZMod N) :
    IsIntegral ℤ (χ j) := by
  by_cases hj : IsUnit j
  · obtain ⟨u, rfl⟩ := hj
    refine IsIntegral.of_pow (Fintype.card_pos (α := (ZMod N)ˣ)) ?_
    rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
    exact isIntegral_one
  · rw [χ.map_nonunit hj]
    exact isIntegral_zero

/-- The values of a Dirichlet character lie in the rings `integralAway m`. -/
theorem apply_mem_integralAway [NeZero N] (χ : DirichletCharacter ℂ N) (m : ℕ) (j : ZMod N) :
    χ j ∈ integralAway m :=
  ⟨0, by simpa using isIntegral_apply χ j⟩

variable [NeZero N] {n : ℕ}

/-- **Carlitz's theorem** for two primes: `B_{n,χ} / n` is an algebraic integer. -/
theorem isIntegral_bernoulli_div (hχ : χ.IsPrimitive) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hpN : p ∣ N) (hqN : q ∣ N) (hn : n ≠ 0) : IsIntegral ℤ (χ.bernoulli n / n) := by
  obtain ⟨k, hk⟩ := bernoulli_div_mem hχ (apply_mem_integralAway χ p) hpN hp.ne_one
    (inv_mem_integralAway hp.ne_zero) hn
  obtain ⟨l, hl⟩ := bernoulli_div_mem hχ (apply_mem_integralAway χ q) hqN hq.ne_one
    (inv_mem_integralAway hq.ne_zero) hn
  exact isIntegral_of_coprime (((Nat.coprime_primes hp hq).2 hpq).pow k l) hk hl

omit [NeZero N] in
/-- The powers of `1 + p`, for an odd prime `p`: the power of `p` that divides `(1 + p) ^ n - 1`. -/
theorem exists_one_add_pow_eq {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (hn : n ≠ 0) :
    ∃ v u w : ℕ, u.Coprime p ∧ n = p ^ v * w ∧ (1 + p) ^ n = 1 + p ^ (v + 1) * u := by
  have : Fact p.Prime := ⟨hp⟩
  have hpos := hp.pos
  have hndvd : ¬ p ∣ 1 + p := fun h =>
    hp.ne_one (Nat.dvd_one.1 ((Nat.dvd_add_left dvd_rfl).1 h))
  have hlt : 1 < (1 + p) ^ n := Nat.one_lt_pow hn (by lia)
  have hlte := padicValNat.pow_sub_pow (hp.odd_of_ne_two h2) (x := 1 + p) (y := 1) (by lia)
    (by simp) hndvd hn
  rw [one_pow, Nat.add_sub_cancel_left, padicValNat_self] at hlte
  obtain ⟨e, u, hu, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Nat.sub_ne_zero_of_lt hlt) p hp.ne_one
  obtain ⟨v, w, hw, hv⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
  have hval : ∀ {e u : ℕ}, ¬ p ∣ u → padicValNat p (p ^ e * u) = e := fun {e u} hu => by
    have hu0 : u ≠ 0 := by
      rintro rfl
      exact hu (dvd_zero p)
    rw [padicValNat.mul (pow_ne_zero _ hp.ne_zero) hu0, padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd hu, add_zero]
  have hev : e = v + 1 := by
    rw [he, hval hu, add_comm] at hlte
    rw [hlte]
    nth_rw 1 [hv]
    rw [hval hw]
  exact ⟨v, u, w, ((Nat.Prime.coprime_iff_not_dvd hp).2 hu).symm, hv, by rw [← hev, ← he]; lia⟩

/-- **Carlitz's theorem** for an odd prime conductor `p`: `p B_{n,χ}` is an algebraic integer. -/
theorem isIntegral_prime_mul_bernoulli (hχ : χ.IsPrimitive) (hN : N.Prime) (h2 : N ≠ 2)
    (hn : n ≠ 0) : IsIntegral ℤ (N * χ.bernoulli n) := by
  have hcop : (1 + N).Coprime N := by simp
  obtain ⟨k, hk⟩ := bernoulli_div_mem hχ (apply_mem_integralAway χ N) dvd_rfl hN.ne_one
    (inv_mem_integralAway hN.ne_zero) hn
  obtain ⟨l, hl⟩ := one_sub_mul_bernoulli_div_mem hN.ne_one (apply_mem_integralAway χ (1 + N))
    (by lia) hcop (inv_mem_integralAway (by lia)) hn
  have hval : χ ((1 + N : ℕ) : ZMod N) = 1 := by simp
  obtain ⟨v, u, w, hu, hv, hpow⟩ := exists_one_add_pow_eq hN h2 hn
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  set y := χ.bernoulli n / n with hy
  have h1 : IsIntegral ℤ ((N : ℂ) ^ (v + 1) * y) := by
    refine isIntegral_of_coprime (a := (1 + N) ^ l * u) (b := N ^ k) ?_ ?_ ?_
    · exact (Nat.Coprime.mul_left (hcop.pow_left l) hu).pow_right k
    · have := hl.neg
      rw [hval, one_mul, ← Nat.cast_pow (1 + N) n, hpow] at this
      convert this using 1
      push_cast
      ring
    · rw [mul_left_comm]
      exact ((isIntegral_natCast N).pow _).mul hk
  have e : N * χ.bernoulli n = w * ((N : ℂ) ^ (v + 1) * y) := by
    have hv' : (n : ℂ) = N ^ v * w := by exact_mod_cast hv
    rw [← mul_div_cancel₀ (χ.bernoulli n) hn', ← hy, hv']
    ring
  rw [e]
  exact (isIntegral_natCast w).mul h1

omit [NeZero N] in
/-- For a root of unity `z` with `z ^ (p ^ s) = 1`, the number `(1 - z) ^ (p ^ s)` is a multiple of
the odd prime `p`. -/
theorem exists_one_sub_pow_eq {p s : ℕ} (hp : p.Prime) (h2 : p ≠ 2) {z : ℂ} (hz : z ^ p ^ s = 1) :
    ∃ r, IsIntegral ℤ r ∧ (1 - z) ^ p ^ s = p * r := by
  have hzint : IsIntegral ℤ z := IsIntegral.of_pow (pow_pos hp.pos s) (hz ▸ isIntegral_one)
  obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq hp (1 : integralClosure ℤ ℂ) (-⟨z, hzint⟩) s
  refine ⟨-z * r, hzint.neg.mul r.2, ?_⟩
  have := congrArg (Subtype.val) hr
  push_cast at this
  rw [sub_eq_add_neg, this, ((hp.odd_of_ne_two h2).pow).neg_pow, hz, one_pow]
  ring

omit [NeZero N] in
/-- An odd prime `p` is the product of `1 - z`, for a root of unity `z ≠ 1` of order a power of `p`,
and an algebraic integer of which some power is a multiple of `p`. -/
theorem exists_one_sub_mul_eq {p s : ℕ} (hp : p.Prime) (h2 : p ≠ 2) {z : ℂ} (hz : z ^ p ^ s = 1)
    (hz1 : z ≠ 1) : ∃ g r, IsIntegral ℤ g ∧ IsIntegral ℤ r ∧ (1 - z) * g = p ∧
      ∃ m : ℕ, g ^ m = p * r := by
  obtain ⟨t, ht, hord⟩ := (Nat.dvd_prime_pow hp).1 (orderOf_dvd_of_pow_eq_one hz)
  have hprim : IsPrimitiveRoot z (p ^ t) := hord ▸ IsPrimitiveRoot.orderOf z
  obtain ⟨t, rfl⟩ : ∃ k, t = k + 1 := Nat.exists_eq_succ_of_ne_zero fun h => hz1 (by
    rw [h, pow_zero, orderOf_eq_one_iff] at hord
    exact hord)
  have hpos : 0 < p ^ (t + 1) := pow_pos hp.pos _
  have hp2 : 2 < p := lt_of_le_of_ne hp.two_le h2.symm
  have hinv : z⁻¹ ≠ z := fun h => by
    have hz2 : z ^ 2 = 1 := by
      rw [sq]
      nth_rw 1 [← h]
      exact inv_mul_cancel₀ (hprim.ne_zero hpos.ne')
    have h1 := Nat.le_of_dvd two_pos (hprim.dvd_of_pow_eq_one _ hz2)
    have h3 : p ^ 1 ≤ p ^ (t + 1) := Nat.pow_le_pow_right hp.pos (by lia)
    lia
  have hprod : ∏ w ∈ primitiveRoots (p ^ (t + 1)) ℂ, (1 - w) = p := by
    have : Fact p.Prime := ⟨hp⟩
    have h := Polynomial.eval_one_cyclotomic_prime_pow (R := ℂ) (p := p) t
    rw [Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hprim, Polynomial.eval_prod] at h
    simpa using h
  have hzmem : z ∈ primitiveRoots (p ^ (t + 1)) ℂ := (mem_primitiveRoots hpos).2 hprim
  have hz'mem : z⁻¹ ∈ (primitiveRoots (p ^ (t + 1)) ℂ).erase z :=
    mem_erase.2 ⟨hinv, (mem_primitiveRoots hpos).2 hprim.inv⟩
  rw [← mul_prod_erase _ _ hzmem, ← mul_prod_erase _ _ hz'mem] at hprod
  set h := ∏ w ∈ ((primitiveRoots (p ^ (t + 1)) ℂ).erase z).erase z⁻¹, (1 - w) with hh
  have hhint : IsIntegral ℤ h := IsIntegral.prod _ fun w hw => by
    have hw' := (mem_primitiveRoots hpos).1 (mem_of_mem_erase (mem_of_mem_erase hw))
    exact isIntegral_one.sub (hw'.isIntegral hpos)
  obtain ⟨r, hr, hr'⟩ := exists_one_sub_pow_eq (s := t + 1) hp h2 hprim.inv.pow_eq_one
  refine ⟨(1 - z⁻¹) * h, r * h ^ p ^ (t + 1), ?_, hr.mul (hhint.pow _), hprod, p ^ (t + 1), ?_⟩
  · exact (isIntegral_one.sub (hprim.inv.isIntegral hpos)).mul hhint
  · rw [mul_pow, hr', mul_assoc]

/-- **Carlitz's theorem** for a power of an odd prime `p` as conductor: the number
`(1 - χ(1 + p)) B_{n,χ} / n` is an algebraic integer. -/
theorem isIntegral_one_sub_mul_bernoulli_div (hχ : χ.IsPrimitive) {p k : ℕ} (hp : p.Prime)
    (h2 : p ≠ 2) (hN : N = p ^ (k + 1)) (hn : n ≠ 0) :
    IsIntegral ℤ ((1 - χ (1 + p)) * (χ.bernoulli n / n)) := by
  have hpN : p ∣ N := hN ▸ dvd_pow_self p k.succ_ne_zero
  have hcop : (1 + p).Coprime p := by simp
  have hcopN : (1 + p).Coprime N := hN ▸ hcop.pow_right (k + 1)
  have hN1 : N ≠ 1 := fun h => hp.ne_one (Nat.dvd_one.1 (h ▸ hpN))
  obtain ⟨a, ha⟩ := bernoulli_div_mem hχ (apply_mem_integralAway χ p) hpN hp.ne_one
    (inv_mem_integralAway hp.ne_zero) hn
  obtain ⟨l, hl⟩ := one_sub_mul_bernoulli_div_mem hN1 (apply_mem_integralAway χ (1 + p))
    (by lia) hcopN (inv_mem_integralAway (by lia)) hn
  obtain ⟨v, u, w, -, -, hpow⟩ := exists_one_add_pow_eq hp h2 hn
  set y := χ.bernoulli n / n with hy
  set z := χ (1 + p) with hz
  have hzint : IsIntegral ℤ z := isIntegral_apply χ _
  have hz1 : z ^ p ^ k = 1 := by
    have h1 : (1 + p : ZMod N) ^ p ^ k = 1 := by
      have h := dvd_sub_pow_of_dvd_sub (R := ℤ) (p := p) (a := 1 + p) (b := 1) (by simp) k
      have h' : ((N : ℤ) : ZMod N) ∣ (((1 + p : ℤ) ^ p ^ k - 1 ^ p ^ k : ℤ) : ZMod N) := by
        refine Int.cast_dvd_cast _ _ ?_
        rw [hN]
        exact_mod_cast h
      rw [Int.cast_natCast, ZMod.natCast_self, zero_dvd_iff] at h'
      push_cast at h'
      rwa [one_pow, sub_eq_zero] at h'
    rw [hz, ← map_pow, h1, map_one]
  by_cases hz' : z = 1
  · rw [hz', sub_self, zero_mul]
    exact isIntegral_zero
  obtain ⟨g, r, hg, hr, hgp, m, hm⟩ := exists_one_sub_mul_eq hp h2 hz1 hz'
  set x := z * g * (p ^ v * u : ℕ) with hx
  have hxint : IsIntegral ℤ x := (hzint.mul hg).mul (isIntegral_natCast _)
  set Y := ((1 + p) ^ l : ℕ) * ((1 - z) * y) with hY
  have h1 : IsIntegral ℤ ((1 - x) * Y) := by
    have e : (1 - x) * Y = ((1 + p) ^ l : ℕ) *
        ((1 - χ ((1 + p : ℕ) : ZMod N) * ((1 + p : ℕ) : ℂ) ^ n) * y) := by
      rw [← Nat.cast_pow (1 + p) n, hpow, Nat.cast_add 1 p, Nat.cast_one, ← hz, hx, hY]
      push_cast
      linear_combination -((1 + p : ℂ) ^ l) * y * z * (p ^ v * u) * hgp
    rw [e]
    exact hl
  have h2' : IsIntegral ℤ ((p ^ a : ℕ) * Y) := by
    have e : (p ^ a : ℕ) * Y = ((1 + p) ^ l : ℕ) * (1 - z) * ((p ^ a : ℕ) * y) := by
      rw [hY]
      ring
    rw [e]
    exact ((isIntegral_natCast _).mul (isIntegral_one.sub hzint)).mul ha
  have h3 : IsIntegral ℤ Y := by
    have hxm : x ^ (m * a) = (p ^ a : ℕ) * (z ^ m * r * (p ^ v * u : ℕ) ^ m) ^ a := by
      rw [pow_mul, hx, mul_pow (z * g), mul_pow z, hm]
      push_cast
      ring
    have e : Y = (∑ i ∈ range (m * a), x ^ i) * ((1 - x) * Y) +
        (z ^ m * r * (p ^ v * u : ℕ) ^ m) ^ a * ((p ^ a : ℕ) * Y) := by
      linear_combination Y * geom_sum_mul x (m * a) + Y * hxm
    rw [e]
    exact ((IsIntegral.sum _ fun i _ => hxint.pow i).mul h1).add
      (((((hzint.pow m).mul hr).mul ((isIntegral_natCast _).pow m)).pow a).mul h2')
  refine isIntegral_of_coprime (hcop.pow l a) h3 ?_
  rw [mul_left_comm]
  exact (isIntegral_one.sub hzint).mul ha

end ComplementaryLemmas.GeneralizedBernoulli
