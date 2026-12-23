import Canon.AlgebraicGeometry.Group.PDivisible.Deformation
import Mathlib.Data.Nat.Multiplicity
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.DividedPowers.Padic
import Mathlib.RingTheory.DividedPowers.RatAlgebra

open Nat

namespace DividedPowers

section General

variable {A : Type*} [CommSemiring A] {I : Ideal A} (hI : DividedPowers I)

/-- `I^[0] = A`: the empty product `1` has total degree `0`.
Catalogue: nt-def-pd-nilpotent. -/
theorem filtration_zero : hI.filtration 0 = ⊤ := by
  unfold filtration
  exact (Ideal.eq_top_iff_one _).2 (Ideal.subset_span ⟨0, by simp, Nat.zero_le _, by simp⟩)

/-- The divided-power filtration is decreasing: `I^[n+1] ⊆ I^[n]`.
Catalogue: nt-def-pd-nilpotent. -/
theorem filtration_antitone : Antitone hI.filtration :=
  antitone_nat_of_succ_le fun n => Ideal.span_mono fun _ ⟨s, hs, hn, hx⟩ =>
    ⟨s, hs, (Nat.le_succ n).trans hn, hx⟩

/-- `I^[n] · I ⊆ I^[n+1]` (helper: multiply a generator by `x = x^[1]`). -/
theorem filtration_mul_le (n : ℕ) : hI.filtration n * I ≤ hI.filtration (n + 1) := by
  rw [show hI.filtration n * I = hI.filtration n * Ideal.span (I : Set A) by
    rw [Ideal.span_eq]]
  unfold filtration
  rw [Ideal.span_mul_span']
  refine Ideal.span_le.2 ?_
  rintro _ ⟨_, ⟨s, hs, hn, rfl⟩, y, hy, rfl⟩
  refine Ideal.subset_span ⟨(1, y) ::ₘ s, fun q hq => ?_, ?_, ?_⟩
  · rcases Multiset.mem_cons.1 hq with rfl | hq
    exacts [hy, hs q hq]
  · simp only [Multiset.map_cons, Multiset.sum_cons]
    omega
  · simp only [Multiset.map_cons, Multiset.prod_cons, hI.dpow_one hy]
    exact mul_comm _ _

/-- `I^n ⊆ I^[n]`: a product `x₁ ⋯ xₙ = x₁^[1] ⋯ xₙ^[1]` has total degree `n`. Hence a
PD-nilpotent structure has `I` nilpotent.
Catalogue: nt-def-pd-nilpotent. -/
theorem pow_le_filtration (n : ℕ) : I ^ n ≤ hI.filtration n := by
  induction n with
  | zero => rw [hI.filtration_zero]; exact le_top
  | succ n ih =>
    rw [pow_succ]
    exact (Ideal.mul_mono ih le_rfl).trans (hI.filtration_mul_le n)

/-- `I^[1] = I`.
Catalogue: nt-def-pd-nilpotent. -/
theorem filtration_one : hI.filtration 1 = I := by
  refine le_antisymm ?_ (by simpa using hI.pow_le_filtration 1)
  unfold filtration
  refine Ideal.span_le.2 ?_
  rintro _ ⟨s, hs, hn, rfl⟩
  obtain ⟨q, hq, hq0⟩ : ∃ q ∈ s, q.1 ≠ 0 := by
    by_contra h
    push Not at h
    have : (s.map Prod.fst).sum = 0 := Multiset.sum_eq_zero fun i hi => by
      obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hi
      exact h q hq
    omega
  exact I.mem_of_dvd (Multiset.dvd_prod (Multiset.mem_map_of_mem _ hq))
    (hI.dpow_mem hq0 (hs q hq))

/-- A PD-nilpotent structure is topologically PD-nilpotent for every adic topology.
Catalogue: nt-def-pd-nilpotent. -/
theorem IsPDNilpotent.isTopologicallyPDNilpotent {hI : DividedPowers I} (h : hI.IsPDNilpotent)
    (J : Ideal A) : hI.IsTopologicallyPDNilpotent J := by
  obtain ⟨n, hn⟩ := h
  exact fun m => ⟨n, by rw [hn]; exact bot_le⟩

end General

/-- The zero ideal of `ℤ` with its divided powers is PD-nilpotent (`I^[1] = 0`; note `I^[0] = ℤ`).
Catalogue: nt-def-pd-nilpotent. -/
theorem isPDNilpotent_dividedPowersBot : (dividedPowersBot ℤ).IsPDNilpotent :=
  ⟨1, filtration_one _⟩

/-- The divided powers `xⁿ/n!` on `(p) ⊆ ℤ_p` are not PD-nilpotent: `pⁿ ∈ I^[n]` and `pⁿ ≠ 0`.
Catalogue: nt-def-pd-nilpotent. -/
theorem not_isPDNilpotent_padicInt (p : ℕ) [Fact p.Prime] :
    ¬ (PadicInt.dividedPowers p).IsPDNilpotent := by
  rintro ⟨n, hn⟩
  have h : (p : ℤ_[p]) ^ n ∈ (PadicInt.dividedPowers p).filtration n :=
    (PadicInt.dividedPowers p).pow_le_filtration n
      (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) n)
  rw [hn, Ideal.mem_bot] at h
  exact pow_ne_zero n (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) h

namespace Sanity

/-- `v₂((2ʲ)!) + 1 = 2ʲ` (Legendre). -/
theorem padicValNat_two_factorial_two_pow (j : ℕ) : padicValNat 2 (2 ^ j)! + 1 = 2 ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', padicValNat_factorial_mul (p := 2)]
    omega

/-- `uniformBell (2ᵃ) (2ᵇ) = (2^{a+b})! / ((2ᵃ)! ((2ᵇ)!)^{2ᵃ})` is odd. -/
theorem not_two_dvd_uniformBell (a b : ℕ) : ¬ 2 ∣ uniformBell (2 ^ a) (2 ^ b) := by
  have h := uniformBell_mul_eq (2 ^ a) (n := 2 ^ b) (pow_ne_zero _ two_ne_zero)
  have hub : uniformBell (2 ^ a) (2 ^ b) ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_mul] at h
    exact factorial_ne_zero _ h.symm
  have hv := congrArg (padicValNat 2) h
  rw [padicValNat.mul (p := 2) (mul_ne_zero hub (pow_ne_zero _ (factorial_ne_zero _)))
    (factorial_ne_zero _), padicValNat.mul (p := 2) hub (pow_ne_zero _ (factorial_ne_zero _)),
    padicValNat.pow (p := 2)] at hv
  have ha := padicValNat_two_factorial_two_pow a
  have hb := padicValNat_two_factorial_two_pow b
  have hab := padicValNat_two_factorial_two_pow (a + b)
  rw [pow_add] at hab
  have e : 2 ^ a * 2 ^ b = 2 ^ a * padicValNat 2 (2 ^ b)! + 2 ^ a := by
    rw [← mul_add_one, hb]
  have h0 : padicValNat 2 (uniformBell (2 ^ a) (2 ^ b)) = 0 := by omega
  rcases padicValNat.eq_zero_iff.1 h0 with h1 | h1 | h1
  · exact absurd h1 (by norm_num)
  · exact absurd h1 hub
  · exact h1

/-- A product `m * n` is a power of two only if `m` is. -/
theorem exists_pow_of_mul_eq_pow {m n c : ℕ} (h : m * n = 2 ^ c) : ∃ k, m = 2 ^ k := by
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Dvd.intro n h)
  exact ⟨k, hk⟩

/-- For `p ≠ 2` and `x ∈ (p) ⊆ ℤ_p`, `p^⌈i/2⌉` divides `γᵢ(x) = xⁱ/i!`: by Legendre,
`(p - 1) v_p(i!) < i` for `i ≠ 0`, so `v_p(i!) ≤ (i - 1)/2`. -/
theorem pow_dvd_dpow_padicInt (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) {x : ℤ_[p]}
    (hx : x ∈ Ideal.span {(p : ℤ_[p])}) (i : ℕ) :
    (p : ℤ_[p]) ^ ((i + 1) / 2) ∣ (PadicInt.dividedPowers p).dpow i x := by
  have hp3 : 3 ≤ p := (Fact.out : p.Prime).two_le.lt_of_ne' hp
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hx
  have hf := (PadicInt.dividedPowers p).factorial_mul_dpow_eq_pow (n := i) hx
  obtain ⟨u, hu⟩ := (pow_padicValNat_dvd : p ^ padicValNat p i ! ∣ i !)
  have hcop : p.Coprime u := by
    refine ((Fact.out : p.Prime).coprime_iff_not_dvd).2 fun ⟨w, hw⟩ => ?_
    refine pow_succ_padicValNat_not_dvd (p := p) (factorial_ne_zero i) ⟨w, ?_⟩
    rw [pow_succ, mul_assoc, ← hw]
    exact hu
  have hunit : IsUnit (u : ℤ_[p]) :=
    PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 hcop)
  set v := padicValNat p i !
  have hv : (i + 1) / 2 + v ≤ i := by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp [v]
    · have h1 : (p - 1) * v < i := sub_one_mul_padicValNat_factorial_lt_of_ne_zero p hi.ne'
      have h2 : 2 * v ≤ (p - 1) * v := Nat.mul_le_mul_right v (by omega)
      omega
  have hp0 : (p : ℤ_[p]) ^ v ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have key : (u : ℤ_[p]) * (PadicInt.dividedPowers p).dpow i (a * p) =
      (p : ℤ_[p]) ^ (i - v) * a ^ i := by
    refine mul_left_cancel₀ hp0 ?_
    rw [← mul_assoc, show (p : ℤ_[p]) ^ v * u = (i ! : ℕ) by rw [hu]; push_cast; rfl, hf,
      ← mul_assoc, ← pow_add, Nat.add_sub_cancel' (by omega), mul_pow, mul_comm]
  rw [← hunit.dvd_mul_left, key]
  exact (pow_dvd_pow _ (by omega)).trans (dvd_mul_right _ _)

namespace ZModFour

open Classical in
/-- The value `γₙ(2) ∈ ℤ/4ℤ` of the divided powers induced from `ℤ₂`, for `n ≥ 1`: `2ⁿ/n!` has
`2`-adic valuation the binary digit sum of `n`, so it is `2` when `n` is a power of `2` and `0`
otherwise. At `n = 0` the value is `0` (the `γ₀ = 1` term is added separately). -/
noncomputable def gammaTwo (n : ℕ) : ZMod 4 := if ∃ k, n = 2 ^ k then 2 else 0

/-- The divided powers on `(2) = {0, 2} ⊆ ℤ/4ℤ`: `γ₀ = 1` on the ideal, `γₙ(0) = 0` and
`γₙ(2) = gammaTwo n` for `n ≥ 1`, `0` off the ideal. -/
noncomputable def zdpow (n : ℕ) (x : ZMod 4) : ZMod 4 :=
  if n = 0 then (if x = 0 ∨ x = 2 then 1 else 0) else if x = 2 then gammaTwo n else 0

/-- The ideal `(2)` of `ℤ/4ℤ` is `{0, 2}`. -/
theorem mem_span_two {x : ZMod 4} : x ∈ Ideal.span {(2 : ZMod 4)} ↔ x = 0 ∨ x = 2 := by
  rw [Ideal.mem_span_singleton']
  constructor
  · rintro ⟨a, rfl⟩
    revert a
    decide
  · rintro (rfl | rfl)
    exacts [⟨0, by decide⟩, ⟨1, by decide⟩]

/-- `gammaTwo n ∈ {0, 2}`. -/
theorem gammaTwo_cases (n : ℕ) : gammaTwo n = 0 ∨ gammaTwo n = 2 := by
  unfold gammaTwo
  split_ifs
  exacts [Or.inr rfl, Or.inl rfl]

/-- Products of two values `gammaTwo` vanish (`2 · 2 = 0`). -/
theorem gammaTwo_mul (m n : ℕ) : gammaTwo m * gammaTwo n = 0 := by
  rcases gammaTwo_cases m with h | h <;> rcases gammaTwo_cases n with h' | h' <;>
    rw [h, h'] <;> decide

/-- `gammaTwo n + gammaTwo n = 0`. -/
theorem gammaTwo_add_self (n : ℕ) : gammaTwo n + gammaTwo n = 0 := by
  rcases gammaTwo_cases n with h | h <;> rw [h] <;> decide

/-- `gammaTwo 0 = 0`. -/
theorem gammaTwo_zero : gammaTwo 0 = 0 := by
  unfold gammaTwo
  rw [if_neg]
  rintro ⟨k, hk⟩
  exact pow_ne_zero k two_ne_zero hk.symm

/-- `gammaTwo (2ᵏ) = 2`. -/
theorem gammaTwo_two_pow (k : ℕ) : gammaTwo (2 ^ k) = 2 := if_pos ⟨k, rfl⟩

/-- `gammaTwo n = 0` when `n` is not a power of two. -/
theorem gammaTwo_of_not (n : ℕ) (h : ¬ ∃ k, n = 2 ^ k) : gammaTwo n = 0 := if_neg h

/-- `γₙ(0) = [n = 0]`. -/
theorem zdpow_zero_right (n : ℕ) : zdpow n 0 = if n = 0 then 1 else 0 := by
  have h02 : (0 : ZMod 4) ≠ 2 := by decide
  unfold zdpow
  by_cases hn : n = 0 <;> simp [hn, h02]

/-- `γₙ(2) = γₙ(0) + gammaTwo n`. -/
theorem zdpow_two_right (n : ℕ) : zdpow n 2 = zdpow n 0 + gammaTwo n := by
  rw [zdpow_zero_right]
  unfold zdpow
  by_cases hn : n = 0
  · simp [hn, gammaTwo_zero]
  · simp [hn]

/-- Summing `γ_a(0) f(b)` over `a + b = n` picks out `f n`. -/
theorem sum_zdpow_zero_mul (f : ℕ → ZMod 4) (n : ℕ) :
    ∑ q ∈ Finset.antidiagonal n, zdpow q.1 0 * f q.2 = f n := by
  rw [Finset.sum_eq_single_of_mem (0, n) (Finset.mem_antidiagonal.2 (zero_add n))]
  · simp [zdpow_zero_right]
  · rintro ⟨a, b⟩ hab hne
    rw [Finset.mem_antidiagonal] at hab
    have ha : a ≠ 0 := by
      rintro rfl
      exact hne (Prod.ext rfl (by simpa using hab))
    simp [zdpow_zero_right, ha]

/-- Summing `f(a) γ_b(0)` over `a + b = n` picks out `f n`. -/
theorem sum_mul_zdpow_zero (f : ℕ → ZMod 4) (n : ℕ) :
    ∑ q ∈ Finset.antidiagonal n, f q.1 * zdpow q.2 0 = f n := by
  rw [Finset.sum_eq_single_of_mem (n, 0) (Finset.mem_antidiagonal.2 (add_zero n))]
  · simp [zdpow_zero_right]
  · rintro ⟨a, b⟩ hab hne
    rw [Finset.mem_antidiagonal] at hab
    have hb : b ≠ 0 := by
      rintro rfl
      exact hne (Prod.ext (by simpa using hab) rfl)
    simp [zdpow_zero_right, hb]

/-- `3ⁿ · 2 = 2` in `ℤ/4ℤ`. -/
theorem three_pow_mul_two (n : ℕ) : (3 : ZMod 4) ^ n * 2 = 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_assoc, show (3 : ZMod 4) * 2 = 2 by decide, ih]

/-- The divided power structure on `(2) ⊆ ℤ/4ℤ` induced from `(2) ⊆ ℤ₂`. -/
noncomputable def dividedPowers : DividedPowers (Ideal.span {(2 : ZMod 4)}) where
  dpow := zdpow
  dpow_null {n x} hx := by
    rw [mem_span_two] at hx
    push Not at hx
    unfold zdpow
    simp [hx.1, hx.2]
  dpow_zero {x} hx := by
    unfold zdpow
    simp [mem_span_two.1 hx]
  dpow_one {x} hx := by
    rcases mem_span_two.1 hx with rfl | rfl
    · simp [zdpow_zero_right]
    · rw [zdpow_two_right, zdpow_zero_right, if_neg one_ne_zero, zero_add]
      exact gammaTwo_two_pow 0
  dpow_mem {n x} hn hx := by
    rw [mem_span_two]
    unfold zdpow
    rw [if_neg hn]
    split_ifs
    exacts [gammaTwo_cases n, Or.inl rfl]
  dpow_add {n x y} hx hy := by
    rcases mem_span_two.1 hx with rfl | rfl <;> rcases mem_span_two.1 hy with rfl | rfl
    · rw [add_zero]
      exact (sum_zdpow_zero_mul (fun b => zdpow b 0) n).symm
    · rw [zero_add]
      exact (sum_zdpow_zero_mul (fun b => zdpow b 2) n).symm
    · rw [add_zero]
      exact (sum_mul_zdpow_zero (fun a => zdpow a 2) n).symm
    · have key : ∀ a b : ℕ, zdpow a 2 * zdpow b 2 =
          zdpow a 0 * zdpow b 0 + zdpow a 0 * gammaTwo b + gammaTwo a * zdpow b 0 := by
        intro a b
        rw [zdpow_two_right a, zdpow_two_right b]
        linear_combination gammaTwo_mul a b
      simp_rw [key, Finset.sum_add_distrib]
      rw [sum_zdpow_zero_mul (fun b => zdpow b 0), sum_zdpow_zero_mul gammaTwo,
        sum_mul_zdpow_zero gammaTwo, show (2 : ZMod 4) + 2 = 0 by decide, add_assoc,
        gammaTwo_add_self, add_zero]
  dpow_mul {n a x} hx := by
    rcases mem_span_two.1 hx with rfl | rfl
    · rw [mul_zero, zdpow_zero_right]
      split_ifs with hn
      · rw [hn, pow_zero, one_mul]
      · rw [mul_zero]
    · by_cases hn : n = 0
      · subst hn
        have h : a * 2 = 0 ∨ a * 2 = 2 := by
          revert a
          decide
        unfold zdpow
        simp [h]
      · rw [zdpow_two_right, zdpow_zero_right, if_neg hn, zero_add]
        have ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by
          revert a
          decide
        rcases ha with rfl | rfl | rfl | rfl
        · rw [zero_mul, zdpow_zero_right, if_neg hn, zero_pow hn, zero_mul]
        · rw [one_mul, one_pow, one_mul, zdpow_two_right, zdpow_zero_right, if_neg hn, zero_add]
        · rw [show (2 : ZMod 4) * 2 = 0 by decide, zdpow_zero_right, if_neg hn]
          rcases gammaTwo_cases n with h | h <;> rw [h]
          · rw [mul_zero]
          · cases n with
            | zero => exact absurd rfl hn
            | succ k => rw [pow_succ, mul_assoc, show (2 : ZMod 4) * 2 = 0 by decide, mul_zero]
        · rw [show (3 : ZMod 4) * 2 = 2 by decide, zdpow_two_right, zdpow_zero_right,
            if_neg hn, zero_add]
          rcases gammaTwo_cases n with h | h <;> rw [h]
          · rw [mul_zero]
          · rw [three_pow_mul_two]
  mul_dpow {m n x} hx := by
    rcases mem_span_two.1 hx with rfl | rfl
    · simp only [zdpow_zero_right]
      by_cases hm : m = 0 <;> by_cases hn : n = 0 <;> simp [hm, hn]
    · by_cases hm : m = 0
      · subst hm
        simp [zdpow_two_right 0, zdpow_zero_right 0, gammaTwo_zero]
      by_cases hn : n = 0
      · subst hn
        simp [zdpow_two_right 0, zdpow_zero_right 0, gammaTwo_zero]
      have hmn : m + n ≠ 0 := by omega
      simp only [zdpow_two_right, zdpow_zero_right, hm, hn, hmn, ↓reduceIte, zero_add,
        gammaTwo_mul]
      by_cases h : ∃ k, m + n = 2 ^ k
      · obtain ⟨k, hk⟩ := h
        rw [hk, gammaTwo_two_pow]
        obtain ⟨c, hc⟩ := Nat.Prime.dvd_choose_pow (n := k) (k := m) Nat.prime_two hm
          (by omega)
        have h4 : (4 : ZMod 4) = 0 := by decide
        rw [hc]
        push_cast
        linear_combination (-(c : ZMod 4)) * h4
      · rw [gammaTwo_of_not _ h, mul_zero]
  dpow_comp {m n x} hn hx := by
    rcases mem_span_two.1 hx with rfl | rfl
    · rw [zdpow_zero_right n, if_neg hn, zdpow_zero_right, zdpow_zero_right]
      by_cases hm : m = 0
      · subst hm
        simp [uniformBell_zero_left]
      · rw [if_neg hm, if_neg (mul_ne_zero hm hn), mul_zero]
    · rw [zdpow_two_right n, zdpow_zero_right n, if_neg hn, zero_add]
      by_cases hm : m = 0
      · subst hm
        rw [uniformBell_zero_left, zero_mul, Nat.cast_one, one_mul]
        rcases gammaTwo_cases n with h | h <;>
          simp [h, zdpow_zero_right, zdpow_two_right, gammaTwo_zero]
      rw [zdpow_two_right (m * n), zdpow_zero_right (m * n), if_neg (mul_ne_zero hm hn),
        zero_add]
      by_cases hn2 : ∃ b, n = 2 ^ b
      · obtain ⟨b, rfl⟩ := hn2
        rw [gammaTwo_two_pow, zdpow_two_right, zdpow_zero_right, if_neg hm, zero_add]
        by_cases hm2 : ∃ a, m = 2 ^ a
        · obtain ⟨a, rfl⟩ := hm2
          rw [← pow_add, gammaTwo_two_pow, gammaTwo_two_pow]
          obtain ⟨c, hc⟩ : Odd (uniformBell (2 ^ a) (2 ^ b)) :=
            Nat.odd_iff.2 (Nat.two_dvd_ne_zero.1 (not_two_dvd_uniformBell a b))
          have h4 : (4 : ZMod 4) = 0 := by decide
          rw [hc]
          push_cast
          linear_combination (-(c : ZMod 4)) * h4
        · have h : ¬ ∃ k, m * 2 ^ b = 2 ^ k := fun ⟨k, hk⟩ =>
            hm2 (exists_pow_of_mul_eq_pow hk)
          rw [gammaTwo_of_not _ hm2, gammaTwo_of_not _ h, mul_zero]
      · have h : ¬ ∃ k, m * n = 2 ^ k := fun ⟨k, hk⟩ =>
          hn2 (exists_pow_of_mul_eq_pow ((mul_comm n m).trans hk))
        rw [gammaTwo_of_not _ hn2, gammaTwo_of_not _ h, mul_zero, zdpow_zero_right, if_neg hm]

/-- The divided powers of `dividedPowers` are `zdpow`. -/
theorem dividedPowers_dpow : dividedPowers.dpow = zdpow := rfl

end ZModFour

end Sanity

open DividedPowers.Sanity.ZModFour in
/-- The ideal `I = (2)` of `ℤ/4ℤ`, with the divided powers induced from `ℤ₂`, has `I² = 0` and
`γ₃ = 0` on `I`, but is not PD-nilpotent: `γ_{2ⁿ}(2) = 2 ∈ I^[n]` for every `n`. Neither
nilpotence of `I` nor the vanishing of a single `γₖ` on `I` implies PD-nilpotence.
Catalogue: nt-def-pd-nilpotent. -/
theorem sq_eq_bot_and_not_isPDNilpotent_zmodFour :
    Ideal.span {(2 : ZMod 4)} ^ 2 = ⊥ ∧
      (∀ x ∈ Ideal.span {(2 : ZMod 4)}, dividedPowers.dpow 3 x = 0) ∧
      ¬ dividedPowers.IsPDNilpotent := by
  refine ⟨?_, fun x hx => ?_, ?_⟩
  · rw [Ideal.span_singleton_pow, Ideal.span_singleton_eq_bot]
    decide
  · have h3 : ¬ ∃ k, 3 = 2 ^ k := by
      rintro ⟨k, hk⟩
      rcases k with _ | _ | k
      · simp at hk
      · simp at hk
      · rw [pow_succ, pow_succ] at hk
        omega
    rw [dividedPowers_dpow]
    rcases mem_span_two.1 hx with rfl | rfl
    · rw [zdpow_zero_right, if_neg (show (3 : ℕ) ≠ 0 by norm_num)]
    · rw [zdpow_two_right, zdpow_zero_right, if_neg (show (3 : ℕ) ≠ 0 by norm_num),
        gammaTwo_of_not _ h3, add_zero]
  · rintro ⟨n, hn⟩
    have h : (2 : ZMod 4) ∈ dividedPowers.filtration n := by
      unfold filtration
      refine Ideal.subset_span ⟨{(2 ^ n, 2)}, fun q hq => ?_, ?_, ?_⟩
      · rw [Multiset.mem_singleton] at hq
        subst hq
        exact Ideal.mem_span_singleton_self _
      · rw [Multiset.map_singleton, Multiset.sum_singleton]
        exact Nat.lt_two_pow_self.le
      · simp only [Multiset.map_singleton, Multiset.prod_singleton, dividedPowers_dpow]
        rw [zdpow_two_right, zdpow_zero_right, if_neg (pow_ne_zero n two_ne_zero), zero_add,
          gammaTwo_two_pow]
    rw [hn, Ideal.mem_bot] at h
    exact absurd h (by decide)

/-- Over a `ℚ`-algebra, the divided powers `xⁿ/n!` on an ideal `I` are topologically PD-nilpotent
for the `I`-adic topology, since `I^[n] ⊆ Iⁿ` there.
Catalogue: nt-def-pd-nilpotent. -/
theorem isTopologicallyPDNilpotent_ratAlgebra {R : Type*} [CommRing R] [Algebra ℚ R]
    (I : Ideal R) [DecidablePred (· ∈ I)] :
    (RatAlgebra.dividedPowers I).IsTopologicallyPDNilpotent I := by
  intro m
  refine ⟨m, ?_⟩
  unfold filtration
  refine Ideal.span_le.2 ?_
  rintro _ ⟨s, hs, hm, rfl⟩
  refine Ideal.pow_le_pow_right hm ?_
  clear hm
  revert hs
  induction s using Multiset.induction_on with
  | empty => intro _; simp
  | cons q s ih =>
    intro hs
    have hq : q.2 ∈ I := hs q (Multiset.mem_cons_self q s)
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, pow_add]
    refine Ideal.mul_mem_mul ?_ (ih fun r hr => hs r (Multiset.mem_cons_of_mem hr))
    rw [RatAlgebra.dpow_apply, if_pos hq]
    exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hq _)

/-- The divided powers on `(2) ⊆ ℤ₂` are not topologically PD-nilpotent for the `2`-adic
topology: `γ_{2ⁿ}(2) = 2^{2ⁿ}/(2ⁿ)!` lies in `I^[n]` and has `2`-adic valuation `1`, so no `I^[n]`
is contained in `(4)` (Brinon–Conrad, Remarks 12.1.6(3)).
Catalogue: nt-def-pd-nilpotent. -/
theorem not_isTopologicallyPDNilpotent_padicInt_two :
    ¬ (PadicInt.dividedPowers 2).IsTopologicallyPDNilpotent
      (Ideal.span {((2 : ℕ) : ℤ_[2])}) := by
  intro h
  obtain ⟨n, hn⟩ := h 2
  have hmem : ((2 : ℕ) : ℤ_[2]) ∈ Ideal.span {((2 : ℕ) : ℤ_[2])} :=
    Ideal.mem_span_singleton_self _
  have hg : (PadicInt.dividedPowers 2).dpow (2 ^ n) ((2 : ℕ) : ℤ_[2]) ∈
      (PadicInt.dividedPowers 2).filtration n := by
    unfold filtration
    refine Ideal.subset_span ⟨{(2 ^ n, ((2 : ℕ) : ℤ_[2]))}, fun q hq => ?_, ?_, ?_⟩
    · rw [Multiset.mem_singleton] at hq
      subst hq
      exact hmem
    · rw [Multiset.map_singleton, Multiset.sum_singleton]
      exact Nat.lt_two_pow_self.le
    · rw [Multiset.map_singleton, Multiset.prod_singleton]
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1
    (show (PadicInt.dividedPowers 2).dpow (2 ^ n) ((2 : ℕ) : ℤ_[2]) ∈
        Ideal.span {((2 : ℕ) : ℤ_[2]) ^ 2} by
      rw [← Ideal.span_singleton_pow]
      exact hn hg)
  have hf := (PadicInt.dividedPowers 2).factorial_mul_dpow_eq_pow (n := 2 ^ n) hmem
  obtain ⟨u, hu⟩ := (pow_padicValNat_dvd : 2 ^ padicValNat 2 (2 ^ n)! ∣ (2 ^ n)!)
  have hv := Sanity.padicValNat_two_factorial_two_pow n
  rw [← hc, hu] at hf
  generalize padicValNat 2 (2 ^ n)! = v at hf hv
  rw [← hv] at hf
  push_cast at hf
  have h0 : (2 : ℤ_[2]) ^ v * 2 * (2 * (u * c) - 1) = 0 := by
    linear_combination hf
  have h2 : (2 : ℤ_[2]) ^ v * 2 ≠ 0 := mul_ne_zero (pow_ne_zero _ two_ne_zero) two_ne_zero
  have hunit : (2 : ℤ_[2]) * (u * c) = 1 :=
    sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left h2)
  have hnu := PadicInt.p_nonunit (p := 2)
  rw [mem_nonunits_iff, Nat.cast_ofNat] at hnu
  exact hnu (IsUnit.of_mul_eq_one _ hunit)

/-- For an odd prime `p`, the divided powers on `(p) ⊆ ℤ_p` are topologically PD-nilpotent for
the `p`-adic topology: `v_p(i!) ≤ (i - 1)/2`, so `γᵢ(x) = xⁱ/i!` is divisible by `p^⌈i/2⌉` for
`x ∈ (p)`, and `I^[2m] ⊆ (p)^m` (Brinon–Conrad, Remarks 12.1.6(3), `p > 2`).
Catalogue: nt-def-pd-nilpotent. -/
theorem isTopologicallyPDNilpotent_padicInt (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    (PadicInt.dividedPowers p).IsTopologicallyPDNilpotent (Ideal.span {(p : ℤ_[p])}) := by
  intro m
  refine ⟨2 * m, ?_⟩
  unfold filtration
  refine Ideal.span_le.2 ?_
  rintro _ ⟨s, hs, hm, rfl⟩
  obtain ⟨k, hk, hdvd⟩ : ∃ k, (s.map Prod.fst).sum ≤ 2 * k ∧ (p : ℤ_[p]) ^ k ∣
      (s.map fun q => (PadicInt.dividedPowers p).dpow q.1 q.2).prod := by
    clear hm
    induction s using Multiset.induction_on with
    | empty => exact ⟨0, by simp, by simp⟩
    | cons q s ih =>
      obtain ⟨k, hk, hdvd⟩ := ih fun r hr => hs r (Multiset.mem_cons_of_mem hr)
      refine ⟨(q.1 + 1) / 2 + k, ?_, ?_⟩
      · rw [Multiset.map_cons, Multiset.sum_cons]
        omega
      · rw [Multiset.map_cons, Multiset.prod_cons, pow_add]
        exact mul_dvd_mul (Sanity.pow_dvd_dpow_padicInt p hp
          (hs q (Multiset.mem_cons_self q s)) q.1) hdvd
  rw [SetLike.mem_coe, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact (pow_dvd_pow _ (by omega)).trans hdvd

end DividedPowers
