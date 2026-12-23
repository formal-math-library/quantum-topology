/-
Rotation words whose surgery relator is primitive.
-/
import Canon.Lemmas.FloerApplications.LensSpace.BergeWords.Basic
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Int.GCD
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Patterns of the short word

For `1 ≤ j < h` and `q h² + 1 = t p` the rotation sequence depends on `t` modulo `h²` alone: there
is a hit at `j` exactly if `j t mod h² < h (t mod h)`.  When this pattern has all gaps equal except
one differing by one, the surgery word is primitive, so the letters commute, and then the exponent
sums make both of them trivial.

## Main definitions

* `FarFloer.BergeWords.pattern`: the sequence modulo `h²`.
* `FarFloer.BergeWords.IsPrimitivePattern`: the surgery word makes the letters commute.

## Main results

* `FarFloer.BergeWords.IsPrimitivePattern.killsBoth`: the words are then trivialising.
-/

namespace FarFloer.BergeWords

/-- The sequence of the short word, read modulo `h²`. -/
def pattern (h : ℕ) (t : ℤ) (j : ℕ) : Bool :=
  decide ((j * t) % (h * h) < h * (t % h))

/-- The sequence with the last letter `m` put at the place `h`. -/
def withLast (e : ℕ → Bool) (h : ℕ) (m : Bool) (j : ℕ) : Bool :=
  if j = h then m else e j

/-- The exponent sum of `X` in a segment. -/
def count (e : ℕ → Bool) (s n : ℕ) : ℤ :=
  (segment (Multiplicative.ofAdd (1 : ℤ)) 1 e s n).toAdd

/-- With some last letter the short word makes the letters commute and contains `t mod h` letters
`X`. -/
def IsPrimitivePattern (h : ℕ) (t : ℤ) : Prop :=
  ∃ m : Bool, (∀ (G : Type) [Group G] (X Y : G),
      segment X Y (withLast (pattern h t) h m) 1 h = 1 → Commute X Y) ∧
    count (withLast (pattern h t) h m) 1 h = t % h

/-- Commuting letters of a word collect. -/
theorem segment_eq_zpow_mul_of_commute {G : Type*} [Group G] {X Y : G} (hc : Commute X Y)
    (e : ℕ → Bool) (s n : ℕ) :
    segment X Y e s n = X ^ count e s n * Y ^ ((n : ℤ) - count e s n) := by
  induction n generalizing s with
  | zero => simp [count]
  | succ n ih =>
    have hstep : count e s (n + 1) = (if e s then 1 else 0) + count e (s + 1) n := by
      rw [count, segment_succ]
      cases e s <;> simp [letter, count]
    rw [segment_succ, ih, hstep]
    cases e s
    · simp only [letter, cond_false, Bool.false_eq_true, if_false, zero_add, Nat.cast_succ]
      rw [← mul_assoc, (hc.symm.zpow_right _).eq, mul_assoc, ← zpow_one_add]
      congr 2
      ring
    · simp only [letter, cond_true, if_true, Nat.cast_succ]
      rw [← mul_assoc, ← zpow_one_add]
      congr 2
      ring

/-- The exponent sum counts the hits. -/
theorem count_eq_card (e : ℕ → Bool) :
    ∀ n, count e 0 n = (((Finset.range n).filter fun i => e i = true).card : ℤ)
  | 0 => rfl
  | n + 1 => by
    rw [count, segment_succ_right, toAdd_mul, ← count, count_eq_card e n, Finset.range_add_one,
      Finset.filter_insert, Nat.zero_add]
    cases h : e n <;> simp [letter]

/-- A full period has `a` hits. -/
theorem count_hit {p q a : ℕ} (hq : Nat.Coprime q p) (ha : a ≤ p) :
    count (hit p q a) 0 p = a := by
  rw [count_eq_card]
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [Nat.le_zero.1 ha]
  congr 1
  have hinj : ∀ i < p, ∀ j < p, i * q % p = j * q % p → i = j := fun i hi j hj h => by
    have := Nat.ModEq.cancel_right_of_coprime (c := q) (by rwa [Nat.gcd_comm]) h
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this
  have himg : (Finset.range p).image (fun i => i * q % p) = Finset.range p := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_range.2 (Nat.mod_lt _ hp)
    · rw [Finset.card_image_of_injOn fun i hi j hj =>
        hinj i (Finset.mem_range.1 hi) j (Finset.mem_range.1 hj)]
  calc ((Finset.range p).filter fun i => hit p q a i = true).card
      = (((Finset.range p).image fun i => i * q % p).filter (· < a)).card := by
        rw [Finset.filter_image, Finset.card_image_of_injOn fun i hi j hj =>
          hinj i (Finset.mem_range.1 (Finset.mem_filter.1 hi).1) j
            (Finset.mem_range.1 (Finset.mem_filter.1 hj).1)]
        simp [hit]
    _ = a := by
        rw [himg, show (Finset.range p).filter (· < a) = Finset.range a from Finset.ext fun x => by
          simp only [Finset.mem_filter, Finset.mem_range]; omega, Finset.card_range]

/-- The value of the pattern from a division by `h` of the residue modulo `h²`. -/
theorem pattern_eq {h j : ℕ} {t N u B : ℤ} (heq : j * t = N * (h * h) + h * u + B) (hu0 : 0 ≤ u)
    (hu : u < h) (hB0 : 0 ≤ B) (hB : B < h) : pattern h t j = decide (u < t % h) := by
  have hM : (j * t) % ((h : ℤ) * h) = h * u + B := by
    rw [heq, show N * ((h : ℤ) * h) + h * u + B = h * u + B + N * ((h : ℤ) * h) by ring,
      Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by positivity)]
    nlinarith
  rw [pattern, hM, decide_eq_decide]
  exact ⟨fun H => by by_contra hcon; nlinarith [not_lt.1 hcon], fun H => by nlinarith⟩

/-- A congruence modulo `h²` keeps the property. -/
theorem IsPrimitivePattern.of_dvd {h : ℕ} {t t' : ℤ} (H : IsPrimitivePattern h t)
    (hd : (h : ℤ) * h ∣ t' - t) : IsPrimitivePattern h t' := by
  obtain ⟨c, hc⟩ := hd
  obtain rfl : t' = t + (h * h) * c := by linarith
  have hp : pattern h (t + (h * h) * c) = pattern h t := funext fun j => by
    rw [pattern, pattern, mul_add, mul_left_comm (j : ℤ), Int.add_mul_emod_self_left, mul_assoc,
      Int.add_mul_emod_self_left]
  rw [IsPrimitivePattern, hp, mul_assoc, Int.add_mul_emod_self_left]
  exact H

/-- Reversing the sign of `t` exchanges the letters. -/
theorem IsPrimitivePattern.neg {h : ℕ} {t : ℤ} (H : IsPrimitivePattern h t)
    (hco : IsCoprime (h : ℤ) t) (hh : 2 ≤ h) : IsPrimitivePattern h (-t) := by
  obtain ⟨m, hcomm, hcount⟩ := H
  have hs0 : t % h ≠ 0 := fun h0 => by
    have := Int.isUnit_iff.1 (hco.isUnit_of_dvd' dvd_rfl (Int.dvd_of_emod_eq_zero h0))
    omega
  have hs : (-t) % (h : ℤ) = h - t % h := by
    have h1 := Int.mul_ediv_add_emod t h
    have h2 := Int.emod_nonneg t (show (h : ℤ) ≠ 0 by omega)
    have h3 := Int.emod_lt_of_pos t (show (0 : ℤ) < h by omega)
    rw [show -t = h - t % h + h * (-(t / h) - 1) by linear_combination h1,
      Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  have he : ∀ j, 1 ≤ j → j < h + 1 →
      withLast (pattern h (-t)) h (!m) j = !withLast (pattern h t) h m j := fun j hj1 hj => by
    unfold withLast
    split
    · rfl
    set M := (j * t) % ((h : ℤ) * h) with hM
    set Q := (j * t) / ((h : ℤ) * h)
    have hhh : (0 : ℤ) < (h : ℤ) * h := by positivity
    have hM0 : 0 ≤ M := Int.emod_nonneg _ hhh.ne'
    have hMh : M < h * h := Int.emod_lt_of_pos _ hhh
    have hdiv : (j * t : ℤ) = h * h * Q + M := (Int.mul_ediv_add_emod _ _).symm
    have hndvd : ¬ (h : ℤ) ∣ j * t := fun hd => by
      have := Int.le_of_dvd (by omega) (hco.dvd_of_dvd_mul_right hd)
      omega
    have hMne : M ≠ 0 := fun h0 => hndvd ⟨h * Q, by rw [hdiv, h0]; ring⟩
    have hneq : M ≠ h * (t % h) := fun h0 => hndvd ⟨h * Q + t % h, by rw [hdiv, h0]; ring⟩
    have hM' : (j * -t : ℤ) % ((h : ℤ) * h) = h * h - M := by
      rw [show (j * -t : ℤ) = h * h - M + h * h * (-Q - 1) by rw [mul_neg, hdiv]; ring,
        Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [pattern, pattern, hM', hs, ← hM, ← decide_not, decide_eq_decide, mul_sub]
    omega
  have hseg : ∀ (G : Type) [Group G] (X Y : G),
      segment X Y (withLast (pattern h (-t)) h (!m)) 1 h =
        segment Y X (withLast (pattern h t) h m) 1 h := fun G _ X Y => by
    exact (segment_congr fun i hi => he _ (by omega) (by omega)).trans segment_not
  refine ⟨!m, fun G _ X Y h1 => (hcomm G Y X (hseg G X Y ▸ h1)).symm, ?_⟩
  rw [count, hseg, segment_eq_zpow_mul_of_commute (Commute.all _ _), hcount, hs]
  simp

/-- If the short word is a primitive pattern the two words kill both letters. -/
theorem IsPrimitivePattern.killsBoth {p q h : ℕ} {t : ℤ} (hh : 2 ≤ h) (hhp : h < p)
    (hqh : (q : ℤ) * h ^ 2 + 1 = t * p) (H : IsPrimitivePattern h t) :
    ∃ a m, 0 < a ∧ a < p ∧ (p : ℤ) ∣ a - q * h ∧ (p : ℤ) ∣ a * h + 1 ∧ KillsBoth p q h a m := by
  obtain ⟨m, hcomm, hcount⟩ := H
  have hs0 : 0 ≤ t % (h : ℤ) := Int.emod_nonneg _ (by omega)
  have hsh : t % (h : ℤ) < h := Int.emod_lt_of_pos _ (by omega)
  set s := t % (h : ℤ) with hs
  have hts : t = h * (t / h) + s := (Int.mul_ediv_add_emod t h).symm
  have hdvd : (h : ℤ) ∣ s * p - 1 := ⟨q * h - (t / h) * p, by
    linear_combination (-1 : ℤ) * hqh - (p : ℤ) * hts⟩
  obtain ⟨a', ha'⟩ := hdvd
  have hspos : 0 < s := lt_of_le_of_ne hs0 fun h0 => by
    rw [← h0, zero_mul, zero_sub] at ha'
    have := Int.eq_one_of_mul_eq_one_right (show (0 : ℤ) ≤ h by omega)
      (show (h : ℤ) * -a' = 1 by linarith)
    omega
  have ha0 : 0 < a' := by
    by_contra hcon
    nlinarith [not_lt.1 hcon, mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ s by omega)
      (show (0 : ℤ) ≤ p by omega)]
  lift a' to ℕ using ha0.le with a
  have hap : a < p := by
    have : (h : ℤ) * a < h * p := by nlinarith
    exact_mod_cast lt_of_mul_lt_mul_left this (by positivity)
  have hah : (p : ℤ) ∣ a * h + 1 := ⟨s, by linarith⟩
  have hcop : IsCoprime (p : ℤ) h := ⟨t, -(q * h), by linear_combination -hqh⟩
  have haq : (p : ℤ) ∣ a - q * h := by
    refine hcop.dvd_of_dvd_mul_right ?_
    have : (p : ℤ) ∣ q * h ^ 2 + 1 := ⟨t, by linarith⟩
    exact (show ((a : ℤ) - q * h) * h = a * h + 1 - (q * h ^ 2 + 1) by ring) ▸ dvd_sub hah this
  refine ⟨a, m, by exact_mod_cast ha0, hap, haq, hah, fun G _ X Y hR hS => ?_⟩
  have hqp : Nat.Coprime q p :=
    Int.isCoprime_iff_nat_coprime.1 (show IsCoprime (q : ℤ) p from
      ⟨-(h : ℤ) ^ 2, t, by linear_combination -hqh⟩)
  -- on `1 ≤ j < h` the sequence is the pattern
  have hpat : ∀ j, 1 ≤ j → j < h → hit p q a j = pattern h t j := fun j hj1 hjh => by
    have hp0 : (0 : ℤ) < p := by omega
    set M := (j * t) % ((h : ℤ) * h) with hM
    set N := (j * t) / ((h : ℤ) * h)
    have hjt : (j * t : ℤ) = h * h * N + M := (Int.mul_ediv_add_emod _ _).symm
    have hhh : (0 : ℤ) < (h : ℤ) * h := by positivity
    have hM0 : 0 ≤ M := Int.emod_nonneg _ hhh.ne'
    have hMh : M < h * h := Int.emod_lt_of_pos _ hhh
    have hr : ((j : ℤ) * q - N * p) * (h * h) = M * p - j := by
      linear_combination (j : ℤ) * hqh + (p : ℤ) * hjt
    have hMne : M ≠ 0 := fun h0 => by
      have hd : (h : ℤ) * h ∣ j * t := ⟨N, by rw [hjt, h0]; ring⟩
      have := Int.le_of_dvd (by omega)
        ((show IsCoprime ((h : ℤ) * h) t from
          ⟨-(q : ℤ), p, by linear_combination -hqh⟩).dvd_of_dvd_mul_right hd)
      nlinarith
    have hrnn : 0 ≤ (j : ℤ) * q - N * p :=
      (mul_nonneg_iff_of_pos_right hhh).1 (by
        nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ M by omega) hp0.le])
    have hrlt : (j : ℤ) * q - N * p < p :=
      lt_of_mul_lt_mul_right (a := (h : ℤ) * h) (by
        nlinarith [mul_le_mul_of_nonneg_right (show M + 1 ≤ h * h by omega) hp0.le]) hhh.le
    have hmod : ((j * q % p : ℕ) : ℤ) = (j : ℤ) * q - N * p := by
      rw [Int.natCast_emod, Nat.cast_mul]
      exact Int.emod_eq_of_lt hrnn hrlt ▸ by
        rw [show (j : ℤ) * q - N * p = (j : ℤ) * q + (-N) * p by ring, Int.add_mul_emod_self_right]
    rw [hit, pattern, decide_eq_decide, ← @Nat.cast_lt ℤ, hmod, ← hM, ← hs]
    constructor
    · intro hlt
      have h1 := mul_lt_mul_of_pos_right hlt hhh
      rw [hr, show (a : ℤ) * (h * h) = h * (h * a) by ring, ← ha'] at h1
      by_contra hcon
      nlinarith [mul_le_mul_of_nonneg_right (not_lt.1 hcon) hp0.le]
    · intro hlt
      refine lt_of_mul_lt_mul_right (a := (h : ℤ) * h) ?_ hhh.le
      rw [hr, show (a : ℤ) * (h * h) = h * (h * a) by ring, ← ha']
      nlinarith [mul_le_mul_of_nonneg_right (show M + 1 ≤ h * s by omega) hp0.le]
  have hS' : segment X Y (withLast (pattern h t) h m) 1 h = 1 := by
    obtain ⟨n, rfl⟩ : ∃ n, h = n + 1 := ⟨h - 1, by omega⟩
    rw [segment_succ_right, segment_congr (f := hit p q a) (t := 1) fun i hi => ?_]
    · rw [withLast, if_pos (by omega)]
      exact hS
    · rw [withLast, if_neg (by omega), hpat _ (by omega) (by omega)]
  have hc : Commute X Y := hcomm G X Y hS'
  rw [segment_eq_zpow_mul_of_commute hc, count_hit hqp hap.le] at hR
  rw [segment_eq_zpow_mul_of_commute hc, hcount] at hS'
  exact eq_one_of_zpow_mul_eq_one (by linarith) hR hS'

end FarFloer.BergeWords
