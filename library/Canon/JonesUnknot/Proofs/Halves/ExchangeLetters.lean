/-
The letters of two crossings that are added to a disc in the other order.
-/
import Canon.JonesUnknot.Proofs.Halves.Exchange
import Canon.JonesUnknot.Proofs.Halves.Words

/-!
# Letters in the other order

Two letters add two crossings on the rim of a disc, one after the other.  If both crossings meet the
disc itself, they can be added in the other order too.  This file calculates the letters for that.

## Main definition

* `RefinedNotions.JonesUnknot.exchangeLetters`: the letters in the other order.

## Main results

* `RefinedNotions.JonesUnknot.Disc.act_act_equiv`: they make the same disc.
* `RefinedNotions.JonesUnknot.isRelation_exchangeLetters`: a relation between words.
-/

namespace RefinedNotions.JonesUnknot

open Disc

/-- The letter for a crossing that meets the `r` arcs from the place `p` of the rim on. -/
def letter (p r b : ℕ) : ℕ := 6 * p + 2 * (r - 1) + b % 2

/-- What the letters `h` and `g`, read one after the other on a disc with `m` arcs on its rim, are
in the other order: two letters, and the picture in which the same disc appears.

The first crossing meets `r` arcs and leaves `n` arcs on the rim, of which the first `4 - r` are its
own.  The second crossing meets the `k` arcs from the place `p` on, and `t` of them lead to the
first crossing, which lies before it if `p + k ≤ n`, otherwise behind it.  In the other order the
second crossing meets only `k - t` arcs, and the first one `r + t`. -/
def exchangeLetters (m h g : ℕ) : Option (ℕ × ℕ × ℕ) :=
  let r := h % 6 / 2 + 1
  let k := g % 6 / 2 + 1
  let p := g / 6
  let n := m + 4 - 2 * r
  let t := if p + k ≤ n then 4 - r - p else p + k - n
  let z := m + 4 - 2 * (k - t)
  if 3 ≤ m ∧ 3 ≤ n ∧ 3 ≤ z ∧ p < n ∧ t < k ∧ r + t < 4 then
    if p + k ≤ n then
      let q := p + t + 2 * r - 4
      some (letter ((h / 6 + q) % m) (k - t) g, letter (z - q) (r + t) (h + t), 4 * p)
    else if 4 ≤ p + r then
      let q := m - (k - t)
      some (letter ((h / 6 + q) % m) (k - t) (g + t), letter (4 - k) (r + t) h, 4 * (n - k))
    else none
  else none

/-- The disc with the crossing of a letter. -/
theorem act_letter (A : Disc) {p r : ℕ} (h0 : 0 < r) (h4 : r < 4) (b : ℕ) :
    A.act (letter p r b) = (A.rotate p).attach r (b % 2 == 1) := by
  rw [act, letter]
  congr 2 <;> omega

/-- **Two crossings in the other order**, in letters. -/
theorem Disc.act_act_equiv {A : Disc} {h g h' g' s : ℕ} (hA : A.IsWellFormed)
    (H : exchangeLetters A.rim.length h g = some (h', g', s)) :
    (A.act h).act g ≈ ((A.act h').act g').turn s := by
  have hlabel : ∀ a t : ℕ, ((a + t) % 2 == 1) = ((a % 2 == 1) ^^ decide (t % 2 = 1)) := by
    intro a t
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
      rcases Nat.mod_two_eq_zero_or_one t with ht | ht <;> simp [Nat.add_mod, ha, ht]
  obtain ⟨m, hm⟩ : ∃ m, A.rim.length = m := ⟨_, rfl⟩
  rw [hm, exchangeLetters] at H
  obtain ⟨r, hr⟩ : ∃ r, h % 6 / 2 + 1 = r := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ r, g % 6 / 2 + 1 = r := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, g / 6 = p := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, m + 4 - 2 * r = n := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, (if p + k ≤ n then 4 - r - p else p + k - n) = t := ⟨_, rfl⟩
  simp only [hr, hk, hp, hn, ht] at H
  split_ifs at H with h1 h2 h3
  all_goals
    obtain ⟨h4, h5, h6, h7, h8, h9⟩ := h1
    simp only [Option.some.injEq, Prod.mk.injEq] at H
    obtain ⟨rfl, rfl, rfl⟩ := H
    rw [turn_four_mul, act_letter _ (by omega) (by omega), act_letter _ (by omega) (by omega),
      act, act, hr, hk, hp, ← hm, rotate_mod, hm]
  · rw [if_pos h2] at ht
    obtain ⟨q, hq⟩ : ∃ q, p + t + 2 * r - 4 = q := ⟨_, rfl⟩
    have key := exchange (hA.rotate (h / 6)) (r := r) (r' := k - t) (t := t) (q := q) (by omega)
      (by rw [length_rim_rotate]; omega) (by omega) (by omega) (by omega) (h % 2 == 1)
      (g % 2 == 1)
    rw [length_rim_rotate, hm, rotate_rotate, show q + 4 - 2 * r - t = p by omega,
      show t + (k - t) = k by omega] at key
    rw [hq, hlabel]
    exact key
  · rw [if_neg h2] at ht
    have key := exchange (hA.rotate (h / 6 + (m - (k - t)))) (r := k - t) (r' := r) (t := t)
      (q := k - t) le_rfl (by rw [length_rim_rotate]; omega) (by omega) (by omega) (by omega)
      ((g + t) % 2 == 1) (h % 2 == 1)
    rw [length_rim_rotate, hm, rotate_rotate,
      show k - t + 4 - 2 * (k - t) - t = 4 - k by omega, show k - t + t = k by omega,
      show h / 6 + (m - (k - t)) + (k - t) = h / 6 + A.rim.length by omega,
      show m + 4 - 2 * r - (k - t) = p by omega, hlabel, Bool.xor_assoc, Bool.xor_self,
      Bool.xor_false, add_comm t, ← A.rotate_mod (h / 6 + A.rim.length),
      Nat.add_mod_right, rotate_mod] at key
    have key := rotate_equiv (Setoid.symm key) (n - k)
    rw [rotate_rotate, rotate_eq_self (p := 4 - k + (n - k)) _ (Dvd.intro 1 (by
      rw [length_rim_attach, length_rim_rotate, length_rim_attach, length_rim_rotate]
      omega))] at key
    rw [hlabel]
    exact key

/-- In the other order both letters can be read. -/
theorem fits_exchangeLetters {m h g h' g' s : ℕ} (H : exchangeLetters m h g = some (h', g', s)) :
    Fits m [h, g] ∧ Fits m [h', g'] := by
  have hletter : ∀ p r b, 0 < r → r < 4 → letter p r b % 6 / 2 = r - 1 := fun p r b h0 h4 => by
    unfold letter
    omega
  rw [exchangeLetters] at H
  simp only at H
  generalize (if g / 6 + _ ≤ _ then 4 - _ - g / 6 else _) = t at H
  split_ifs at H with h1 h2 h3
  all_goals
    simp only [Option.some.injEq, Prod.mk.injEq] at H
    obtain ⟨rfl, rfl, rfl⟩ := H
    refine ⟨⟨h1.1, by omega, trivial⟩, h1.1, ?_, trivial⟩
    rw [hletter _ _ _ (by omega) (by omega)]
    omega

/-- Two crossings in the other order, as a relation between words. -/
theorem isRelation_exchangeLetters {m h g h' g' s : ℕ}
    (H : exchangeLetters m h g = some (h', g', s)) (hs : s < 32) :
    IsRelation m [h] g [h', g'] s := by
  rintro A _ hA rfl
  obtain ⟨h1, h2⟩ := fits_exchangeLetters H
  exact ⟨h1, h2, fun _ => act_act_equiv hA.isWellFormed H, fun h => absurd hs h.not_gt⟩

end RefinedNotions.JonesUnknot
