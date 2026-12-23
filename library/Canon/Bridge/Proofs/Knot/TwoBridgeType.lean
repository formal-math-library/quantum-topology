/-
The parameters of a two-bridge type.
-/
import Canon.Other.Proofs.Knot.Families.TwoBridge.NormalForm
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination

/-!
# The parameters of a two-bridge type

The type `p, m` of a two-bridge knot of period one depends on `m` modulo `p` only, so for odd `p`
and coprime parameters it can be named by an odd number below `p`, up to sign.

## Main results

* `Canon.Link.IsTwoBridgeOfType.of_dvd_sub`: only the class of `m` modulo `p` matters.
* `Canon.Link.IsTwoBridgeOfType.exists_odd_lt`: the normalised parameter.
-/

namespace Canon.Link

/-- The type depends on the second parameter modulo the first. -/
theorem IsTwoBridgeOfType.of_dvd_sub {p : ℕ} {m m' : ℤ} {L : Link}
    (h : L.IsTwoBridgeOfType p m) (hd : (p : ℤ) ∣ m' - m) : L.IsTwoBridgeOfType p m' := by
  obtain ⟨l, hl, hs⟩ := h
  refine ⟨l, hl, ?_⟩
  have key : ∀ x y : ℤ, (p : ℤ) ∣ x → (p : ℤ) ∣ y - x → (p : ℤ) ∣ y := fun x y hx hy => by
    simpa using dvd_add hx hy
  simp only [IsSchubertPair] at hs ⊢
  rcases hs with ⟨h2, h | h⟩ | ⟨h2, h | h⟩
  · exact .inl ⟨h2, .inl (key _ _ h (by simpa using hd))⟩
  · exact .inl ⟨h2, .inr (key _ _ h
      (by simpa [← sub_mul] using hd.mul_right (continuedFractionPair l).1))⟩
  · exact .inr ⟨h2, .inl (key _ _ h (by simpa using hd))⟩
  · exact .inr ⟨h2, .inr (key _ _ h
      (by simpa [← sub_mul] using hd.mul_right (continuedFractionPair l).1))⟩

/-- A knot of type `p, m` with `p` odd has a normalised parameter, odd and between `0` and `p`. -/
theorem IsTwoBridgeOfType.exists_odd_lt {p : ℕ} {m : ℤ} {L : Link} (h : L.IsTwoBridgeOfType p m)
    (hp : Odd p) (h1 : 1 < p) (hm : IsCoprime (p : ℤ) m) :
    ∃ m' : ℕ, Odd m' ∧ m' < p ∧ (L.IsTwoBridgeOfType p m' ∨ L.IsTwoBridgeOfType p (-m')) := by
  have hr0 := Int.emod_nonneg m (b := (p : ℤ)) (by omega)
  have hr1 := Int.emod_lt_of_pos m (b := (p : ℤ)) (by omega)
  have hd : (p : ℤ) ∣ m % p - m := ⟨-(m / p), by rw [Int.emod_def]; ring⟩
  have hne : m % p ≠ 0 := fun h0 => by
    have := hm.isUnit_of_dvd' dvd_rfl (Int.dvd_of_emod_eq_zero h0)
    rw [Int.isUnit_iff_natAbs_eq] at this
    simp at this
    omega
  rcases Nat.even_or_odd (m % p).toNat with he | ho
  · refine ⟨p - (m % p).toNat, Nat.Odd.sub_even (by omega) hp he, by omega,
      Or.inr (h.of_dvd_sub ?_)⟩
    rw [Nat.cast_sub (by omega), Int.toNat_of_nonneg hr0]
    obtain ⟨c, hc⟩ := hd
    exact ⟨c - 1, by linear_combination hc⟩
  · exact ⟨_, ho, by omega, Or.inl (h.of_dvd_sub (by rwa [Int.toNat_of_nonneg hr0]))⟩

end Canon.Link
