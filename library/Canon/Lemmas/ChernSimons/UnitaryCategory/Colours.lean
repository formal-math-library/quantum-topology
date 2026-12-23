/-
The colours of U(N) at level k, as representatives of orbits of the simple current.
-/
import Canon.ChernSimons.UnitaryPlumbing

/-!
# The colours of `U(N)` at level `k`

* `ChernSimons.mem_iUnion_unitaryColours_iff`: the colours of all degrees are the strictly increasing
  tuples of width less than `k + N` that differ from `ρ` by one multiple of `1 / ε` modulo integers, and
  whose sum lies between `0` and `ε (k + N)`, where `ε` is `2` for even and `1` for odd `k`.
-/

open Finset

namespace ChernSimons

variable {N k : ℕ}

theorem weylVector_eq_zero_add (hN : 0 < N) (i : Fin N) :
    weylVector N i = weylVector N ⟨0, hN⟩ + (i : ℕ) := by
  unfold weylVector
  push_cast
  ring

theorem mem_iUnion_unitaryColours_iff (hN : 0 < N) {ε : ℕ}
    (hε : Odd k ∧ ε = 1 ∨ Even k ∧ ε = 2) (a : Fin N → ℝ) :
    a ∈ ⋃ s, unitaryColours N k s ↔
      StrictMono a ∧ (∀ i i', a i' - a i < ((k + N : ℕ) : ℝ)) ∧
        (∀ i, ∃ m : ℤ, a i = a ⟨0, hN⟩ + m) ∧
        (∃ m : ℤ, ε * (a ⟨0, hN⟩ - weylVector N ⟨0, hN⟩) = m) ∧ 0 ≤ ∑ i, a i ∧
        ∑ i, a i < ε * ((k + N : ℕ) : ℝ) := by
  have hl : (0 : ℝ) < ((k + N : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have hfloor (x : ℝ) : ⌊x / ((k + N : ℕ) : ℝ)⌋ = 0 ∨ Even k ∧ ⌊x / ((k + N : ℕ) : ℝ)⌋ = 1 ↔
      0 ≤ x ∧ x < ε * ((k + N : ℕ) : ℝ) := by
    have h0 : 0 ≤ x ↔ 0 ≤ x / ((k + N : ℕ) : ℝ) := by rw [le_div_iff₀ hl, zero_mul]
    rw [← div_lt_iff₀ hl, h0]
    generalize x / ((k + N : ℕ) : ℝ) = y
    rw [Int.floor_eq_iff, Int.floor_eq_iff]
    push_cast
    rcases hε with ⟨hk, rfl⟩ | ⟨hk, rfl⟩
    · rw [or_iff_left fun h => (Nat.not_even_iff_odd.2 hk) h.1, zero_add, Nat.cast_one]
    · rw [and_iff_right hk, zero_add]
      push_cast
      constructor
      · rintro (h | h) <;> constructor <;> linarith [h.1, h.2]
      · rintro ⟨h1, h2⟩
        rcases lt_or_ge y 1 with h | h
        · exact Or.inl ⟨h1, h⟩
        · exact Or.inr ⟨h, by linarith⟩
  simp only [Set.mem_iUnion, unitaryColours, Set.mem_ofPred_eq, hfloor]
  constructor
  · rintro ⟨s, h1, h2, h3, h4⟩
    choose n hn using h3
    refine ⟨h1, h2, fun i => ⟨i + n i - n ⟨0, hN⟩, ?_⟩, ?_, h4⟩
    · rw [hn i, hn ⟨0, hN⟩, weylVector_eq_zero_add hN i]
      push_cast
      ring
    · rw [hn ⟨0, hN⟩]
      rcases hε with ⟨⟨r, hr⟩, rfl⟩ | ⟨hk, rfl⟩
      · refine ⟨(r + 1) * s + n ⟨0, hN⟩, ?_⟩
        rw [hr]
        push_cast
        ring
      · refine ⟨(k + 1) * s + 2 * n ⟨0, hN⟩, ?_⟩
        push_cast
        ring
  · rintro ⟨h1, h2, h3, ⟨m, hm⟩, h4⟩
    choose f hf using h3
    rcases hε with ⟨hk, rfl⟩ | ⟨⟨r, hr⟩, rfl⟩
    · refine ⟨0, h1, h2, fun i => ⟨m + f i - i, ?_⟩, h4⟩
      rw [hf i, weylVector_eq_zero_add hN i]
      push_cast at hm ⊢
      linarith
    · refine ⟨m, h1, h2, fun i => ⟨f i - i - r * m, ?_⟩, h4⟩
      rw [hf i, weylVector_eq_zero_add hN i, hr]
      push_cast at hm ⊢
      linarith

end ChernSimons
