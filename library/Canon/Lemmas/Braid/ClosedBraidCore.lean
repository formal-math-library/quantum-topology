/-
A closed braid as the wound-up strands of the powers of its word.
-/
import Canon.Lemmas.Braid.WordPower
import Canon.Lemmas.Braid.ClosedBraidDiagram
import Canon.Lemmas.Braid.FigureEightLongitude

/-!
# A closed braid and the strands of the powers of its word

A component of the closed braid of a word `w` turns several times around the axis, and during
each turn it runs through the geometric braid of `w` once. Unwound, `N` turns of it are
therefore a strand of the geometric braid of the word `w` repeated `N` times: the winding map
`Braid.Straighten.cylMap`, in which `length w` units of depth make a full turn, carries the
point of that strand at the depth `s` to a point of the closed braid.

* `Braid.strand_flatten_replicate_floor`: the strand of a power of a word at any depth, in
  terms of the strands of the word.
* `Braid.IsClosedBraidFrom.cylMap_strand_flatten_replicate`: the strand of the `N`-th power of
  the word that starts in a slot of the cycle of a component, wound around the axis, is this
  component, run through at the angular speed of the winding map.
* `Braid.IsClosedBraidFrom.exists_zpow_strandPerm_apply_eq`: in a closed braid that is a knot,
  every slot is reached from the base slot.
* `Braid.minimalPeriod_strandPerm_figureEightWord`: the three slots of the figure-eight word
  have period three.
-/

open scoped Manifold

namespace Braid

open Straighten ClosedBraid

variable {n : ℕ}

/-- The strand of the `N`-th power of a non-empty word at a depth `s` between `0` and
`N * length w`: after `⌊s / length w⌋` runs through the word it is, at the remaining depth, the
strand of the word that starts where these runs lead. -/
theorem strand_flatten_replicate_floor {w : List (Fin (n - 1) × Bool)} (hw : w ≠ []) (N : ℕ)
    (k : Fin n) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ N * w.length) :
    strand (List.replicate N w).flatten k s =
      strand w ((strandPerm w ^ ⌊s / w.length⌋) k) (w.length * Int.fract (s / w.length)) := by
  have hl : (0 : ℝ) < w.length := by
    have : 0 < w.length := List.length_pos_iff.2 hw
    exact_mod_cast this
  have hN : strand (List.replicate N w).flatten k s =
      strand (List.replicate (N + 1) w).flatten k s := by
    have h2 : s - ((List.replicate N w).flatten.length : ℕ) ≤ 0 := by
      rw [length_flatten_replicate]
      push_cast
      linarith
    rw [← wordMap_natCast, ← wordMap_natCast, List.replicate_succ', List.flatten_append,
      List.flatten_singleton, wordMap_append, wordMap_of_nonpos _ h2]
  set j : ℕ := ⌊s / w.length⌋₊ with hj
  have hj0 : (0 : ℝ) ≤ s / w.length := div_nonneg h0 hl.le
  have hjN : j < N + 1 := by
    have h2 : s / w.length ≤ N := by
      rw [div_le_iff₀ hl]
      exact h1
    exact Nat.lt_succ_of_le (Nat.floor_le_of_le h2)
  have hfloor : ⌊s / w.length⌋ = (j : ℤ) := (Int.natCast_floor_eq_floor hj0).symm
  have hfr : w.length * Int.fract (s / w.length) = s - j * w.length := by
    rw [Int.fract, hfloor]
    push_cast
    field_simp
  have hτ0 : 0 ≤ s - j * w.length := by
    rw [← hfr]
    exact mul_nonneg hl.le (Int.fract_nonneg _)
  have hτ1 : s - j * w.length ≤ w.length := by
    rw [← hfr]
    exact mul_le_of_le_one_right hl.le (Int.fract_lt_one _).le
  have hs : s = j * w.length + (s - j * w.length) := by ring
  rw [hN, hfr, hfloor, zpow_natCast]
  conv_lhs => rw [hs]
  exact strand_flatten_replicate w hjN hτ0 hτ1 k

namespace IsClosedBraidFrom

variable {m : ℕ} {w : List (Fin (n - 1) × Bool)} {f : Fin m → Fin n}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}

/-- **A closed braid is the wound-up strand of a power of its word.** Let `L` be the closed
braid of a non-empty word `w` and let `k = (strandPerm w ^ i₀) (f c)` be a slot of the cycle of
the component `c`. The strand of the `N`-th power of `w` that starts at `k`, taken at the depth
`s` between `0` and `N * length w` and placed at the angle `2π s / length w` around the axis, is
the point of the component `c` at the angle `2π (i₀ + s / length w)`. -/
theorem cylMap_strand_flatten_replicate (hw : w ≠ []) (h : IsClosedBraidFrom w f L) (c : Fin m)
    (i₀ : ℤ) (N : ℕ) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ N * w.length) :
    cylMap n w.length (strand (List.replicate N w).flatten ((strandPerm w ^ i₀) (f c)) s, s) =
      L c (2 * Real.pi * (i₀ + s / w.length) /
        Function.minimalPeriod (strandPerm w) (f c)) := by
  have hl : (0 : ℝ) < w.length := by
    have : 0 < w.length := List.length_pos_iff.2 hw
    exact_mod_cast this
  have hp := h.period_pos c
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have e1 : (Function.minimalPeriod (strandPerm w) (f c) : ℝ) *
      (2 * Real.pi * (i₀ + s / w.length) / Function.minimalPeriod (strandPerm w) (f c)) =
      2 * Real.pi * s / w.length + i₀ * (2 * Real.pi) := by
    field_simp
    ring
  have e2 : 2 * Real.pi * s / w.length / (2 * Real.pi) = s / w.length := by
    field_simp
  rw [h.2 c, e1, cyl_add_int_mul_two_pi, strandPos_eq_pagePos, lapStrand_add_int_mul,
    lapDepth_add_int_mul, cylMap, strand_flatten_replicate_floor hw N _ h0 h1, lapStrand,
    lapDepth, e2]

/-- In a closed braid that is a knot, every slot is reached from the base slot by a power of
the permutation of the strands. -/
theorem exists_zpow_strandPerm_apply_eq {w : List (Fin (n - 1) × Bool)} {f : Fin 1 → Fin n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsClosedBraidFrom w f L) (k : Fin n) : ∃ i₀ : ℤ, (strandPerm w ^ i₀) (f 0) = k := by
  obtain ⟨c, hc, -⟩ := h.1 k
  rwa [Subsingleton.elim c 0] at hc

end IsClosedBraidFrom

/-- The permutation of the strands of the figure-eight word is a cycle of length three: each of
the three slots has period `3`. -/
theorem minimalPeriod_strandPerm_figureEightWord (k : Fin 3) :
    Function.minimalPeriod (strandPerm figureEightWord) k = 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine Function.minimalPeriod_eq_prime ?_ ?_
  · revert k
    decide
  · revert k
    decide

end Braid
