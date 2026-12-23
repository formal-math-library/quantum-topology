import Canon.Lemmas.ComplementaryLemmas.SlicedCrossings
import Canon.Lemmas.ComplementaryLemmas.TuraevMoves
import Canon.Topology.Knot.TwistRegion

/-!
# Augmented words

An augmented word of a sliced link diagram is again a sliced link diagram, with four crossings for
each column of the word and one more for each column with an odd number of crossings; and a word
with a single column has only one augmented word.

## Main results

* `ComplementaryLemmas.IsAugmentedWord.isSliced`: an augmented word is sliced.
* `ComplementaryLemmas.IsAugmentedWord.crossings`: the number of its crossings.
* `ComplementaryLemmas.IsAugmentedWord.unique`: the augmented word of one column is unique.
-/

open Diagram Diagram.Sliced ComplementaryLemmas.TuraevMoves

namespace ComplementaryLemmas

/-- Rows between vertical strands fit together as they do without them. -/
theorem isSliced_map_pad {L : List (List Elementary)} {b t : ℕ} (h : IsSliced L b t) (l r : ℕ) :
    IsSliced (L.map (pad l r)) (l + b + r) (l + t + r) := by
  induction L generalizing t with
  | nil => exact congrArg (l + · + r) h
  | cons s L ih => exact ⟨by rw [simpleEnds_pad, h.1], by rw [simpleEnds_pad]; exact ih h.2⟩

theorem isSliced_replicate {e : Elementary} (he : e.isCross = true) (k : ℕ) :
    IsSliced (List.replicate k [e]) 2 2 := by
  have h : ∀ b, simpleEnds [e] b = 2 := fun b => by
    cases e <;> simp_all [Elementary.isCross, simpleEnds, Elementary.ends]
  induction k with
  | zero => rfl
  | succ k ih => exact ⟨h true, (h false).symm ▸ ih⟩

theorem isSliced_crossingCircle : IsSliced crossingCircle 2 2 := by decide

/-- A row with one crossing among vertical strands tells the crossing and its place. -/
theorem pad_injective {l l' r r' : ℕ} {e e' : Elementary} (he : e.isCross = true)
    (he' : e'.isCross = true) (h : pad l r [e] = pad l' r' [e']) : l = l' ∧ r = r' ∧ e = e' := by
  induction l generalizing l' with
  | zero =>
    cases l' with
    | zero =>
      have h := List.cons.inj h
      exact ⟨rfl, by simpa using congrArg List.length h.2, h.1⟩
    | succ l' =>
      obtain rfl : e = .id := (List.cons.inj h).1
      exact absurd he (by decide)
  | succ l ih =>
    cases l' with
    | zero =>
      obtain rfl : .id = e' := (List.cons.inj h).1
      exact absurd he' (by decide)
    | succ l' =>
      obtain ⟨rfl, hr, he⟩ := ih (List.cons.inj h).2
      exact ⟨rfl, hr, he⟩

namespace IsAugmentedWord

variable {n : ℕ} {w w' : List (List Elementary)}

/-- An augmented word of a sliced diagram is a sliced diagram with the same end points. -/
theorem isSliced (h : IsAugmentedWord n w w') {b t : ℕ} (hw : IsSliced w b t) :
    IsSliced w' b t := by
  induction h generalizing t with
  | nil => exact hw
  | row s hs h ih => exact ⟨hw.1, ih hw.2⟩
  | column l r k e he hk h ih =>
    obtain ⟨m, h₂, h₁⟩ := isSliced_append.1 hw
    have hc := isSliced_map_pad (isSliced_replicate he k) l r
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    obtain rfl : t = l + 2 + r := h₁.1.symm.trans hc.1
    obtain rfl : m = l + 2 + r := by
      have : ∀ {L : List (List Elementary)} {b b' t : ℕ},
          IsSliced L b t → IsSliced L b' t → b = b' := by
        intro L
        induction L with
        | nil => exact fun h h' => h.trans h'.symm
        | cons s L ih => exact fun h h' => ih h.2 h'.2
      exact this h₁ hc
    refine isSliced_append.2 ⟨_, ih h₂, isSliced_map_pad (isSliced_append.2 ⟨2, ?_, ?_⟩) l r⟩
    · exact isSliced_replicate he _
    · exact isSliced_crossingCircle

/-- An augmented word has four crossings for each column, and one more for each column with an odd
number of crossings. -/
theorem crossings (h : IsAugmentedWord n w w') :
    n ≤ wordCrossings w ∧ 4 * n ≤ wordCrossings w' ∧ wordCrossings w' ≤ 5 * n ∧
      wordCrossings w' % 2 = wordCrossings w % 2 := by
  induction h with
  | nil => decide
  | row s hs h ih =>
    have h0 : s.countP Elementary.isCross = 0 := List.countP_eq_zero.2 fun e he => by simp [hs e he]
    simpa [wordCrossings, h0] using ih
  | column l r k e he hk h ih =>
    simp only [wordCrossings_append, wordCrossings_pad, List.map_append, wordCrossings_replicate he,
      show wordCrossings crossingCircle = 4 by decide]
    omega

/-- A word without columns is its own augmented word, and has no crossings. -/
theorem eq_of_zero (h : IsAugmentedWord 0 w w') : w' = w ∧ wordCrossings w = 0 := by
  generalize hn : 0 = n at h
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | row s hs h ih =>
    have h0 : s.countP Elementary.isCross = 0 := List.countP_eq_zero.2 fun e he => by simp [hs e he]
    obtain ⟨rfl, h⟩ := ih hn
    exact ⟨rfl, by simpa [wordCrossings, h0] using h⟩
  | column => omega

/-- The first row of a column has a crossing, and a row with a crossing begins a column. -/
theorem cons_cases {s : List Elementary} (h : IsAugmentedWord n (s :: w) w') :
    (s.countP Elementary.isCross = 0 ∧ ∃ v, w' = s :: v ∧ IsAugmentedWord n w v) ∨
      s.countP Elementary.isCross = 1 ∧ ∃ m l r k e w₁ v, n = m + 1 ∧ e.isCross = true ∧
        s :: w = List.replicate (k + 1) (pad l r [e]) ++ w₁ ∧ IsAugmentedWord m w₁ v ∧
        w' = (crossingCircle ++ List.replicate ((k + 1) % 2) [e]).map (pad l r) ++ v := by
  generalize hu : s :: w = u at h
  cases h with
  | nil => simp at hu
  | row s' hs h =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj hu
    exact Or.inl ⟨List.countP_eq_zero.2 fun e he => by simp [hs e he], _, rfl, h⟩
  | column l r k e he hk h =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [List.map_replicate] at hu
    obtain ⟨rfl, -⟩ := List.cons.inj hu
    exact Or.inr ⟨by rw [countP_isCross_pad]; simp [he], _, l, r, k, e, _, _, rfl, he,
      by rw [List.map_replicate], h, rfl⟩

/-- **A word with a single column has one augmented word.** -/
theorem unique {w'' : List (List Elementary)} (h : IsAugmentedWord 1 w w')
    (h' : IsAugmentedWord 1 w w'') : w' = w'' := by
  induction w generalizing w' w'' with
  | nil =>
    generalize hn : 1 = n at h
    generalize hu : [] = u at h
    cases h with
    | nil => omega
    | row => simp at hu
    | column l r k e he hk h =>
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      simp [List.replicate_succ] at hu
  | cons s w ih =>
    rcases h.cons_cases with ⟨h0, v, rfl, hv⟩ | ⟨h1, m, l, r, k, e, w₁, v, hm, he, hw, hv, rfl⟩ <;>
      rcases h'.cons_cases with
        ⟨h0', v', rfl, hv'⟩ | ⟨h1', m', l', r', k', e', w₁', v', hm', he', hw', hv', rfl⟩
    · rw [ih hv hv']
    · omega
    · omega
    · obtain rfl : m = 0 := by omega
      obtain rfl : m' = 0 := by omega
      obtain ⟨rfl, h0⟩ := hv.eq_of_zero
      obtain ⟨rfl, h0'⟩ := hv'.eq_of_zero
      have hk : k = k' := by
        have := congrArg wordCrossings (hw.symm.trans hw')
        have hc : ∀ {l r k : ℕ} {e : Elementary}, e.isCross = true →
            wordCrossings (List.replicate k (pad l r [e])) = k := fun he => by
          rw [← List.map_replicate, wordCrossings_pad, wordCrossings_replicate he]
        rw [wordCrossings_append, wordCrossings_append, hc he, hc he', h0, h0'] at this
        omega
      subst hk
      obtain ⟨hr, rfl⟩ := List.append_inj (hw.symm.trans hw') (by simp)
      have hp : pad l r [e] = pad l' r' [e'] := (List.cons.inj hr).1
      obtain ⟨rfl, rfl, rfl⟩ := pad_injective he he' hp
      rfl

end IsAugmentedWord

end ComplementaryLemmas
