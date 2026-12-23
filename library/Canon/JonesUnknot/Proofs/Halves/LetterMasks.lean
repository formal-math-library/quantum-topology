/-
Masks of the letters that need not follow a word.
-/
import Canon.JonesUnknot.Proofs.Halves.Flype
import Canon.JonesUnknot.Proofs.Halves.LeastWords

/-!
# Masks of letters

Most letters need not follow a word, and most of these are known from the word without its last
letter: if the last two crossings are added in the other order, an earlier word arises.  So the
letters that are left out are calculated along the word, as the bits of a number, in the order of
the letters.

## Main definitions

* `RefinedNotions.JonesUnknot.IsMasked`: the bits of a number stand for letters that need not follow a
  word.
* `RefinedNotions.JonesUnknot.follow`, `RefinedNotions.JonesUnknot.moves`: how the bits move.

## Main result

* `RefinedNotions.JonesUnknot.IsMasked.cons`: the mask for a word with one more letter.
-/

namespace RefinedNotions.JonesUnknot

open Disc

/-- The letter for a single crossing with a given place in the order. -/
def letterAt (q : ℕ) : ℕ := 6 * (q % 16 / 2) + 2 * (2 - q / 16) + q % 2

/-- The bits of the letters at the places from `p` on and before `p'`, for crossings that meet three
arcs. -/
def span (p p' : ℕ) : ℕ := 1 <<< (2 * p') - 1 <<< (2 * p)

/-- How the letters at a disc with `n` arcs on its rim become letters at the disc that the letter
`i` makes of it, if the two crossings are added in the other order: for each pair `(M, a)` the bits
of `M` come from those that stand `a - 64` places higher. -/
def moves (n i : ℕ) : List (ℕ × ℕ) :=
  let r := i % 6 / 2 + 1
  let N := n + 4 - 2 * r
  let u := (i / 6 + r) % n
  let v := (i / 6 + n - 1) % n
  let w := (i / 6 + n - 2) % n
  let t := 4 - r + (n - u)
  let x := if n = 4 then 0 else 1
  ([(x * span (4 - r) (min (N - 2) t) + span (4 - r) (min (N - 1) t) <<< 16 +
        span (4 - r) (min N t) <<< 32, 64 + 2 * u - 2 * (4 - r)),
      (x * span t (N - 2) + span t (N - 1) <<< 16 + span t N <<< 32,
        64 + 2 * u - 2 * (4 - r) - 2 * n)] ++
    (if r < 3 then
      [(span (3 - r) (4 - r) * (1 + 1 <<< 16), 80 + 2 * u - 2 * (3 - r)),
        (1 <<< (14 + 2 * N), 83 + 2 * v - 2 * N), (1 <<< (15 + 2 * N), 81 + 2 * v - 2 * N),
        (1 <<< (2 * N - 4), 85 + 2 * w - 2 * N), (1 <<< (2 * N - 3), 83 + 2 * w - 2 * N)]
      else []) ++
    if r = 1 then [(12, 94 + 2 * u), (3 <<< (2 * N - 2), 98 + 2 * v - 2 * N)] else []).filter
      fun g => g.1 ≠ 0

/-- The bits of the number `X`, moved as the list says. -/
def follow (L : List (ℕ × ℕ)) (X : ℕ) : ℕ :=
  L.foldr (fun g y => X <<< 64 >>> g.2 &&& g.1 ||| y) 0

variable {m : ℕ → ℕ} {S : Disc} {n i j k M X q : ℕ} {w : List ℕ}

/-- The letter is known from its place in the order. -/
theorem letterAt_rank (h : i < 48) : letterAt (rank i) = i ∧ rank i < 48 := by
  have key : ∀ i < 48, letterAt (rank i) = i ∧ rank i < 48 := by decide +kernel
  exact key i h

/-- Each bit comes from another one. -/
theorem testBit_follow {L : List (ℕ × ℕ)} (h : (follow L X).testBit q = true) :
    ∃ g ∈ L, 64 ≤ g.2 + q ∧ X.testBit (g.2 + q - 64) = true ∧ g.1.testBit q = true := by
  induction L with
  | nil => simp [follow] at h
  | cons g L ih =>
    rw [follow, List.foldr_cons, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftLeft, Bool.and_eq_true,
        Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨g, List.mem_cons_self, h.1.1, h.1.2, h.2⟩
    · obtain ⟨g, hg, h⟩ := ih h
      exact ⟨g, List.mem_cons_of_mem _ hg, h⟩

/-- The letters that are moved stand for two crossings in the other order. -/
theorem exists_exchange (hn : n ∈ [4, 6, 8]) (hi : i < 6 * n) (h4 : 4 ≤ endsAfter n i)
    (h8 : endsAfter n i ≤ 8) (h : (follow (moves n i) X).testBit q = true) :
    ∃ j < 48, ∃ k s, exchangeLetters n i (letterAt q) = some (j, k, s) ∧
      (endsAfter n j ≤ 8 → k < 48) ∧ X.testBit (rank j) = true := by
  have key : ([4, 6, 8].all fun n => (List.range (6 * n)).all fun i =>
      !decide (4 ≤ endsAfter n i ∧ endsAfter n i ≤ 8) || (moves n i).all fun g =>
        decide (g.1 < 2 ^ 48) && (List.range 48).all fun q => !g.1.testBit q ||
          (exchangeLetters n i (letterAt q)).any fun x =>
            x.1 < 48 && (!decide (endsAfter n x.1 ≤ 8) || decide (x.2.1 < 48)) &&
              rank x.1 + 64 == g.2 + q) = true := by
    decide +kernel
  obtain ⟨g, hg, h1, h2, h3⟩ := testBit_follow h
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, Bool.and_eq_true, decide_eq_true_eq, Option.any_eq_true,
    beq_iff_eq] at key
  obtain ⟨h5, h6⟩ := (key n hn i hi).resolve_left (not_not.2 ⟨h4, h8⟩) g hg
  have hq : q < 48 := by
    by_contra! h7
    exact (Nat.testBit_lt_two_pow (h5.trans_le (Nat.pow_le_pow_right two_pos h7))).symm.trans h3 |>
      Bool.false_ne_true
  obtain ⟨⟨j, k, s⟩, h7, ⟨h8, h9⟩, h10⟩ := (h6 q hq).resolve_left (by simp [h3])
  exact ⟨j, h8, k, s, h7, fun h => h9.resolve_left (not_not.2 h), by
    rwa [show rank j = g.2 + q - 64 by simp only at h10; omega]⟩

/-- The letters at a disc with `n` arcs on its rim that make the same disc as a letter before
`i`. -/
def older (n i : ℕ) : ℕ :=
  let a := 1 <<< rank i - 1
  if n = 4 then a ||| (a &&& 15 <<< 16) <<< 4 else a

/-- The letters that make a disc which is no part of a least diagram, if they follow the letter `i`
at a disc with `n` arcs on its rim: the two crossings can be removed, or they are joined by three
arcs. -/
def bigons (n i : ℕ) : ℕ :=
  let r := i % 6 / 2 + 1
  let b := i % 2
  let N := n + 4 - 2 * r
  if r = 1 then (1 <<< 16 + 4) <<< b + 1 <<< (19 - b) + 3 + 1 <<< (2 * N - 2 + b) else
    if r = 2 then 1 <<< (17 - b) + 1 <<< b + 1 <<< (2 * N - 1 - b) else 0

/-- These letters make the same disc as a letter before `i`. -/
theorem testBit_older (hn : n ∈ [4, 6, 8]) (hi : i < 48) (hj : j < 48)
    (h : (older n i).testBit (rank j) = true) : rank j < rank i ∨
      n = 4 ∧ j % 6 / 2 = 1 ∧ rank ((j + 12) % 24) < rank i := by
  have key : ([4, 6, 8].all fun n => (List.range 48).all fun i => (List.range 48).all fun j =>
      !(older n i).testBit (rank j) || decide (rank j < rank i) ||
        n == 4 && j % 6 / 2 == 1 && decide (rank ((j + 12) % 24) < rank i)) = true := by
    decide +kernel
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at key
  rcases key n hn i hi j hj with (h1 | h1) | ⟨⟨h1, h2⟩, h3⟩
  · simp [h] at h1
  · exact Or.inl h1
  · exact Or.inr ⟨h1, h2, h3⟩

/-- These letters add a crossing that can be removed with the last one, or three arcs join them. -/
theorem testBit_bigons (hn : n ∈ [4, 6, 8]) (hi : i < 6 * n) (h4 : 4 ≤ endsAfter n i)
    (h8 : endsAfter n i ≤ 8) (hj : j < 6 * endsAfter n i)
    (h : (bigons n i).testBit (rank j) = true) : AreShrinking n i j := by
  have key : ([4, 6, 8].all fun n => (List.range (6 * n)).all fun i =>
      !decide (4 ≤ endsAfter n i ∧ endsAfter n i ≤ 8) ||
        (List.range (6 * endsAfter n i)).all fun j =>
          !(bigons n i).testBit (rank j) || decide (AreShrinking n i j)) = true := by
    decide +kernel
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq] at key
  exact ((key n hn i hi).resolve_left (not_not.2 ⟨h4, h8⟩) j hj).resolve_left (by simp [h])

/-- A letter need not follow a word if it can change its order with the last letter and then comes
before it or need not follow the rest of the word. -/
theorem IsWord.isStruck_of_exchange (hm : ∀ n, m n ≤ 8)
    (hS : S.IsGrown 10 ∧ S.rim.length ∈ [4, 6, 8]) (hw : IsWord m S (i :: w)) (hi : i < 48)
    {j' s : ℕ} (hjw : IsWord m S (j' :: i :: w)) (hj' : j' < 48) (hv : IsWord m S (j :: w))
    (hj : j < 48) (hk : k < 48) (H : exchangeLetters (made S w).rim.length i j' = some (j, k, s))
    (h : IsStruck m S w j ∨ (older (made S w).rim.length i).testBit (rank j) = true) :
    IsStruck m S (i :: w) j' := by
  have hw' := hw
  cases hw' with
  | cons h0 hil h4 h8 =>
  obtain ⟨hg, hl⟩ := h0.isGrown hm hS
  obtain ⟨hg', hl'⟩ := hv.isGrown hm hS
  have hcan : CanRead (made S (j :: w)).rim.length k := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl'
    exact Or.inl ⟨hk, by omega⟩
  have e : made S (j' :: i :: w) ≈ ((made S (j :: w)).step k).turn s := by
    rw [made, made, made, step_of_lt _ hi, step_of_lt _ hj', step_of_lt _ hj, step_of_lt _ hk]
    exact act_act_equiv hg.isWellFormed H
  have hdead : (made S (j :: w)).Shrinks → IsStruck m S (i :: w) j' := fun h =>
    Or.inl (((shrinks_turn_iff s).2 (h.step hg'.isWellFormed hcan)).congr (Setoid.symm e))
  rcases h with h | h
  · rcases h with h2 | ⟨v, k', s', hb, hv', hs'⟩
    · exact hdead h2
    · have hv'' := hv'
      cases hv'' with
      | cons _ hk' _ _ =>
        exact hjw.isStruck hm hS hv' (hb.cons hk'.lt) hg'.isWellFormed hs' hcan e
  · have h0' : made S (j :: w) ≈ (made S (j :: w)).turn 0 := by
      have := (made S (j :: w)).turn_four_mul 0
      rw [mul_zero, Disc.rotate, List.rotate_zero] at this
      rw [this]
    rcases testBit_older hl hi hj h with h2 | ⟨h2, h3, h4⟩
    · exact hjw.isStruck hm hS hv (Or.inr ⟨rfl, by simp only [wordRank]; omega⟩)
        hg'.isWellFormed h0' hcan e
    · by_cases h5 : (made S (j :: w)).Shrinks
      · exact hdead h5
      have h6 := (isRelation_flype h3 (made S w) 10 hg h2).equiv (by norm_num)
      have h7 : made S (j :: w) ≈ (made S ((j + 12) % 24 :: w)).turn 2 := by
        rw [made, made, step_of_lt _ hj, step_of_lt _ (by omega)]
        exact h6
      have h8 := hv.cons_of_equiv (List.cons_ne_nil _ _) h5 h0 (by
        rw [IsLetter, if_pos (by omega)]
        omega) h7
      exact hjw.isStruck hm hS h8 (Or.inr ⟨rfl, by simp only [wordRank]; omega⟩)
        hg'.isWellFormed h7 hcan e

/-- The bits of the number `M` stand for letters that need not follow the word `w`. -/
def IsMasked (m : ℕ → ℕ) (S : Disc) (w : List ℕ) (M : ℕ) : Prop :=
  ∀ j < 48, M.testBit (rank j) = true → IsWord m S (j :: w) → IsStruck m S w j

/-- **The mask for a word with one more letter**, where the bits of `B` stand for the letters that
are within the bounds at the old word. -/
theorem IsMasked.cons (hm : ∀ n, m n ≤ 8) (hS : S.IsGrown 10 ∧ S.rim.length ∈ [4, 6, 8])
    (h : IsMasked m S w M) (hw : IsWord m S (i :: w)) (hi : i < 48) {B : ℕ}
    (hB : ∀ j < 48, B.testBit (rank j) = true → IsWord m S (j :: w))
    (hn : (made S w).rim.length = n) : IsMasked m S (i :: w)
      (follow (moves n i) ((M ||| older n i) &&& B) ||| bigons n i) := by
  subst hn
  intro j hj hbit hjw
  cases hw with
  | cons h0 hil h4 h8 =>
  obtain ⟨hg, hl⟩ := h0.isGrown hm hS
  have hl3 : 3 ≤ (made S w).rim.length := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    omega
  have hends := length_rim_step (A := made S w) (i := i) (Or.inl ⟨hi, hl3⟩)
  have h4' := h4
  have h8' := h8.trans (hm _)
  rw [made, hends] at h4' h8'
  rw [Nat.testBit_or, Bool.or_eq_true] at hbit
  have hil' := hil
  rw [IsLetter, if_pos hi] at hil'
  rcases hbit with hbit | hbit
  · obtain ⟨j', hj', k, s, H, hk, hX⟩ := exists_exchange hl hil' h4' h8' hbit
    rw [(letterAt_rank hj).1] at H
    rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_or, Bool.or_eq_true] at hX
    have hv := hB j' hj' hX.2
    have hl' := (hv.isGrown hm hS).2
    refine (h0.cons hil h4 h8).isStruck_of_exchange hm hS hi hjw hj hv hj' (hk ?_) H
      (hX.1.imp_left fun h1 => h j' hj' h1 hv)
    rw [← length_rim_step (A := made S w) (i := j') (Or.inl ⟨hj', hl3⟩)]
    simp only [List.mem_cons, List.not_mem_nil, or_false, made] at hl'
    omega
  · cases hjw with
    | cons _ hjl _ _ =>
    rw [made, hends, IsLetter, if_pos hj] at hjl
    have H := testBit_bigons hl hil' h4' h8' hjl hbit
    refine Or.inl ?_
    rw [made, made, step_of_lt _ hi, step_of_lt _ hj]
    exact (isRelation_of_areShrinking H (made S w) 10 hg rfl).shrinks le_rfl

end RefinedNotions.JonesUnknot
