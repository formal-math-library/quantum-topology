/-
The first word of letters for each disc.
-/
import Canon.JonesUnknot.Proofs.Halves.Table

/-!
# Least words

The discs of knot diagrams are made from a single crossing, or from another disc `S`, by words of
letters, and many words make the same disc.  The words are ordered: those with fewer clasps come
first, then the order is lexicographic.  What is left of the first word of a disc without its last
letter is a first word, too.  So the first words are found letter by letter.

## Main definitions

* `RefinedNotions.JonesUnknot.made`: the disc that a word makes.
* `RefinedNotions.JonesUnknot.IsWord`: the words with bounds for the arcs that leave the discs.
* `RefinedNotions.JonesUnknot.IsBefore`: the order of the words.
* `RefinedNotions.JonesUnknot.IsLeast`: the first words of discs that are part of a least diagram.
* `RefinedNotions.JonesUnknot.IsStruck`: letters that need not follow a word.

## Main results

* `RefinedNotions.JonesUnknot.exists_isLeast`: every disc has a first word.
* `RefinedNotions.JonesUnknot.IsLeast.of_cons`: the beginning of a first word is a first word.
-/

namespace RefinedNotions.JonesUnknot

open Disc

/-- The disc that a word makes from the disc `S`.  The last letter of the word comes first. -/
def made (S : Disc) : List ℕ → Disc
  | [] => S
  | i :: w => (made S w).step i

/-- The words whose letters stand for places on the rims of the discs that arise from `S`: the disc
with `n` crossings has at least four and at most `m n` arcs on its rim. -/
inductive IsWord (m : ℕ → ℕ) (S : Disc) : List ℕ → Prop
  | nil : IsWord m S []
  | cons {i : ℕ} {w : List ℕ} (h : IsWord m S w) (hi : IsLetter (made S w).rim.length i)
      (h4 : 4 ≤ (made S (i :: w)).rim.length)
      (hm : (made S (i :: w)).rim.length ≤ m (made S (i :: w)).size) : IsWord m S (i :: w)

/-- The place of a letter in the order of all letters: crossings that meet three arcs come first,
then those that meet two arcs and one arc, then clasps. -/
def rank (i : ℕ) : ℕ := if i < 48 then 16 * (2 - i % 6 / 2) + 2 * (i / 6) + i % 2 else i

/-- The place of a word in the lexicographic order of the words with equally many letters. -/
def wordRank : List ℕ → ℕ
  | [] => 0
  | i :: w => 64 * wordRank w + rank i

/-- The word `v` comes before the word `w`: it has more letters, so that fewer of them are clasps if
the two words make discs with equally many crossings, or it comes first in the lexicographic
order. -/
def IsBefore (v w : List ℕ) : Prop :=
  w.length < v.length ∨ v.length = w.length ∧ wordRank v < wordRank w

/-- The word `w` is the first one that makes its disc from `S`, up to pictures, and the disc is part
of a diagram with the least number of crossings. -/
structure IsLeast (m : ℕ → ℕ) (S : Disc) (w : List ℕ) : Prop where
  /-- The letters of the word can be read. -/
  isWord : IsWord m S w
  /-- The disc is part of a least diagram. -/
  not_shrinks : ¬ (made S w).Shrinks
  /-- No word before it makes the same disc. -/
  not_isBefore : ∀ v s, IsWord m S v → made S w ≈ (made S v).turn s → ¬ IsBefore v w

variable {m : ℕ → ℕ} {A S : Disc} {v w : List ℕ} {i k s : ℕ}

/-- There are less than `64` letters. -/
theorem rank_lt (h : i < 64) : rank i < 64 := by
  unfold rank
  split_ifs <;> omega

/-- The order of two words is known from their beginnings. -/
theorem IsBefore.cons (h : IsBefore v w) (hk : k < 64) : IsBefore (k :: v) (i :: w) := by
  have := rank_lt hk
  refine h.imp Nat.succ_lt_succ fun ⟨h1, h2⟩ => ⟨congrArg (· + 1) h1, ?_⟩
  simp only [wordRank]
  lia

/-- The discs of words are made crossing by crossing, and they have four, six or eight arcs on their
rims. -/
theorem IsWord.isGrown (hm : ∀ n, m n ≤ 8) (hS : S.IsGrown 10 ∧ S.rim.length ∈ [4, 6, 8])
    (h : IsWord m S w) : (made S w).IsGrown 10 ∧ (made S w).rim.length ∈ [4, 6, 8] := by
  induction h with
  | nil => exact hS
  | @cons i w _ hi h4 h8 ih =>
    obtain ⟨h1, h2⟩ := ih
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h2 ⊢
    have h3 := length_rim_step (hi.canRead (by lia))
    refine ⟨h1.step (by lia) (by omega) (hi.canRead (by omega)), ?_⟩
    have h5 := h8.trans (hm _)
    rw [made] at h4 h5 ⊢
    unfold endsAfter at h3
    split_ifs at h3 <;> lia

/-- The disc of a word has at least as many crossings as the word has letters. -/
theorem length_le_size (w : List ℕ) : w.length ≤ (made S w).size := by
  induction w with
  | nil => exact Nat.zero_le _
  | cons i w ih =>
    rw [made, size_step, List.length_cons]
    split_ifs <;> lia

/-- A letter on a disc is a letter on the disc of its word. -/
theorem IsWord.exists_step (hm : ∀ n, m n ≤ 8) (hS : S.IsGrown 10 ∧ S.rim.length ∈ [4, 6, 8])
    (hw : IsWord m S w) (hA : A.IsWellFormed) (h : A ≈ (made S w).turn s)
    (hi : CanRead A.rim.length i) :
    ∃ k, IsLetter (made S w).rim.length k ∧ ∃ s', A.step i ≈ (made S (k :: w)).turn s' := by
  obtain ⟨hg, hl⟩ := hw.isGrown hm hS
  have hl' : A.rim.length = (made S w).rim.length := by rw [h.1, length_rim_turn]
  have h48 : 0 < (made S w).rim.length ∧ (made S w).rim.length ≤ 8 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    lia
  have hs : (made S w).turn s = (made S w).turn (turnMul (made S w).rim.length s 0) := by
    have h1 := turn_turn (made S w) s 0
    rwa [turn_four_mul _ 0, Disc.rotate, List.rotate_zero] at h1
  rw [hs] at h
  have hi' := hl' ▸ hi
  exact ⟨_, (turnedStep_spec h48.2 hi' _).2.1, _, Setoid.trans
    (Disc.step_equiv hA (hg.isWellFormed.turn _) h hi)
    (turn_step hg h48.2 hi' (turnMul_lt h48.1 h48.2 s 0))⟩

/-- Every disc that arises from `S` has a word, if it is part of a least diagram. -/
theorem exists_isWord (hm : ∀ n, m n ≤ 8) (hS : S.IsGrown 10 ∧ S.rim.length ∈ [4, 6, 8])
    (h1 : S.rim.length ≤ m S.size) (hA : S.GrowsTo m A) (h : ¬ A.Shrinks) :
    ∃ w s, IsWord m S w ∧ A ≈ (made S w).turn s := by
  obtain ⟨N, hN⟩ : ∃ N, A.size = N := ⟨_, rfl⟩
  induction N using Nat.strong_induction_on generalizing A with
  | _ N ih =>
    have hA4 := hA.length_rim_le h1
    rcases hA.exists_step hS.1 h with ⟨s, rfl⟩ | ⟨A', i, p, h2, h3, h4, h5, rfl⟩
    · exact ⟨[], s, .nil, Setoid.refl _⟩
    have hsize : A'.size < (A'.step i).size := by
      rw [size_step]
      split_ifs <;> lia
    obtain ⟨w, s, hw, hs⟩ := ih _ (hN ▸ hsize) h2 h4 rfl
    obtain ⟨k, hk, s', hs'⟩ := hw.exists_step hm hS h3 hs h5
    have e : (A'.step i).rotate p ≈ (made S (k :: w)).turn
        (turnMul (made S (k :: w)).rim.length s' (4 * p)) := by
      rw [← turn_turn, turn_four_mul]
      exact rotate_equiv hs' p
    obtain ⟨hg, hl⟩ := hw.isGrown hm hS
    have hl' : (made S (k :: w)).rim.length = (A'.step i).rim.length := by
      rw [hs'.1, length_rim_turn]
    rw [length_rim_rotate, ← hl'] at hA4
    have hk' : CanRead (made S w).rim.length k := hk.canRead (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      lia)
    refine ⟨_, _, hw.cons hk ?_ (size_eq_of_equiv_turn e h ▸ hA4), e⟩
    have h6 := length_rim_step hk'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    by_contra! h7
    refine h (((shrinks_turn_iff _).2 ((hg.step (by lia) (by omega) hk').shrinks ?_)).congr
      (Setoid.symm e))
    rw [made] at h7
    unfold endsAfter at h6
    split_ifs at h6 <;> lia

/-- **Every disc has a first word**, if it arises from `S` and is part of a least diagram. -/
theorem exists_isLeast (hm : ∀ n, m n ≤ 8) (hS : S.IsGrown 10 ∧ S.rim.length ∈ [4, 6, 8])
    (h1 : S.rim.length ≤ m S.size) (hA : S.GrowsTo m A) (h : ¬ A.Shrinks) :
    ∃ w s, IsLeast m S w ∧ A ≈ (made S w).turn s := by
  classical
  have hP : ∃ l w s, IsWord m S w ∧ A ≈ (made S w).turn s ∧ A.size - w.length = l := by
    obtain ⟨w, s, hw, hs⟩ := exists_isWord hm hS h1 hA h
    exact ⟨_, w, s, hw, hs, rfl⟩
  have hQ : ∃ q w s, IsWord m S w ∧ A ≈ (made S w).turn s ∧ A.size - w.length = Nat.find hP ∧
      wordRank w = q := by
    obtain ⟨w, s, hw, hs, hl⟩ := Nat.find_spec hP
    exact ⟨_, w, s, hw, hs, hl, rfl⟩
  obtain ⟨w, s, hw, hs, hl, hq⟩ := Nat.find_spec hQ
  have hsize : ∀ {v s}, A ≈ (made S v).turn s → v.length ≤ A.size := fun {v s} hv => by
    rw [size_eq_of_equiv_turn hv h]
    exact length_le_size v
  refine ⟨w, s, ⟨hw, fun h' => h (((shrinks_turn_iff _).2 h').congr (Setoid.symm hs)),
    fun v t hv hvs hb => ?_⟩, hs⟩
  have hvA : A ≈ (made S v).turn (turnMul (made S v).rim.length t s) := by
    rw [← turn_turn]
    exact Setoid.trans hs ((turn_equiv_turn_iff s).2 hvs)
  have h2 := hsize hvA
  have h3 := hsize hs
  have h4 := Nat.find_min' hP ⟨v, _, hv, hvA, rfl⟩
  rcases hb with hb | ⟨hb, hb'⟩
  · lia
  · have h5 := Nat.find_min' hQ ⟨v, _, hv, hvA, by lia, rfl⟩
    lia

/-- A word that makes the same disc as another one is within the same bounds. -/
theorem IsWord.cons_of_equiv (hw : IsWord m S w) (hw0 : w ≠ []) (hs : ¬ (made S w).Shrinks)
    (hv : IsWord m S v) (hk : IsLetter (made S v).rim.length k)
    (h : made S w ≈ (made S (k :: v)).turn s) : IsWord m S (k :: v) := by
  have hl : (made S w).rim.length = (made S (k :: v)).rim.length := by rw [h.1, length_rim_turn]
  have hn := size_eq_of_equiv_turn h hs
  cases hw with
  | nil => exact absurd rfl hw0
  | cons _ _ h4 hm => exact hv.cons hk (hl ▸ h4) (hl ▸ hn ▸ hm)

/-- **The beginning of a first word is a first word.** -/
theorem IsLeast.of_cons (hm : ∀ n, m n ≤ 8) (hS : S.IsGrown 10 ∧ S.rim.length ∈ [4, 6, 8])
    (h : IsLeast m S (i :: w)) : IsLeast m S w := by
  obtain ⟨hw, hs, hb⟩ := h
  have hw' := hw
  cases hw' with
  | cons h hi h4 h8 =>
    obtain ⟨hg, hl⟩ := h.isGrown hm hS
    have hi' : CanRead (made S w).rim.length i := hi.canRead (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      omega)
    refine ⟨h, fun h' => hs (h'.step hg.isWellFormed hi'), fun v s hv hvs hvw => ?_⟩
    obtain ⟨k, hk, s', hs'⟩ := hv.exists_step hm hS hg.isWellFormed hvs hi'
    have hk64 := hk.lt
    exact hb _ _ (hw.cons_of_equiv (List.cons_ne_nil _ _) hs hv hk hs') hs' (hvw.cons hk64)

/-- The letter `i` need not follow the word `w`: it makes no part of a least diagram, or a disc that
arises from a word before `w`, too. -/
def IsStruck (m : ℕ → ℕ) (S : Disc) (w : List ℕ) (i : ℕ) : Prop :=
  (made S (i :: w)).Shrinks ∨ ∃ v k s, IsBefore v w ∧ IsWord m S (k :: v) ∧
    made S (i :: w) ≈ (made S (k :: v)).turn s

/-- Letters that need not follow a word do not occur in first words. -/
theorem IsLeast.not_isStruck (h : IsLeast m S (i :: w)) : ¬ IsStruck m S w i := by
  rintro (h' | ⟨v, k, s, hb, hv, hs⟩)
  · exact h.not_shrinks h'
  · cases hv with
    | cons hv hk h4 h8 =>
      have := hk.lt
      exact h.not_isBefore _ s (hv.cons hk h4 h8) hs (hb.cons this)

/-- A letter need not follow a word if a letter on an earlier word makes the same disc. -/
theorem IsWord.isStruck (hm : ∀ n, m n ≤ 8) (hS : S.IsGrown 10 ∧ S.rim.length ∈ [4, 6, 8])
    (hw : IsWord m S (i :: w)) (hv : IsWord m S v) (hb : IsBefore v w) (hA : A.IsWellFormed)
    (hs : A ≈ (made S v).turn s) (hk : CanRead A.rim.length k) {t : ℕ}
    (h : made S (i :: w) ≈ (A.step k).turn t) : IsStruck m S w i := by
  by_cases h' : (made S (i :: w)).Shrinks
  · exact Or.inl h'
  obtain ⟨j, hj, s', hs'⟩ := hv.exists_step hm hS hA hs hk
  have e := Setoid.trans h ((turn_equiv_turn_iff t).2 hs')
  rw [turn_turn] at e
  exact Or.inr ⟨v, j, _, hb, hw.cons_of_equiv (List.cons_ne_nil _ _) h' hv hj e, e⟩

end RefinedNotions.JonesUnknot
