/-
Letters for two crossings at once, twisted round each other.
-/
import Canon.JonesUnknot.Proofs.Halves.ExchangeLetters

/-!
# Clasps across the rim of a disc

Two crossings that are joined with each other by two arcs, and with a disc by one arc each, can be
added to the disc one after the other, but then more arcs than before leave the disc for a moment.
Where this is not wanted, such a clasp is a letter of its own.

## Main definitions

* `RefinedNotions.JonesUnknot.spell`: the letters of single crossings that a letter stands for.
* `RefinedNotions.JonesUnknot.Disc.step`: the disc with the crossings of a letter.

## Main result

* `RefinedNotions.JonesUnknot.Disc.turn_step`: the letters on a picture.
-/

namespace RefinedNotions.JonesUnknot

open Disc

/-- The letters of single crossings that a letter stands for.  For `i < 48` it is the letter `i`
itself.  The letter `48 + 2 * p + b` stands for a clasp on the arcs `p` and `p + 1` of the rim of a
disc with `8` arcs on its rim; `b` is the label of its first crossing. -/
def spell (i : ℕ) : List ℕ := if i < 48 then [i] else [6 * (i / 2 - 24) + i % 2, 11 - i % 2]

/-- The letter can be read on a disc with `m` arcs on its rim. -/
def CanRead (m i : ℕ) : Prop := i < 48 ∧ 3 ≤ m ∨ 48 ≤ i ∧ i < 64 ∧ m = 8

instance (m i : ℕ) : Decidable (CanRead m i) := by unfold CanRead; infer_instance

/-- The letter stands for a place on the rim of a disc with `m` arcs on its rim. -/
def IsLetter (m i : ℕ) : Prop := if i < 48 then i < 6 * m else i < 64 ∧ m = 8

/-- Letters are less than `64`. -/
theorem IsLetter.lt {m i : ℕ} (h : IsLetter m i) : i < 64 := by
  unfold IsLetter at h
  split_ifs at h with h1
  exacts [h1.trans (by norm_num), h.1]

/-- A letter on the rim can be read. -/
theorem IsLetter.canRead {m i : ℕ} (h : IsLetter m i) (hm : 3 ≤ m) : CanRead m i := by
  unfold IsLetter at h
  split_ifs at h with h1
  exacts [Or.inl ⟨h1, hm⟩, Or.inr ⟨not_lt.1 h1, h⟩]

/-- The number of arcs on the rim after a letter. -/
def endsAfter (m i : ℕ) : ℕ := if i < 48 then m + 2 - 2 * (i % 6 / 2) else m

/-- The letter that a letter on the picture `s` stands for on the disc itself. -/
def turnedStep (m s i : ℕ) : ℕ :=
  if i < 48 then turnedLetter m s i else
    48 + 2 * ((bif s / 2 % 2 == 1 then 38 - s / 4 - i / 2 else s / 4 + i / 2) % 8) +
      ((i % 2) ^^^ (s % 2))

/-- The picture that is left when the letter `i` has been read on the picture `s`. -/
def afterStep (m s i : ℕ) : ℕ := if i < 48 then turnAfter m s i else s % 4

/-- The letter that a letter on a picture stands for is one of the same kind. -/
theorem turnedStep_spec {m i : ℕ} (hm : m ≤ 8) (hi : CanRead m i) (s : ℕ) :
    (turnedStep m s i < 48 ↔ i < 48) ∧ IsLetter m (turnedStep m s i) ∧
      endsAfter m (turnedStep m s i) = endsAfter m i := by
  have h2 : (i % 2) ^^^ (s % 2) < 2 := by
    have : ∀ a < 2, ∀ b < 2, (a ^^^ b) < 2 := by decide
    exact this _ (Nat.mod_lt i two_pos) _ (Nat.mod_lt s two_pos)
  unfold turnedStep endsAfter IsLetter
  rcases hi with ⟨hi, h3⟩ | ⟨hi, hi', h8⟩
  · have h1 := turnedLetter_lt (m := m) (by omega) s i
    rw [if_pos hi, if_pos (by omega), if_pos (by omega), if_pos hi, turnedLetter_mod_div]
    exact ⟨iff_of_true (by omega) hi, h1, rfl⟩
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    exact ⟨iff_of_false (by omega) (by omega), ⟨by omega, h8⟩, rfl⟩

namespace Disc

/-- The disc with the crossings that a letter stands for. -/
def step (A : Disc) (i : ℕ) : Disc := (spell i).foldl act A

variable {A B : Disc} {i s : ℕ}

/-- The single letters that a letter stands for can be read, too. -/
theorem fits_spell {m : ℕ} (h : CanRead m i) : Fits m (spell i) := by
  unfold spell
  rcases h with ⟨h, h3⟩ | ⟨h, h', rfl⟩
  · rw [if_pos h]
    exact ⟨h3, trivial⟩
  · rw [if_neg (not_lt.2 h)]
    exact ⟨by norm_num, by omega, trivial⟩

/-- A well-formed code stays so when a letter is read on it. -/
theorem IsWellFormed.step (h : A.IsWellFormed) (i : ℕ) : (A.step i).IsWellFormed := h.foldl _

/-- The number of crossings after a letter. -/
theorem size_step (A : Disc) (i : ℕ) : (A.step i).size = A.size + if i < 48 then 1 else 2 := by
  unfold Disc.step spell
  split_ifs <;> rfl

/-- A letter for a single crossing. -/
theorem step_of_lt (A : Disc) (h : i < 48) : A.step i = A.act i := by
  rw [Disc.step, spell, if_pos h]
  rfl

/-- A letter for a clasp. -/
theorem step_of_le (A : Disc) (h : 48 ≤ i) :
    A.step i = (A.act (6 * (i / 2 - 24) + i % 2)).act (11 - i % 2) := by
  rw [Disc.step, spell, if_neg (not_lt.2 h)]
  rfl

/-- The number of arcs on the rim after a letter. -/
theorem length_rim_step (h : CanRead A.rim.length i) :
    (A.step i).rim.length = endsAfter A.rim.length i := by
  unfold endsAfter
  rcases h with ⟨h, h3⟩ | ⟨h, h', h8⟩
  · rw [if_pos h, step_of_lt A h, length_rim_act h3]
  · have h9 := length_rim_act (A := A) (by omega) (6 * (i / 2 - 24) + i % 2)
    rw [if_neg (not_lt.2 h), step_of_le A h, length_rim_act (by omega), h9]
    omega

/-- Equivalent discs stay so when the same letter is read on them. -/
theorem step_equiv (hA : A.IsWellFormed) (hB : B.IsWellFormed) (h : A ≈ B)
    (hi : CanRead A.rim.length i) : A.step i ≈ B.step i :=
  foldl_act_equiv _ hA hB h (fits_spell hi)

/-- A disc that is no part of a least diagram stays so when a letter is read on it. -/
theorem Shrinks.step (h : A.Shrinks) (hA : A.IsWellFormed) (hi : CanRead A.rim.length i) :
    (A.step i).Shrinks := by
  rcases hi with ⟨hi, h3⟩ | ⟨hi, -, h8⟩
  · rw [step_of_lt A hi]
    exact h.act hA h3 i
  · rw [step_of_le A hi]
    refine (h.act hA (by omega) _).act (hA.act _) ?_ _
    rw [length_rim_act] <;> omega

/-- A disc made crossing by crossing stays so when a letter for a single crossing is read. -/
theorem IsGrown.act {m : ℕ} (h : A.IsGrown m) (h4 : 4 ≤ A.rim.length)
    (hi : A.rim.length + 2 ≤ m + 2 * (i % 6 / 2)) : (A.act i).IsGrown m :=
  (h.rotate _).attach (by omega) (by omega) (by rw [length_rim_rotate]; omega) _ (by
    rw [length_rim_attach, length_rim_rotate]
    omega)

/-- A disc made crossing by crossing stays so when a letter is read; a clasp needs more room. -/
theorem IsGrown.step (h : A.IsGrown 10) (h4 : 4 ≤ A.rim.length) (h8 : A.rim.length ≤ 8)
    (hi : CanRead A.rim.length i) : (A.step i).IsGrown 10 := by
  rcases hi with ⟨hi, -⟩ | ⟨hi, -, -⟩
  · rw [step_of_lt A hi]
    exact h.act h4 (by omega)
  · rw [step_of_le A hi]
    have h9 := length_rim_act (A := A) (by omega) (6 * (i / 2 - 24) + i % 2)
    exact (h.act h4 (by omega)).act (by omega) (by omega)

/-- **A letter on a picture of a disc is a letter on the disc.**  It leads to a picture of the disc
that arises. -/
theorem turn_step {k : ℕ} (hA : A.IsGrown k) (hm : A.rim.length ≤ 8)
    (hi : CanRead A.rim.length i) (hs : s < 32) : (A.turn s).step i ≈
      (A.step (turnedStep A.rim.length s i)).turn (afterStep A.rim.length s i) := by
  have hw := hA.isWellFormed
  rcases hi with ⟨hi, h3⟩ | ⟨hi, hi', h8⟩
  · have h48 : turnedLetter A.rim.length s i < 48 :=
      (turnedLetter_lt (by omega) s i).trans_le (by omega)
    rw [turnedStep, afterStep, if_pos hi, if_pos hi, step_of_lt _ hi, step_of_lt _ h48]
    exact turn_act hw h3 s i
  · have key : ∀ s < 32, ∀ j < 16,
        let i := 48 + j
        let i' := turnedStep 8 s i
        let g := 6 * (i / 2 - 24) + i % 2
        let k := turnedLetter 8 s g
        let k' := turnedLetter 10 (turnAfter 8 s g) (11 - i % 2)
        let t := turnAfter 10 (turnAfter 8 s g) (11 - i % 2)
        let h := 6 * (i' / 2 - 24) + i' % 2
        48 ≤ i' ∧ (k = h ∧ k' = 11 - i' % 2 ∧ t = afterStep 8 s i ∨
          ∃ u < 32, exchangeLetters 8 k k' = some (h, 11 - i' % 2, u) ∧
            turnMul 8 u t = afterStep 8 s i) := by decide +kernel
    have h1 := key s hs (i - 48) (by omega)
    rw [show 48 + (i - 48) = i by omega] at h1
    simp only at h1
    obtain ⟨h2, h1⟩ := h1
    rw [h8, step_of_le _ hi, step_of_le _ h2]
    set g := 6 * (i / 2 - 24) + i % 2 with hg
    have hg0 : g % 6 / 2 = 0 := by omega
    have e1 := turn_act hw (by omega) s g
    rw [h8] at e1
    have hl : (A.act (turnedLetter 8 s g)).rim.length = 10 := by
      rw [length_rim_act (by omega), h8, turnedLetter_mod_div, hg0]
    have e2 := turn_act (hw.act (turnedLetter 8 s g)) (by omega) (turnAfter 8 s g) (11 - i % 2)
    rw [hl] at e2
    have e3 := Setoid.trans (act_equiv ((hw.turn s).act g) ((hw.act _).turn _) e1 (by
      rw [length_rim_act, length_rim_turn, h8, hg0]
      · norm_num
      · rw [length_rim_turn]
        omega) (11 - i % 2)) e2
    rcases h1 with ⟨h3, h4, h5⟩ | ⟨u, hu, h3, h4⟩
    · rwa [h3, h4, h5] at e3
    · have h5 := (isRelation_exchangeLetters h3 hu A k hA h8).equiv hu
      have h6 := length_rim_step (A := A) (i := turnedStep 8 s i) (Or.inr ⟨h2, by
        unfold turnedStep
        have : ∀ a < 2, ∀ b < 2, (a ^^^ b) < 2 := by decide
        have := this _ (Nat.mod_lt i two_pos) _ (Nat.mod_lt s two_pos)
        rw [if_neg (not_lt.2 hi)]
        omega, h8⟩)
      rw [step_of_le _ h2, endsAfter, if_neg (not_lt.2 h2), h8] at h6
      have h7 := turn_turn ((A.act (6 * (turnedStep 8 s i / 2 - 24) + turnedStep 8 s i % 2)).act
        (11 - turnedStep 8 s i % 2)) u (turnAfter 10 (turnAfter 8 s g) (11 - i % 2))
      rw [h6, h4] at h7
      rw [← h7]
      exact Setoid.trans e3 ((turn_equiv_turn_iff _).2 h5)

end Disc

/-- The letters of the word can be read one after the other on a disc with `m` arcs on its rim. -/
def CanReadAll : ℕ → List ℕ → Prop
  | _, [] => True
  | m, i :: w => CanRead m i ∧ CanReadAll (endsAfter m i) w

/-- If a word can be read, so can its beginning. -/
theorem CanReadAll.of_append {v : List ℕ} : ∀ {u : List ℕ} {m : ℕ}, CanReadAll m (u ++ v) →
    CanReadAll m u
  | [], _, _ => trivial
  | _ :: _, _, h => ⟨h.1, h.2.of_append⟩

/-- The word `u` and the letter `g` make of the disc `A` the picture `s` of what the word `v` makes
of it; if `32 ≤ s`, they make a disc that is no part of a diagram with the least number of
crossings.  Letters may stand for clasps. -/
structure Equates (A : Disc) (u : List ℕ) (g : ℕ) (v : List ℕ) (s : ℕ) : Prop where
  /-- The first word can be read on the disc. -/
  reads_left : CanReadAll A.rim.length (u ++ [g])
  /-- The second word can be read on the disc. -/
  reads_right : CanReadAll A.rim.length v
  /-- Both words make the same disc, up to its picture. -/
  equiv : s < 32 → (u.foldl step A).step g ≈ (v.foldl step A).turn s
  /-- The first word makes a disc that is no part of a least diagram. -/
  shrinks : 32 ≤ s → ((u.foldl step A).step g).Shrinks

/-- The last letter of a word can be read on the disc that the others make. -/
theorem CanReadAll.canRead {g : ℕ} : ∀ {u : List ℕ} {A : Disc},
    CanReadAll A.rim.length (u ++ [g]) → CanRead (u.foldl step A).rim.length g
  | [], _, h => h.1
  | i :: u, A, h => CanReadAll.canRead (u := u) (A := A.step i) (by
      rw [length_rim_step h.1]
      exact h.2)

/-- Relations between words of single crossings hold for the clasps that they spell. -/
theorem Relates.equates {A : Disc} {u v u' : List ℕ} {g s g' : ℕ}
    (h : Relates A u' g' (v.flatMap spell) s) (e : (u ++ [g]).flatMap spell = u' ++ [g'])
    (hl : CanReadAll A.rim.length (u ++ [g])) (hr : CanReadAll A.rim.length v) :
    Equates A u g v s := by
  have h1 : (u.foldl step A).step g = (u'.foldl act A).act g' := by
    have := congrArg (List.foldl act A) e
    rwa [List.foldl_flatMap, List.foldl_append, List.foldl_append] at this
  have h2 : v.foldl step A = (v.flatMap spell).foldl act A := by rw [List.foldl_flatMap]; rfl
  exact ⟨hl, hr, fun hs => by rw [h1, h2]; exact h.equiv hs,
    fun hs => by rw [h1]; exact h.shrinks hs⟩

end RefinedNotions.JonesUnknot
