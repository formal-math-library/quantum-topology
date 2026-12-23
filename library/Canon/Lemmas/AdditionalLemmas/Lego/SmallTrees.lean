/-
The bracketings of at most four letters.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.Model

/-!
# Small bracketings

Two letters have one bracketing, three have two, which differ by a rotation, and four have five, which
rotations join to a pentagon.

## Main definitions

* `AdditionalLemmas.Lego.dot`, `AdditionalLemmas.Lego.pair`: the bracketings of one and of two letters.

## Main results

* `AdditionalLemmas.Lego.eq_of_size_eq_two`, `AdditionalLemmas.Lego.rotates_of_ne`
* `AdditionalLemmas.Lego.cases_of_size_eq_four`, `AdditionalLemmas.Lego.cases_of_rotates`
-/

open BordismPresentation BordismPresentation.GenusZero
open Bracketing (join)

namespace AdditionalLemmas.Lego

/-- The bracketing of one letter. -/
abbrev dot : Bracketing Unit := .leaf ()

/-- The bracketing of two letters. -/
abbrev pair : Bracketing Unit := join dot dot

variable {t t' t'' : Bracketing Unit}

/-- One letter has one bracketing. -/
theorem eq_of_size_eq_one (h : size t = 1) : t = dot := by
  cases t with
  | leaf a => rfl
  | join l r =>
    have := one_le_size l
    have := one_le_size r
    rw [size_join] at h
    omega

/-- Two letters have one bracketing. -/
theorem eq_of_size_eq_two (h : size t = 2) : t = pair := by
  cases t with
  | leaf a => cases h
  | join l r =>
    have := one_le_size l
    have := one_le_size r
    rw [size_join] at h
    rw [eq_of_size_eq_one (t := l) (by omega), eq_of_size_eq_one (t := r) (by omega)]

/-- Three letters have two bracketings. -/
theorem cases_of_size_eq_three (h : size t = 3) : t = join pair dot ∨ t = join dot pair := by
  cases t with
  | leaf a => cases h
  | join l r =>
    have := one_le_size l
    have := one_le_size r
    rw [size_join] at h
    obtain hl | hl : size l = 2 ∨ size l = 1 := by omega
    · exact .inl (by rw [eq_of_size_eq_two hl, eq_of_size_eq_one (t := r) (by omega)])
    · exact .inr (by rw [eq_of_size_eq_one hl, eq_of_size_eq_two (t := r) (by omega)])

/-- The bracketings of three letters differ by a rotation. -/
theorem rotates_of_ne (h : size t = 3) (h' : size t' = 3) (hne : t ≠ t') :
    t.Rotates t' ∨ t'.Rotates t := by
  obtain rfl | rfl := cases_of_size_eq_three h <;> obtain rfl | rfl := cases_of_size_eq_three h'
  exacts [absurd rfl hne, .inl (.root _ _ _), .inr (.root _ _ _), absurd rfl hne]

/-- There are no others. -/
theorem eq_or_eq_of_ne (h : size t = 3) (h' : size t' = 3) (hne : t ≠ t') (h'' : size t'' = 3) :
    t'' = t ∨ t'' = t' := by
  obtain rfl | rfl := cases_of_size_eq_three h <;> obtain rfl | rfl := cases_of_size_eq_three h' <;>
    obtain rfl | rfl := cases_of_size_eq_three h'' <;> simp at hne ⊢

/-- Four letters have five bracketings. -/
theorem cases_of_size_eq_four (h : size t = 4) :
    t = join (join pair dot) dot ∨ t = join (join dot pair) dot ∨ t = join dot (join pair dot) ∨
      t = join dot (join dot pair) ∨ t = join pair pair := by
  cases t with
  | leaf a => cases h
  | join l r =>
    have := one_le_size l
    have := one_le_size r
    rw [size_join] at h
    obtain hl | hl | hl : size l = 3 ∨ size l = 1 ∨ size l = 2 := by omega
    · rw [eq_of_size_eq_one (t := r) (by omega)]
      obtain rfl | rfl := cases_of_size_eq_three hl <;> simp
    · rw [eq_of_size_eq_one hl]
      obtain rfl | rfl := cases_of_size_eq_three (t := r) (by omega) <;> simp
    · rw [eq_of_size_eq_two hl, eq_of_size_eq_two (t := r) (by omega)]
      simp

/-- Rotations of a bracketing happen at the root or in one of the two blocks. -/
theorem rotates_join_iff {l r : Bracketing Unit} : (join l r).Rotates t' ↔
    (∃ a b, l = join a b ∧ t' = join a (join b r)) ∨ (∃ l', l.Rotates l' ∧ t' = join l' r) ∨
      ∃ r', r.Rotates r' ∧ t' = join l r' := by
  constructor
  · rintro (_ | ⟨_, h⟩ | ⟨_, h⟩)
    exacts [.inl ⟨_, _, rfl, rfl⟩, .inr (.inl ⟨_, h, rfl⟩), .inr (.inr ⟨_, h, rfl⟩)]
  · rintro (⟨a, b, rfl, rfl⟩ | ⟨l', h, rfl⟩ | ⟨r', h, rfl⟩)
    exacts [.root _ _ _, .left _ h, .right _ h]

theorem not_rotates_leaf : ¬ (Bracketing.leaf ()).Rotates t' := nofun

/-- The rotations of the bracketings of four letters form a pentagon. -/
theorem cases_of_rotates (h : size t = 4) (hr : t.Rotates t') :
    t = join (join pair dot) dot ∧ t' = join (join dot pair) dot ∨
      t = join (join dot pair) dot ∧ t' = join dot (join pair dot) ∨
        t = join dot (join pair dot) ∧ t' = join dot (join dot pair) ∨
          t = join (join pair dot) dot ∧ t' = join pair pair ∨
            t = join pair pair ∧ t' = join dot (join dot pair) := by
  obtain rfl | rfl | rfl | rfl | rfl := cases_of_size_eq_four h <;>
    simp [rotates_join_iff, not_rotates_leaf] at hr ⊢ <;> tauto

/-- The bracketings of four letters in which two neighbours form a node differ by a rotation. -/
theorem rotates_of_mem_pieces {i : ℕ} (h : size t = 4) (h' : size t' = 4) (hi : (i, 1, 1) ∈ pieces 0 t)
    (hi' : (i, 1, 1) ∈ pieces 0 t') : t = t' ∨ t.Rotates t' ∨ t'.Rotates t := by
  obtain rfl | rfl | rfl | rfl | rfl := cases_of_size_eq_four h <;>
  obtain rfl | rfl | rfl | rfl | rfl := cases_of_size_eq_four h' <;>
  simp [pieces, size_join, size_leaf, rotates_join_iff, not_rotates_leaf] at hi hi' ⊢ <;> omega

end AdditionalLemmas.Lego
