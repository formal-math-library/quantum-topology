/-
Rotations connect all binary bracketings of a word.
-/
import Mathlib.Data.Tree.Basic
import Mathlib.Logic.Relation

/-!
# Rotations of binary bracketings

The bracketings of a word are binary trees whose leaves carry its letters in order.  A rotation
replaces a subtree `(a b) c` by `a (b c)`.  Rotations and their inverses connect all bracketings
of one word.

## Main results

* `BordismPresentation.GenusZero.Bracketing.rotationEquiv_of_word_eq`.
-/

namespace BordismPresentation.GenusZero

universe u

/-- A bracketing of a nonempty word in `α`: a binary tree with a letter at each leaf. -/
inductive Bracketing (α : Type u) : Type u
  | leaf (a : α)
  | join (l r : Bracketing α)

namespace Bracketing

variable {α : Type u}

/-- The word of a bracketing, read from the left. -/
def word : Bracketing α → List α
  | leaf a => [a]
  | join l r => l.word ++ r.word

/-- A word of a bracketing is not empty. -/
theorem word_ne_nil : ∀ t : Bracketing α, t.word ≠ []
  | leaf _ => by simp [word]
  | join l _ => by simp [word, word_ne_nil l]

/-- One rotation somewhere in the tree. -/
inductive Rotates : Bracketing α → Bracketing α → Prop
  | root (a b c : Bracketing α) : Rotates (join (join a b) c) (join a (join b c))
  | left {l l' : Bracketing α} (r : Bracketing α) : Rotates l l' → Rotates (join l r) (join l' r)
  | right (l : Bracketing α) {r r' : Bracketing α} : Rotates r r' → Rotates (join l r) (join l r')

/-- Rotations do not change the word. -/
theorem Rotates.word_eq {s t : Bracketing α} (h : Rotates s t) : s.word = t.word := by
  induction h <;> simp_all [word]

/-- Bracketings connected by rotations and their inverses. -/
abbrev RotationEquiv : Bracketing α → Bracketing α → Prop :=
  Relation.EqvGen Rotates

/-- Rotations of a left block rotate the whole. -/
theorem RotationEquiv.left {l l' : Bracketing α} (r : Bracketing α) (h : RotationEquiv l l') :
    RotationEquiv (join l r) (join l' r) := by
  induction h with
  | rel x y h => exact .rel _ _ (.left r h)
  | refl x => exact .refl _
  | symm x y _ ih => exact .symm _ _ ih
  | trans x y z _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- Rotations of a right block rotate the whole. -/
theorem RotationEquiv.right (l : Bracketing α) {r r' : Bracketing α} (h : RotationEquiv r r') :
    RotationEquiv (join l r) (join l r') := by
  induction h with
  | rel x y h => exact .rel _ _ (.right l h)
  | refl x => exact .refl _
  | symm x y _ ih => exact .symm _ _ ih
  | trans x y z _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- The bracketing from the right of a word with first letter `a`. -/
def comb : α → List α → Bracketing α
  | a, [] => leaf a
  | a, b :: w => join (leaf a) (comb b w)

/-- The word of the comb. -/
theorem word_comb : ∀ (a : α) (w : List α), (comb a w).word = a :: w
  | a, [] => rfl
  | a, b :: w => by simp [comb, word, word_comb b w]

/-- A comb with another comb appended rotates to the comb of the whole word. -/
theorem rotationEquiv_join_comb : ∀ (a : α) (v : List α) (b : α) (w : List α),
    RotationEquiv (join (comb a v) (comb b w)) (comb a (v ++ b :: w))
  | _, [], _, _ => .refl _
  | a, c :: v, b, w =>
    .trans _ _ _ (.rel _ _ (.root _ _ _))
      (RotationEquiv.right (leaf a) (rotationEquiv_join_comb c v b w))

/-- Every bracketing rotates to the comb of its word. -/
theorem rotationEquiv_comb : ∀ (t : Bracketing α) {a : α} {w : List α}, t.word = a :: w →
    RotationEquiv t (comb a w)
  | leaf b, a, w, h => by
    obtain ⟨rfl, rfl⟩ : b = a ∧ [] = w := by simpa [word] using h
    exact .refl _
  | join l r, a, w, h => by
    obtain ⟨b, v, hl⟩ := List.exists_cons_of_ne_nil l.word_ne_nil
    obtain ⟨c, u, hr⟩ := List.exists_cons_of_ne_nil r.word_ne_nil
    obtain ⟨rfl, rfl⟩ : b = a ∧ v ++ c :: u = w := by simpa [word, hl, hr] using h
    exact .trans _ _ _
      (.trans _ _ _ ((rotationEquiv_comb l hl).left r) ((rotationEquiv_comb r hr).right _))
      (rotationEquiv_join_comb b v c u)

/-- Rotations connect all bracketings of one word. -/
theorem rotationEquiv_of_word_eq {s t : Bracketing α} (h : s.word = t.word) :
    RotationEquiv s t := by
  obtain ⟨a, w, hs⟩ := List.exists_cons_of_ne_nil s.word_ne_nil
  exact .trans _ _ _ (rotationEquiv_comb s hs) (.symm _ _ (rotationEquiv_comb t (h ▸ hs)))

end Bracketing

end BordismPresentation.GenusZero
