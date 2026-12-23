import Canon.Lemmas.Bicategory.CodiscreteWords
import Canon.Lemmas.Bicategory.CongruenceGray

/-!
# Words, with 1-morphisms between words of the same parity

Consider the words in two letters, with one 1-morphism between words whose lengths have the same
parity, and the integers as 2-morphisms. Every word has a dual object with folds. There is a
multiplicative sign of the words for which the product of the signs of a word and of its dual is
`-1` when the length is odd.

## Main definitions

* `FurtherNotions.CongruenceGray.lengthSign`: the sign of the parity of the length of a word.
* `FurtherNotions.CongruenceGray.letterSign`: the sign of the parity of the number of letters `false`.
* `FurtherNotions.CongruenceGray.dualObject`: the dual object of a word.

## Main result

* `FurtherNotions.CongruenceGray.letterSign_dualWord_mul`: the product of the signs of a word and of its
  dual.
-/

open CategoryTheory Bicategory Supplements.CodiscreteGray

namespace FurtherNotions.CongruenceGray

/-- The sign of the parity of the length of a word. -/
def lengthSign : FreeMonoid Bool →* ℤˣ :=
  FreeMonoid.lift fun _ ↦ -1

/-- The sign of the parity of the number of letters `false` of a word. -/
def letterSign : FreeMonoid Bool →* ℤˣ :=
  FreeMonoid.lift fun b ↦ if b then 1 else -1

theorem letterSign_dualWord_mul (w : FreeMonoid Bool) :
    letterSign (dualWord w) * letterSign w = lengthSign w := by
  induction w using FreeMonoid.inductionOn' with
  | one => simp
  | of_mul b w ih =>
    rw [dualWord_mul, map_mul, map_mul, map_mul, mul_mul_mul_comm,
      mul_comm (letterSign (dualWord w)), mul_assoc, mul_comm, ← ih]
    cases b <;> simp [dualWord, letterSign, lengthSign, mul_comm]

@[simp]
theorem lengthSign_dualWord (w : FreeMonoid Bool) : lengthSign (dualWord w) = lengthSign w := by
  rw [← letterSign_dualWord_mul, dualWord_dualWord, mul_comm, letterSign_dualWord_mul]

/-- The dual object of a word is the dual word. -/
def dualObject (x : Obj (Con.ker lengthSign) ℤ) : Obj (Con.ker lengthSign) ℤ :=
  ⟨dualWord x.as⟩

@[simp]
theorem dualObject_as (x : Obj (Con.ker lengthSign) ℤ) : (dualObject x).as = dualWord x.as :=
  rfl

/-- The fold `i_x` of a word. -/
def wordCoev (x : Obj (Con.ker lengthSign) ℤ) : (monoidal (Con.ker lengthSign) ℤ).tensorUnit ⟶
    (monoidal (Con.ker lengthSign) ℤ).tensorObj (dualObject x) x :=
  Hom.mk (by simp [Con.ker_rel])

/-- The fold `e_x` of a word. -/
def wordEv (x : Obj (Con.ker lengthSign) ℤ) :
    (monoidal (Con.ker lengthSign) ℤ).tensorObj x (dualObject x) ⟶
      (monoidal (Con.ker lengthSign) ℤ).tensorUnit :=
  Hom.mk (by simp [Con.ker_rel])

end FurtherNotions.CongruenceGray
