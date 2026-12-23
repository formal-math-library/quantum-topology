import Canon.Lemmas.Bicategory.CodiscreteGray
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Star.Free
import Mathlib.Tactic.NormNum

/-!
# Words as objects and as 1-morphisms

In the semistrict monoidal 2-category `CodiscreteGray.monoidal` of the words in two letters, with
rational numbers as 2-morphisms, every word `x` has a dual object, the reversed word with the two
letters exchanged, and two folds: the reversed word as `i_x` and the dual word as `e_x`.  Here the
snakes and the mates are words too, and different composites are different words.

## Main definitions

* `Supplements.CodiscreteGray.WordObj`: the objects.
* `Supplements.CodiscreteGray.dualWord`, `dualObject`: the dual of a word and of an object.
* `Supplements.CodiscreteGray.wordCoev`, `wordEv`: the folds.
* `Supplements.CodiscreteGray.weight`: a multiplicative number of a word, `2` for the letter
  `true` and `1 / 2` for the letter `false`.
-/

open CategoryTheory Bicategory

namespace Supplements.CodiscreteGray

/-- The dual of a word in the letters `true` and `false`: the letters are exchanged and their order
is reversed. -/
def dualWord (w : FreeMonoid Bool) : FreeMonoid Bool :=
  FreeMonoid.map (!·) (star w)

/-- The dual of the empty word is empty. -/
@[simp]
theorem dualWord_one : dualWord 1 = 1 :=
  rfl

/-- The dual of a product is the product of the duals in the opposite order. -/
@[simp]
theorem dualWord_mul (v w : FreeMonoid Bool) : dualWord (v * w) = dualWord w * dualWord v := by
  simp [dualWord]

/-- The dual of the dual of a word is the word. -/
@[simp]
theorem dualWord_dualWord (w : FreeMonoid Bool) : dualWord (dualWord w) = w := by
  induction w using FreeMonoid.inductionOn' with
  | one => rfl
  | of_mul b w ih =>
    rw [dualWord_mul, dualWord_mul, ih]
    cases b <;> rfl

/-- The number `2 ^ (a - b)` of a word with `a` letters `true` and `b` letters `false`. -/
def weight : FreeMonoid Bool →* ℚˣ :=
  FreeMonoid.lift fun b => if b then Units.mk0 2 two_ne_zero else (Units.mk0 2 two_ne_zero)⁻¹

/-- The number of the dual of a word is the inverse of the number of the word. -/
@[simp]
theorem weight_dualWord (w : FreeMonoid Bool) : weight (dualWord w) = (weight w)⁻¹ := by
  induction w using FreeMonoid.inductionOn' with
  | one => simp
  | of_mul b w ih =>
    rw [dualWord_mul, map_mul, map_mul, ih, mul_inv_rev]
    congr 1
    cases b <;> simp [dualWord, weight]

/-- The objects: words in two letters, between which the words in two letters are 1-morphisms and
the rational numbers 2-morphisms. -/
abbrev WordObj : Type :=
  Obj (FreeMonoid Bool) (FreeMonoid Bool) ℚ

/-- The dual object of a word is the dual word. -/
def dualObject (x : WordObj) : WordObj :=
  ⟨dualWord x.as⟩

/-- The word of the dual object. -/
@[simp]
theorem dualObject_as (x : WordObj) : (dualObject x).as = dualWord x.as :=
  rfl

/-- The fold `i_x` of a word `x` is the reversed word. -/
def wordCoev (x : WordObj) :
    (monoidal (FreeMonoid Bool) (FreeMonoid Bool) ℚ).tensorUnit ⟶
      (monoidal (FreeMonoid Bool) (FreeMonoid Bool) ℚ).tensorObj (dualObject x) x :=
  hom _ _ (star x.as)

/-- The fold `e_x` of a word `x` is the dual word. -/
def wordEv (x : WordObj) :
    (monoidal (FreeMonoid Bool) (FreeMonoid Bool) ℚ).tensorObj x (dualObject x) ⟶
      (monoidal (FreeMonoid Bool) (FreeMonoid Bool) ℚ).tensorUnit :=
  hom _ _ (dualWord x.as)

/-- The element of the fold `i_x`. -/
@[simp]
theorem wordCoev_elt (x : WordObj) : Hom.elt (wordCoev x) = star x.as :=
  rfl

/-- The element of the fold `e_x`. -/
@[simp]
theorem wordEv_elt (x : WordObj) : Hom.elt (wordEv x) = dualWord x.as :=
  rfl

end Supplements.CodiscreteGray
