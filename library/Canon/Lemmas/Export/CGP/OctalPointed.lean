/-
A pointed ribbon category of eighth roots of unity modulo 17.
-/
import Canon.Lemmas.TensorCat.PointedExamples
import Mathlib.Data.ZMod.Basic

/-!
# The octal pointed category

The braided category of the bicharacter `2 ^ (x * y)` on `ℤ/8` with values in `(ℤ/17)ˣ`, with the
ribbon twist `x ↦ 2 ^ (x ^ 2)`, a category in which values of diagrams are decidable.

## Main definitions

* `Export.octalBicharacter`, `Export.octalTwist`: the bicharacter and the twist.
* `Export.octalObject`: the simple objects.
-/

open CategoryTheory MonoidalCategory TensorCat TensorCat.Pointed

noncomputable section

namespace Export

/-- The unit `2` of `ℤ/17`, a primitive eighth root of unity. -/
def eighthRoot : (ZMod 17)ˣ := ⟨2, 9, by decide, by decide⟩

/-- The bicharacter `2 ^ (x * y)` on `ℤ/8` with values in `(ℤ/17)ˣ`. -/
def octalBicharacter : Bicharacter (ZMod 8) (ZMod 17) where
  toFun x y := eighthRoot ^ (x.val * y.val)
  map_add_left := by decide
  map_add_right := by decide

/-- The twist `2 ^ (x ^ 2)` of the pointed category of `octalBicharacter`. -/
def octalTwist : 𝟭 (Pointed octalBicharacter) ≅ 𝟭 (Pointed octalBicharacter) :=
  autOfUnits fun x => eighthRoot ^ (x.val * x.val)

/-- The twist of the octal pointed category is a ribbon structure. -/
theorem isRibbon_octalTwist : IsRibbon octalTwist :=
  (isRibbon_autOfUnits_iff _).2 ⟨(isTwist_autOfUnits_iff _).2 (by decide), by decide⟩

/-- The object of degree `x`. -/
def octalObject (x : ZMod 8) : Pointed octalBicharacter := ⟨x⟩

end Export

end
