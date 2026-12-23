/-
The double delooping of the integers modulo four, bundled as a symmetric monoidal bicategory.
-/
import Canon.Lemmas.Bicategory.DeloopFour
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricHomomorphism

/-!
# The double delooping of `ℤ/4` as a bundled symmetric monoidal bicategory

`DeloopFour.symMonBicat p m y` bundles the bicategory `DeloopFour.Deloop` (one object, one
1-cell, the elements of `ℤ/4` as 2-cells) with the monoidal structure `DeloopFour.monoidal p m`
and the symmetric structure `DeloopFour.symmetricOver p m y` over it: the pentagonator and the
outer 2-unitors have value `p`, the middle 2-unitor has value `m`, the hexagonators have values
`R = 2p + y` and `S = y`, and the syllepsis has value `-(R + S)`.
-/

namespace CategoryTheory.Bicategory.DeloopFour

/-- The symmetric monoidal bicategory on the double delooping of `ℤ/4` with structure constants
`p`, `m`, `y`: pentagonator and outer 2-unitors `p`, middle 2-unitor `m`, hexagonators
`R = 2p + y` and `S = y`, syllepsis `-(R + S)`. -/
abbrev symMonBicat (p m y : ZMod 4) : SymMonBicat.{0, 0, 0} :=
  ⟨Deloop, monoidal p m, (symmetricOver p m y).toSyllepticMonoidalBicategory,
    (symmetricOver p m y).symmetric⟩

end CategoryTheory.Bicategory.DeloopFour
