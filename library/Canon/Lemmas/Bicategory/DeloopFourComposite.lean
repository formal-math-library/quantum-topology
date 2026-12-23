/-
Identities of monoidal transformations in the double delooping of `ℤ/4`.
-/
import Canon.Lemmas.Bicategory.DeloopFourSymmetric
import Canon.Lemmas.Bicategory.SymBicatGeneral

/-!
# Identity transformation data in the double delooping of `ℤ/4`

The tensor and unit cells of the identity data `idMTD` of `DeloopFour.homData`, as elements of
`ℤ/4`.
-/

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory.DeloopFour

open SymBicatGeneral

/-- The tensor cell of the identity data has value `0`. -/
theorem idMTD_tensorMod_val (k w g d : ZMod 4) :
    val ((idMTD (homData k w g d)).tensorMod pt pt).hom = 0 :=
  have core : val ((idMTD (homData 0 0 0 0)).tensorMod pt pt).hom = 0 := by decide +kernel
  core

/-- The unit cell of the identity data has value `0`. -/
theorem idMTD_unitMod_val (k w g d : ZMod 4) : val (idMTD (homData k w g d)).unitMod.hom = 0 :=
  have core : val (idMTD (homData 0 0 0 0)).unitMod.hom = 0 := by decide +kernel
  core

end CategoryTheory.Bicategory.DeloopFour
