import Canon.AlgebraicTopology.DoldKan.GammaLax

namespace GammaLaxSanity

open CategoryTheory MonoidalCategory DGNerve

/-- Canon's degreewise Alexander–Whitney maps commute with the differentials, in every degree. -/
theorem awComm_row (X Y : SimplicialObject A) : AWComm X Y := nLaws.aw X Y

/-- The unit of the forgetful lax structure sends the point to `1 : ℤ`. -/
theorem forgetLax_ε_row (u : 𝟙_ (Type)) :
    (forgetLax.ε : 𝟙_ (Type) ⟶ _) u = (1 : ℤ) :=
  forgetPin'.1 u

end GammaLaxSanity

