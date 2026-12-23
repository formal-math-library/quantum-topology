/-
The shifted identity webs of nFoam.
-/
import Canon.Bicategory.ShiftedIdempotentCompletion
import Canon.FoamCategories.NFoam

/-!
# Shifted identity webs

* `FoamCat.qIdentity`: the identity web `q^j 1` of an object, in the idempotent completion.
-/

universe u

noncomputable section

open CategoryTheory CategoryTheory.Bicategory

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ}

/-- The shifted identity web `q^j 1` of an object, as a 1-morphism of the completed category:
`q^j` is the shift `-j` of `Shifted`. -/
def qIdentity (a : NFoam k n) (j : ℤ) : Idempotents.Karoubi (a ⟶ a) :=
  (Idempotents.toKaroubi (a ⟶ a)).obj (Shifted.oneSum (Shifted.Hom.mk (𝟙 (underObj a)) (-j)))

end FoamCat

end
