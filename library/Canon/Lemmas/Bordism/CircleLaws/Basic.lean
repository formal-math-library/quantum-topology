/-
The reversed pair of pants is coassociative.
-/
import Canon.Lemmas.Bordism.Dagger
import Canon.Lemmas.Bordism.PantsAssoc
import Canon.Lemmas.Bordism.PantsComm
import Mathlib.RingTheory.Finiteness.Prod

/-!
# The reversed pair of pants is coassociative

* `BordismB.mk_copants_comp_whiskerLeft_mk_copants`: coassociativity of the reversed pair of pants.
-/

open CategoryTheory MonoidalCategory
open scoped TensorProduct

universe u

noncomputable section

namespace BordismB

/-- **Coassociativity of the reversed pair of pants** in the bordism category. -/
theorem mk_copants_comp_whiskerLeft_mk_copants :
    ((Hom.mk copants : circle ⟶ circle ⊗ circle) ≫
        circle ◁ (Hom.mk copants : circle ⟶ circle ⊗ circle) :
      circle ⟶ circle ⊗ (circle ⊗ circle)) =
      (Hom.mk copants : circle ⟶ circle ⊗ circle) ≫
        (Hom.mk copants : circle ⟶ circle ⊗ circle) ▷ circle ≫ (α_ circle circle circle).hom :=
  Hom.reverse_comp_whiskerLeft_reverse mk_pants_whiskerRight_comp_mk_pants

end BordismB
