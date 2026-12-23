/-
Loops of the cup of a pair of one colour on the slots.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Steps.Heads
import Canon.Lemmas.BordismPresentation.Presentation.Push.Moves

/-!
# Loops on the slots of a pair

A pair of one colour is the cup of the pair followed by pants, acting by the colour.  So an
automorphism of that cup gives one of the pair on the slots.

## Main definitions

* `Push.slotLoop`: the automorphism of the pair given by one of its cup.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData

noncomputable section

namespace BordismPresentation.Push

open MappingClass

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a : M}
  {m : tensorObj a a ⟶ a}

/-- An automorphism of a 1-cell from the unit, at the cup of it at the head. -/
def cupLoop (k : unit ⟶ a) (X : M) : Aut k →* Aut (Forest.cupHead k X) :=
  (beforeHom (leftUnitor X).inv (tensorHom k (𝟙 X))).comp
    { toFun := fun x => tensorIso x (Iso.refl (𝟙 X))
      map_one' := tensorIso_refl k (𝟙 X)
      map_mul' := fun x y => Iso.ext (by
        show tensorHom₂ (y.hom ≫ x.hom) (𝟙 (𝟙 X)) =
          tensorHom₂ y.hom (𝟙 (𝟙 X)) ≫ tensorHom₂ x.hom (𝟙 (𝟙 X))
        rw [← HomFunctor.tensorHom₂_comp, Category.comp_id]) }

/-- An automorphism of the cup of a pair followed by pants, on a pair of one colour in the
slots. -/
def slotLoop (α : tensorHom m (𝟙 a) ≫ m ≅ (associator a a a).hom ≫ tensorHom (𝟙 a) m ≫ m)
    (k : unit ⟶ tensorObj a a) {q : ℕ} (c : Fin q) :
    Aut (k ≫ m) →* Aut (Forest.pairAct m k c c) :=
  (carryHom (Forest.loopPadded m α k c).symm).comp
    ((afterHom _ (Forest.act m q c)).comp (cupLoop (k ≫ m) (Forest.slots a q)))

end BordismPresentation.Push
