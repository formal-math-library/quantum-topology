/-
The flips of the category of spin surfaces.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.Category
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.Flip
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Universal.Channel

/-!
# The flips of spin surfaces

The cylinder of a spin surface with the marks changed at one end is natural in the surface,
multiplicative under disjoint union and an involution, and trivial on the empty surface.

## Main definitions

* `BordismB.ExtendedSpinSurface.flips`.
-/

open CategoryTheory MonoidalCategory
open Canon (SpinLinkedBordism)
open Canon.SpinLinkedBordism (idCylinder)

noncomputable section

namespace BordismB.ExtendedSpinSurface

variable {S T : ExtendedSpinSurface}

/-- The flip followed by a morphism flips the incoming end. -/
theorem flipIn_comp_homMk (M : SpinLinkedBordism S T) :
    homMk (idCylinder S).flipIn ≫ homMk M = homMk M.flipIn :=
  Quotient.sound (((idCylinder S).flipIn_comp M).symm.trans
    ((SpinLinkedBordism.idCylinder_comp M).flipEnds _ _))

/-- A morphism followed by the flip flips the incoming end. -/
theorem homMk_comp_flipIn (M : SpinLinkedBordism S T) :
    homMk M ≫ homMk (idCylinder T).flipIn = homMk M.flipIn :=
  Quotient.sound
    ((((Canon.SpinLinkedBordism.IsEquivalent.refl M).comp (idCylinder T).flipIn_flipOut).trans
      ((M.comp_flipOut (idCylinder T)).symm.trans ((M.comp (idCylinder T)).flipIn_flipOut).symm)).trans
        ((SpinLinkedBordism.comp_idCylinder M).flipEnds _ _))

/-- **The flips of spin surfaces.** -/
def flips : Canon.SpinTQFT.Flips ExtendedSpinSurface where
  app S := homMk (idCylinder S).flipIn
  naturality := fun {X Y} f => by
    obtain ⟨M, rfl⟩ := homMk_surjective f
    rw [flipIn_comp_homMk, homMk_comp_flipIn]
  app_tensor X Y := Quotient.sound
    (((SpinLinkedBordism.idCylinder_sum X Y).symm.flipEnds _ _).trans
      ((idCylinder X).flipIn_sum (idCylinder Y)))
  app_unit := congrArg homMk
    (SpinLinkedBordism.flipIn_of_isEmpty (S := ExtendedSpinSurface.empty) (idCylinder ExtendedSpinSurface.empty))
  app_app X := by
    rw [flipIn_comp_homMk]
    exact Quotient.sound (idCylinder X).flipIn_flipIn

end BordismB.ExtendedSpinSurface

end
