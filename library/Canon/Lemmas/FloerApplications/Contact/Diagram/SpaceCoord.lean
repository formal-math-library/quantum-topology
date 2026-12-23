/-
Three-space as a plane and a height.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Three-space as a plane and a height

## Main definitions

* `FarFloer.Contact.spaceCoord`: the linear equivalence of three-space with the product of the
  complex plane and the line.
-/

noncomputable section

namespace FarFloer.Contact

/-- A point of three-space as a point of the plane and a height. -/
def spaceCoord : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℂ × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => (⟨x 0, x 1⟩, x 2)
      map_add' := fun x y => Prod.ext (Complex.ext rfl rfl) rfl
      map_smul' := fun c x => Prod.ext (Complex.ext (by simp) (by simp)) rfl
      invFun := fun y => !₂[y.1.re, y.1.im, y.2]
      left_inv := fun x => by ext k; fin_cases k <;> rfl
      right_inv := fun y => rfl }

end FarFloer.Contact
