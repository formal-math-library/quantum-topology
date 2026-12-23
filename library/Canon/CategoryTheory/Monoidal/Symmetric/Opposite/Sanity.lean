import Canon.CategoryTheory.Monoidal.Symmetric.Opposite
import Mathlib.CategoryTheory.Monoidal.Types.Basic

open CategoryTheory MonoidalCategory Opposite

namespace SymmetricOpposite.Sanity

universe u w

section General

variable {C : Type u} [Category.{w} C] [MonoidalCategory C] [SymmetricCategory C]

/-- The braided part of the instance is Mathlib's braided structure of the opposite category: no
second braiding of `Cᵒᵖ` is introduced. -/
theorem toBraidedCategory_eq :
    (SymmetricCategory.opposite (C := C)).toBraidedCategory =
      _root_.instBraidedCategoryOpposite :=
  rfl

/-- The braided instance found on `Cᵒᵖ` is the braided part of the symmetric instance found on
`Cᵒᵖ`. -/
theorem braided_inferInstance_eq :
    (inferInstance : BraidedCategory Cᵒᵖ) =
      (inferInstance : SymmetricCategory Cᵒᵖ).toBraidedCategory :=
  rfl

/-- On components the braiding of `Cᵒᵖ` is the opposite of the braiding of `C`, the two factors
exchanged. -/
theorem braiding_hom (X Y : Cᵒᵖ) : (β_ X Y).hom = (β_ Y.unop X.unop).hom.op :=
  rfl

/-- The symmetry law in `Cᵒᵖ`. -/
theorem braiding_braiding (X Y : Cᵒᵖ) : (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) :=
  SymmetricCategory.symmetry X Y

end General

/-- The symmetric structure of `Typeᵒᵖ` is found. -/
example : SymmetricCategory (Type)ᵒᵖ := inferInstance

/-- On `Typeᵒᵖ` the braided instance that instance search finds is the braided part of the
symmetric one. -/
theorem type_braided_inferInstance_eq :
    (inferInstance : BraidedCategory (Type)ᵒᵖ) =
      (inferInstance : SymmetricCategory (Type)ᵒᵖ).toBraidedCategory :=
  rfl

/-- The braiding of `Typeᵒᵖ` at `Fin 2`, `Fin 3` is the swap of the two factors. -/
theorem type_braiding_apply (x : Fin 3 × Fin 2) :
    (β_ (op (Fin 2)) (op (Fin 3))).hom.unop x = (x.2, x.1) :=
  rfl

/-- The braiding of `Typeᵒᵖ` squared is the identity at `Fin 2`, `Fin 3`. -/
theorem type_braiding_braiding :
    (β_ (op (Fin 2)) (op (Fin 3))).hom ≫ (β_ (op (Fin 3)) (op (Fin 2))).hom =
      𝟙 (op (Fin 2) ⊗ op (Fin 3)) :=
  SymmetricCategory.symmetry _ _

/-- Teeth: the braiding of `Typeᵒᵖ` at `Bool`, `Bool` is not the identity; it moves
`(true, false)`. -/
theorem type_braiding_bool : (β_ (op Bool) (op Bool)).hom.unop (true, false) = (false, true) :=
  rfl

end SymmetricOpposite.Sanity
