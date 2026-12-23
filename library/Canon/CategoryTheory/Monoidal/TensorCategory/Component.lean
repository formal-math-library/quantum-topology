import Canon.CategoryTheory.Monoidal.TensorCategory.Multiring
import Canon.RepresentationTheory.Modular.GAlgebra
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic


universe v u

namespace CategoryTheory

open Limits

namespace MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The component of the unit object that belongs to an endomorphism `p` of the unit: the image
object of `p`. At a primitive idempotent `p_i` of the endomorphism ring of the unit this is the
object `1_i`, and the morphism `Limits.image.ι p_i` is its inclusion in the unit.

See more: egno-tensor-categories p.86
Convention: defined for every endomorphism `p` of the unit of a monoidal category with images, as the image object of `p`; the page's `1_i` is the value at a primitive idempotent `p_i` (Mathlib's `IsPrimitiveIdempotentElem`), a subobject of the unit by Mathlib's `Limits.image.ι p`. -/
noncomputable abbrev unitComponent [HasImages C] (p : 𝟙_ C ⟶ 𝟙_ C) : C := image p

def componentSubcategory [HasImages C] (p q : 𝟙_ C ⟶ 𝟙_ C) : ObjectProperty C :=
  (tensorLeft (unitComponent p) ⋙ tensorRight (unitComponent q)).essImage

section Matrix

variable [Preadditive C] [MonoidalPreadditive C] [HasFiniteBiproducts C]

variable (n : ℕ) (C) in
noncomputable def diagonalMon : Mon C where
  X := ⨁ fun _ : Fin n => 𝟙_ C
  mon :=
    { one := biproduct.lift fun _ => 𝟙 _
      mul := biproduct.lift fun j => biproduct.π _ j ▷ _ ≫ 𝟙_ C ◁ biproduct.π _ j ≫ (λ_ _).hom
      one_mul := biproduct.hom_ext _ _ fun j => by
        rw [Category.assoc, biproduct.lift_π, ← comp_whiskerRight_assoc, biproduct.lift_π,
          id_whiskerRight, Category.id_comp, leftUnitor_naturality]
      mul_one := biproduct.hom_ext _ _ fun j => by
        rw [Category.assoc, biproduct.lift_π, whisker_exchange_assoc, ← whiskerLeft_comp_assoc,
          biproduct.lift_π, whiskerLeft_id, Category.id_comp, unitors_equal,
          rightUnitor_naturality]
      mul_assoc := biproduct.hom_ext _ _ fun j => by
        rw [Category.assoc, biproduct.lift_π, ← comp_whiskerRight_assoc, biproduct.lift_π,
          Category.assoc, Category.assoc, biproduct.lift_π, whisker_exchange_assoc,
          ← whiskerLeft_comp_assoc, biproduct.lift_π]
        monoidal }

attribute [local instance] Bimod.monBicategory

variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

variable (n : ℕ) (C) in
noncomputable def MatrixCategory := EndMonoidal (diagonalMon C n)

noncomputable instance (n : ℕ) : Category (MatrixCategory C n) := by
  unfold MatrixCategory; infer_instance

noncomputable instance (n : ℕ) : MonoidalCategory (MatrixCategory C n) := by
  unfold MatrixCategory; infer_instance

end Matrix

end MonoidalCategory

end CategoryTheory
