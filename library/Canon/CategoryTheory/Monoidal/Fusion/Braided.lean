import Canon.CategoryTheory.Monoidal.Fusion.Grothendieck
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.LinearAlgebra.TensorProduct.Basic

noncomputable section

universe w v v' v'' u u' u''

namespace CategoryTheory

open MonoidalCategory Limits
open scoped TensorProduct

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace BraidedCategory

variable [BraidedCategory C]

/-- An object `X` is *transparent* if its double braiding with every object is trivial:
`c_{Y,X} ∘ c_{X,Y} = id_{X ⊗ Y}` for all `Y`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.2, unnumbered, p. 12.
Catalogue: qt-def-transparent-object. -/
def IsTransparent (X : C) : Prop :=
  ∀ Y : C, (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y)

variable (C) in
/-- The *Müger centre* (symmetric centre) `C'` of a braided category: the transparent objects,
which span a full subcategory. The source's C is braided fusion;
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.2, unnumbered, p. 12.
Catalogue: qt-def-m-ger-center. -/
def mugerCenter : ObjectProperty C := fun X => IsTransparent X

variable (C) in
/-- The Müger centre `C'` as a category: the full subcategory on the transparent objects.
Its monoidal, braided and symmetric structures are the instances below.
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.2, unnumbered, p. 12.
Catalogue: qt-def-m-ger-center. -/
abbrev MugerCenter : Type u := (mugerCenter C).FullSubcategory

/-- The transparent objects contain the unit and are closed under `⊗`, so the Müger centre is a
monoidal object property, and Mathlib's `ObjectProperty.fullMonoidalSubcategory` and
`ObjectProperty.fullBraidedSubcategory` make `MugerCenter C` a braided monoidal category with the
tensor product and braiding of `C`. The proofs are those of
`FusionBraidedSanity.isTransparent_tensorUnit` and `FusionBraidedSanity.mugerCenter_tensor`,
written inline.
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.2, unnumbered, p. 12.
Catalogue: qt-def-m-ger-center. -/
instance isMonoidal_mugerCenter : (mugerCenter C).IsMonoidal where
  prop_unit := fun Y => by
    rw [braiding_tensorUnit_left, braiding_tensorUnit_right]
    simp
  prop_tensor := fun X X' hX hX' Y => by
    rw [braiding_tensor_left_hom, braiding_tensor_right_hom]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← comp_whiskerRight_assoc, hX Y, id_whiskerRight, Category.id_comp, Iso.inv_hom_id_assoc,
      ← whiskerLeft_comp_assoc, hX' Y, whiskerLeft_id, Category.id_comp, Iso.hom_inv_id]

/-- The braiding of `C` restricted to the Müger centre is symmetric,
`c_{Y,X} c_{X,Y} = id_{X ⊗ Y}`, by transparency of `X`: `MugerCenter C` is a symmetric monoidal
category. The braiding is the inherited one, `ObjectProperty.fullBraidedSubcategory`.
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.4.2, unnumbered, p. 12.
Catalogue: qt-def-m-ger-center. -/
instance symmetricCategory_mugerCenter : SymmetricCategory (MugerCenter C) :=
  { (inferInstance : BraidedCategory (MugerCenter C)) with
    symmetry := fun X Y => ObjectProperty.hom_ext _ (X.property Y.obj) }

end BraidedCategory

end CategoryTheory
