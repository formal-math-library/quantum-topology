/-
The one-object bicategory of abelian groups composed by the direct product.
-/
import Mathlib.Algebra.Category.Grp.CartesianMonoidal
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.CategoryTheory.Bicategory.SingleObj

/-!
# The one-object bicategory of abelian groups under the direct product

The category of abelian groups is monoidal for the direct product `G × H`, with the zero group
as unit.  The resulting bicategory with one object has the abelian groups as 1-morphisms,
composed by the direct product, and the group homomorphisms as 2-morphisms.  Its category of
1-morphisms is the category of abelian groups, which is additive, but the composition is not
additive on 2-morphisms: `𝟙 × (η + θ)` is not `𝟙 × η + 𝟙 × θ`, whose first component is twice
the identity.  So it is an example of a bicategory with additive categories of 1-morphisms which
is not enriched in additive categories.

## Main definitions and results

* `CategoryTheory.AbProductDeloop`: the bicategory.
* `CategoryTheory.AbProductDeloop.preadditiveHom`: the additive structure on its category of
  1-morphisms.
* `CategoryTheory.AbProductDeloop.hasFiniteBiproducts_hom`: its category of 1-morphisms has
  finite direct sums.
* `CategoryTheory.AbProductDeloop.whiskerLeft_zero_ne_zero`: whiskering the zero endomorphism of
  the group of integers with the group of integers does not give zero.
-/

namespace CategoryTheory

open MonoidalCategory CartesianMonoidalCategory Limits

/-- The bicategory with one object whose 1-morphisms are the abelian groups, composed by the
direct product `G × H`, and whose 2-morphisms are the group homomorphisms. -/
abbrev AbProductDeloop : Type :=
  @MonoidalSingleObj AddCommGrpCat.{0} _
    AddCommGrpCat.cartesianMonoidalCategory.toMonoidalCategory

namespace AbProductDeloop

/-- The category of 1-morphisms is the category of abelian groups, with the addition of
homomorphisms. -/
abbrev preadditiveHom (a b : AbProductDeloop) : Preadditive (a ⟶ b) :=
  inferInstanceAs (Preadditive AddCommGrpCat.{0})

attribute [local instance] preadditiveHom

/-- The category of 1-morphisms has finite direct sums. -/
theorem hasFiniteBiproducts_hom (a b : AbProductDeloop) : HasFiniteBiproducts (a ⟶ b) :=
  inferInstanceAs (HasFiniteBiproducts AddCommGrpCat.{0})

/-- The object of the bicategory. -/
noncomputable abbrev star : AbProductDeloop :=
  @MonoidalSingleObj.star AddCommGrpCat.{0} _
    AddCommGrpCat.cartesianMonoidalCategory.toMonoidalCategory

/-- The group of integers, as a 1-morphism. -/
noncomputable abbrev int : star ⟶ star :=
  AddCommGrpCat.of ℤ

/-- Whiskering the zero endomorphism of the group of integers with the group of integers on the
left gives the endomorphism `(m, n) ↦ (m, 0)` of `ℤ × ℤ`, which is not zero. -/
theorem whiskerLeft_zero_ne_zero : Bicategory.whiskerLeft int (0 : int ⟶ int) ≠ 0 := by
  intro h
  let _ := AddCommGrpCat.cartesianMonoidalCategory.{0}
  have h1 : AddCommGrpCat.of ℤ ◁ (0 : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of ℤ) = 0 := h
  have h2 := whiskerLeft_fst (AddCommGrpCat.of ℤ) (0 : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of ℤ)
  rw [h1, zero_comp] at h2
  have h3 := lift_fst (𝟙 (AddCommGrpCat.of ℤ)) (0 : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of ℤ)
  rw [← h2, comp_zero] at h3
  have h4 := congrArg (fun f : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of ℤ => f.hom (1 : ℤ)) h3
  simp at h4

end AbProductDeloop

end CategoryTheory
