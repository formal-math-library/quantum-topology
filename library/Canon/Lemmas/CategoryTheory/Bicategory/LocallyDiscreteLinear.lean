/-
The locally discrete bicategory of a thin category is a linear 2-category.
-/
import Canon.CategoryTheory.Bicategory.Linear.Basic
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.RingTheory.Finiteness.Basic

/-!
# The locally discrete bicategory of a thin category is linear

Let `C` be a thin category: between two objects there is at most one morphism.  In its locally
discrete bicategory there is exactly one 2-morphism between two parallel 1-morphisms, so each
space of 2-morphisms is the zero vector space over any field and the bicategory is a linear
2-category.  Each category of 1-morphisms is empty or has a single object with only its
identity; in both cases any two of its objects have a direct sum.

## Main results

* `CategoryTheory.LocallyDiscrete.preadditiveHom`, `CategoryTheory.LocallyDiscrete.linearHom`:
  the zero vector space structures on the spaces of 2-morphisms.
* `CategoryTheory.LocallyDiscrete.locallyLinear`: the bicategory is a linear 2-category.
* `CategoryTheory.LocallyDiscrete.hasBinaryBiproducts_hom`: the categories of 1-morphisms have
  binary direct sums.
-/

namespace CategoryTheory.LocallyDiscrete

open Limits

universe w v u

variable {C : Type u} [Category.{v} C] [Quiver.IsThin C]

/-- In the locally discrete bicategory of a thin category there is exactly one 2-morphism between
two parallel 1-morphisms. -/
abbrev unique2Hom {a b : LocallyDiscrete C} (f g : a ⟶ b) : Unique (f ⟶ g) where
  default := eqToHom (Discrete.ext (Subsingleton.elim _ _))
  uniq _ := Subsingleton.elim _ _

attribute [local instance] unique2Hom

/-- The spaces of 2-morphisms of the locally discrete bicategory of a thin category, each of
which has one element, as zero groups. -/
abbrev preadditiveHom (a b : LocallyDiscrete C) : Preadditive (a ⟶ b) where
  homGroup f g :=
    { zero := default
      add := fun _ _ => default
      neg := fun _ => default
      nsmul := fun _ _ => default
      zsmul := fun _ _ => default
      add_assoc := fun _ _ _ => Subsingleton.elim _ _
      zero_add := fun _ => Subsingleton.elim _ _
      add_zero := fun _ => Subsingleton.elim _ _
      nsmul_zero := fun _ => Subsingleton.elim _ _
      nsmul_succ := fun _ _ => Subsingleton.elim _ _
      zsmul_zero' := fun _ => Subsingleton.elim _ _
      zsmul_succ' := fun _ _ => Subsingleton.elim _ _
      zsmul_neg' := fun _ _ => Subsingleton.elim _ _
      neg_add_cancel := fun _ => Subsingleton.elim _ _
      add_comm := fun _ _ => Subsingleton.elim _ _ }
  add_comp := fun _ _ _ _ _ _ => Subsingleton.elim _ _
  comp_add := fun _ _ _ _ _ _ => Subsingleton.elim _ _

attribute [local instance] preadditiveHom

/-- The spaces of 2-morphisms of the locally discrete bicategory of a thin category as zero
vector spaces. -/
abbrev linearHom (k : Type w) [Field k] (a b : LocallyDiscrete C) : Linear k (a ⟶ b) where
  homModule _ _ :=
    { smul := fun _ _ => default
      one_smul := fun _ => Subsingleton.elim _ _
      mul_smul := fun _ _ _ => Subsingleton.elim _ _
      smul_zero := fun _ => Subsingleton.elim _ _
      smul_add := fun _ _ _ => Subsingleton.elim _ _
      add_smul := fun _ _ _ => Subsingleton.elim _ _
      zero_smul := fun _ => Subsingleton.elim _ _ }
  smul_comp := fun _ _ _ _ _ _ => Subsingleton.elim _ _
  comp_smul := fun _ _ _ _ _ _ => Subsingleton.elim _ _

attribute [local instance] linearHom

/-- The locally discrete bicategory of a thin category is a linear 2-category over any field. -/
theorem locallyLinear (k : Type w) [Field k] : Bicategory.LocallyLinear k (LocallyDiscrete C) where
  homFinite _ _ := ⟨fun _ _ => Module.Finite.of_finite⟩
  whiskerLeft_add _ _ _ _ _ := Subsingleton.elim _ _
  whiskerLeft_smul _ _ _ _ _ := Subsingleton.elim _ _
  add_whiskerRight _ _ _ := Subsingleton.elim _ _
  smul_whiskerRight _ _ _ := Subsingleton.elim _ _

/-- In the locally discrete bicategory of a thin category, any two parallel 1-morphisms have a
direct sum: they are equal, and each is the direct sum of itself with itself. -/
theorem hasBinaryBiproducts_hom (a b : LocallyDiscrete C) : HasBinaryBiproducts (a ⟶ b) :=
  ⟨fun f _ => hasBinaryBiproduct_of_total
    { pt := f
      fst := default
      snd := default
      inl := default
      inr := default
      inl_fst := Subsingleton.elim _ _
      inl_snd := Subsingleton.elim _ _
      inr_fst := Subsingleton.elim _ _
      inr_snd := Subsingleton.elim _ _ } (Subsingleton.elim _ _)⟩

end CategoryTheory.LocallyDiscrete
