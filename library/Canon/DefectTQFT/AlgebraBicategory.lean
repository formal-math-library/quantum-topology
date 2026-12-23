/-
The bicategory of algebras, bimodules and morphisms of bimodules in a monoidal category.
-/
import Canon.TensorCat.Basic
import Canon.TensorCat.RightModule
import Canon.TensorCat.SymmetricFrobenius
import Mathlib.CategoryTheory.Bicategory.InducedBicategory
import Mathlib.CategoryTheory.Monoidal.Bimod

/-!
# The bicategory of algebras

In a monoidal category with coequalisers that the tensor product preserves, algebras, bimodules
and morphisms of bimodules form a bicategory, bimodules being composed over the algebra between.

* `DefectTQFT.AlgebraBicat C`: this bicategory.
* `DefectTQFT.SemisimpleAlgebraBicat C`: its full sub-bicategory of semisimple algebras.
* `DefectTQFT.FrobeniusAlgebraBicat C`: that of Δ-separable symmetric Frobenius algebras.
-/

universe v u

namespace DefectTQFT

open CategoryTheory MonoidalCategory Limits MonObj ComonObj

variable (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C]

/-- An **algebra** of a monoidal category, that is, a monoid object, wrapped so that the category
of monoid objects and the bicategory of algebras and bimodules do not share a type.

See more: kmrs-domain-walls-between p.9
Convention: `C` is any monoidal category. -/
structure AlgebraBicat where
  /-- The algebra. -/
  toMon : Mon C

namespace AlgebraBicat

variable {C}

/-- An algebra of `C` as an object of the bicategory. -/
abbrev of (A : C) [MonObj A] : AlgebraBicat C := ⟨Mon.mk A⟩

variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The **bicategory of algebras**: a 1-morphism from `A` to `B` is an `A`–`B`-bimodule, composed
by the tensor product over the algebra between, and a 2-morphism is a morphism of bimodules.

See more: kmrs-domain-walls-between p.21
Convention: every algebra is an object and the tensor product of `C` is asked to preserve coequalisers; the semisimple algebras give the source's bicategory as a full sub-bicategory. -/
noncomputable instance bicategory : Bicategory.{v, max u v} (AlgebraBicat C) where
  Hom A B := Bimod A.toMon B.toMon
  id A := Bimod.regular A.toMon
  comp M N := Bimod.tensorBimod M N
  homCategory A B := (inferInstance : Category (Bimod A.toMon B.toMon))
  whiskerLeft L _ _ f := Bimod.whiskerLeft L f
  whiskerRight f N := Bimod.whiskerRight f N
  associator := Bimod.associatorBimod
  leftUnitor := Bimod.leftUnitorBimod
  rightUnitor := Bimod.rightUnitorBimod
  whiskerLeft_id _ _ := Bimod.whiskerLeft_id_bimod
  whiskerLeft_comp M _ _ _ f g := Bimod.whiskerLeft_comp_bimod M f g
  id_whiskerLeft := Bimod.id_whiskerLeft_bimod
  comp_whiskerLeft M N _ _ f := Bimod.comp_whiskerLeft_bimod M N f
  id_whiskerRight _ _ := Bimod.id_whiskerRight_bimod
  comp_whiskerRight f g Q := Bimod.comp_whiskerRight_bimod f g Q
  whiskerRight_id := Bimod.whiskerRight_id_bimod
  whiskerRight_comp := Bimod.whiskerRight_comp_bimod
  whisker_assoc M _ _ f P := Bimod.whisker_assoc_bimod M f P
  whisker_exchange := Bimod.whisker_exchange_bimod
  pentagon := Bimod.pentagon_bimod
  triangle := Bimod.triangle_bimod

end AlgebraBicat

variable {C}

/-- A **semisimple algebra**: an algebra whose category of right modules is semisimple.

See more: kmrs-domain-walls-between p.20 -/
structure SemisimpleAlgebra (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C] [Preadditive C]
    [MonoidalPreadditive C] where
  /-- The algebra. -/
  toAlgebraBicat : AlgebraBicat C
  /-- Its right modules are semisimple. -/
  isSemisimple : TensorCat.IsSemisimple (TensorCat.RightMod toAlgebraBicat.toMon.X)

/-- A **Δ-separable symmetric Frobenius algebra**, with its structure: an object of the source's
`FrobAlg^{s,Δ}`.

See more: kmrs-domain-walls-between p.21
See more: kmrs-domain-walls-between p.9
Convention: symmetry and Δ-separability are both among the laws; the zero algebra is one. -/
structure SymmetricFrobeniusAlgebra (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C]
    [RightRigidCategory C] [PivotalCategoryB C] where
  /-- The underlying object. -/
  obj : C
  [frobenius : FrobeniusObj obj]
  /-- It is Δ-separable and symmetric. -/
  isDeltaSeparableSymmetric : TensorCat.IsDeltaSeparableSymmetric obj

/-- The Frobenius structure of a bundled algebra. -/
instance SymmetricFrobeniusAlgebra.instFrobeniusObj [RightRigidCategory C] [PivotalCategoryB C]
    (F : SymmetricFrobeniusAlgebra C) : FrobeniusObj F.obj :=
  F.frobenius

/-- The algebra of a Frobenius algebra. -/
abbrev SymmetricFrobeniusAlgebra.toAlgebraBicat [RightRigidCategory C] [PivotalCategoryB C]
    (F : SymmetricFrobeniusAlgebra C) : AlgebraBicat C :=
  AlgebraBicat.of F.obj

variable (C) [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The **bicategory of semisimple algebras**, their bimodules and morphisms of bimodules.

See more: kmrs-domain-walls-between p.21
Convention: `C` is any preadditive monoidal category with coequalisers preserved by the product. -/
abbrev SemisimpleAlgebraBicat [Preadditive C] [MonoidalPreadditive C] : Type _ :=
  Bicategory.InducedBicategory (AlgebraBicat C)
    (SemisimpleAlgebra.toAlgebraBicat : SemisimpleAlgebra C → AlgebraBicat C)

/-- The **bicategory of Δ-separable symmetric Frobenius algebras**, their bimodules and morphisms
of bimodules; the forgetful pseudofunctor to algebras is `InducedBicategory.forget`.

See more: kmrs-domain-walls-between p.21
Convention: bimodules need not respect the coalgebras; `C` is any pivotal category with coequalisers preserved by the product. -/
abbrev FrobeniusAlgebraBicat [RightRigidCategory C] [PivotalCategoryB C] : Type _ :=
  Bicategory.InducedBicategory (AlgebraBicat C) fun F : SymmetricFrobeniusAlgebra C =>
    AlgebraBicat.mk { X := F.obj, mon := F.frobenius.toMonObj }

end DefectTQFT
