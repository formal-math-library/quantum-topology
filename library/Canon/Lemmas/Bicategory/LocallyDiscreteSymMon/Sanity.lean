/-
Tests of the symmetric monoidal bicategory of a symmetric monoidal category.
-/
import Canon.Lemmas.Bicategory.LocallyDiscreteSymMon
import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# Tests for symmetric monoidal categories as symmetric monoidal bicategories

The structure of `LocallyDiscrete.symMonBicat C` is that of `C`, and the homomorphism of a braided
functor `F` has the constraints of `F` as its comparisons.
-/

namespace ComplementaryLemmas.LocallyDiscreteTests

open CategoryTheory Bicategory LocallyDiscrete MonoidalCategory Functor.LaxMonoidal
open scoped Pseudofunctor.StrongTrans

universe v u v₁ u₁

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

theorem symMonBicat_tensorObj (X Y : C) :
    (symMonBicat C).monoidal.tensorObj ⟨X⟩ ⟨Y⟩ = ⟨X ⊗ Y⟩ := rfl

theorem symMonBicat_tensorHom {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    (symMonBicat C).monoidal.tensorHom f.toLoc g.toLoc = (f ⊗ₘ g).toLoc := rfl

theorem symMonBicat_unit : (symMonBicat C).monoidal.tensorUnit.unit = ⟨𝟙_ C⟩ := rfl

theorem symMonBicat_associator (X Y Z : C) :
    (symMonBicat C).monoidal.assocApp ⟨X⟩ ⟨Y⟩ ⟨Z⟩ = (α_ X Y Z).hom.toLoc := rfl

theorem symMonBicat_braiding (X Y : C) :
    (symMonBicat C).sylleptic.braiding.bApp ⟨X⟩ ⟨Y⟩ = (β_ X Y).hom.toLoc := rfl

/-- Parallel 1-cells with a 2-cell between them are equal. -/
theorem symMonBicat_eq {X Y : (symMonBicat C).carrier} {f g : X ⟶ Y} (η : f ⟶ g) : f = g :=
  Discrete.ext (Discrete.eq_of_hom η)

/-- For sets, the braiding of `Bool` with itself is not the identity. -/
theorem braiding_ne_id :
    (symMonBicat (Type)).sylleptic.braiding.bApp ⟨Bool⟩ ⟨Bool⟩ ≠ 𝟙 _ := by
  intro h
  have h' : (β_ Bool Bool).hom = 𝟙 (Bool ⊗ Bool) := congrArg (fun f => f.as) h
  exact absurd (congrArg Prod.fst (ConcreteCategory.congr_hom h' ((true, false) : Bool × Bool)))
    (by decide)

variable {C} {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] [SymmetricCategory D]
  (F : C ⥤ D) [F.Braided]

theorem symmetricMonoidalHomomorphism_χ (X Y : C) :
    (symmetricMonoidalHomomorphism F).χ.hom.app (⟨X⟩, ⟨Y⟩) = (μ F X Y).toLoc := rfl

theorem symmetricMonoidalHomomorphism_ι :
    (symmetricMonoidalHomomorphism F).ι.hom = (ε F).toLoc := rfl

end ComplementaryLemmas.LocallyDiscreteTests
