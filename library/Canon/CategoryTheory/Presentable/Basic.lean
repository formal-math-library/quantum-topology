import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
import Mathlib.CategoryTheory.Limits.Indization.Category
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Monoidal.End
import Mathlib.CategoryTheory.Monoidal.Opposite
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.CategoryTheory.MorphismProperty.Retract
import Mathlib.CategoryTheory.MorphismProperty.TransfiniteComposition
import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.CategoryTheory.Presentable.LocallyPresentable

universe w v u

namespace CategoryTheory

open Limits MonoidalCategory

namespace MorphismProperty

variable {C : Type u} [Category.{v} C]

@[pp_with_univ]
class IsWeaklySaturated (W : MorphismProperty C) : Prop extends
    W.IsStableUnderCobaseChange, W.IsStableUnderRetracts,
    IsStableUnderTransfiniteComposition.{w} W

@[pp_with_univ]
def weakSaturation (S : MorphismProperty C) : MorphismProperty C :=
  sInf {W | S ≤ W ∧ IsWeaklySaturated.{w} W}

end MorphismProperty

namespace Abelian

@[nolint unusedArguments]
abbrev IndCompletion (A : Type v) [SmallCategory A] [Abelian A] [EnoughProjectives A] :=
  ObjectProperty.FullSubcategory
    (fun F : (ObjectProperty.FullSubcategory (fun X : A => Projective X))ᵒᵖ ⥤ Type v =>
      PreservesFiniteProducts F)

end Abelian

variable (C : Type u) [Category.{v} C]

@[instance_reducible]
def Functor.compositionMonoidalCategory : MonoidalCategory (C ⥤ C) where
  tensorObj F G := G ⋙ F
  whiskerLeft F _ _ α := Functor.whiskerRight α F
  whiskerRight α G := Functor.whiskerLeft G α
  tensorHom α β := β ◫ α
  tensorUnit := 𝟭 C
  associator F G H := (Functor.associator H G F).symm
  leftUnitor F := Functor.rightUnitor F
  rightUnitor F := Functor.leftUnitor F

@[simp]
lemma Functor.compositionMonoidalCategory_tensorObj (F G : C ⥤ C) :
    (Functor.compositionMonoidalCategory C).tensorObj F G =
      (endofunctorMonoidalCategory C).tensorObj G F :=
  rfl

def cocontinuousEndofunctors : ObjectProperty (C ⥤ C) := fun F => PreservesColimits F

abbrev CocontinuousEndofunctor : Type (max u v) := (cocontinuousEndofunctors C).FullSubcategory

instance CocontinuousEndofunctor.monoidalCategory :
    MonoidalCategory (CocontinuousEndofunctor C) :=
  letI := Functor.compositionMonoidalCategory C
  haveI : (cocontinuousEndofunctors C).IsMonoidal :=
    { prop_unit := (inferInstance : PreservesColimits (𝟭 C))
      prop_tensor := fun F G (_ : PreservesColimits F) (_ : PreservesColimits G) =>
        (inferInstance : PreservesColimits (G ⋙ F)) }
  inferInstanceAs (MonoidalCategory (cocontinuousEndofunctors C).FullSubcategory)

end CategoryTheory
