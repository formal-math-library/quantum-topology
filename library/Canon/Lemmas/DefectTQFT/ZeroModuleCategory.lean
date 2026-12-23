/-
The zero module category and the trivial action.
-/
import Canon.Lemmas.DefectTQFT.PointCategory
import Canon.TensorCat.Basic
import Canon.TensorCat.ModuleCategory
import Mathlib.CategoryTheory.Monoidal.Action.Basic

/-!
# The zero module category

* `DefectTQFT.ZeroModuleCategory.trivialAction C M`: the action by which every morphism of `C`
  is the identity.
* The category with one morphism is finite semisimple, and the trivial action on it is bilinear.
-/

universe w v u v' u'

namespace DefectTQFT.ZeroModuleCategory

open CategoryTheory MonoidalCategory Limits

attribute [local instance] PointCategory.unique PointCategory.preadditive

variable (k : Type w) [Field k] (C : Type u') [Category.{v'} C] [MonoidalCategory C]

/-- The action in which every object and morphism acts as the identity. -/
@[instance_reducible]
def trivialAction (M : Type u) [Category.{v} M] : MonoidalLeftAction C M where
  actionObj _ m := m
  actionHom _ g := g
  actionHomLeft _ m := 𝟙 m
  actionHomRight _ _ _ g := g
  actionAssocIso _ _ m := Iso.refl m
  actionUnitIso m := Iso.refl m

/-- The one linear structure. -/
@[instance_reducible]
def linear : Linear k (Discrete PUnit.{1}) where
  homModule _ _ :=
    { smul := fun _ f => f
      mul_smul := fun _ _ _ => Subsingleton.elim _ _
      one_smul := fun _ => Subsingleton.elim _ _
      smul_zero := fun _ => Subsingleton.elim _ _
      smul_add := fun _ _ _ => Subsingleton.elim _ _
      add_smul := fun _ _ _ => Subsingleton.elim _ _
      zero_smul := fun _ => Subsingleton.elim _ _ }
  smul_comp _ _ _ _ _ _ := Subsingleton.elim _ _
  comp_smul _ _ _ _ _ _ := Subsingleton.elim _ _

attribute [local instance] linear

theorem actionLinear [Preadditive C] [Linear k C] :
    let _ := trivialAction C (Discrete PUnit.{1})
    TensorCat.ActionLinear k C (Discrete PUnit.{1}) :=
  let _ := trivialAction C (Discrete PUnit.{1})
  { add_actionHomLeft := fun _ _ _ => Subsingleton.elim _ _
    actionHomRight_add := fun _ _ _ _ _ => Subsingleton.elim _ _
    smul_actionHomLeft := fun _ _ _ _ _ => Subsingleton.elim _ _
    actionHomRight_smul := fun _ _ _ _ _ => Subsingleton.elim _ _ }

theorem hasLimitsOfShape (J : Type) [Category.{0} J] :
    HasLimitsOfShape J (Discrete PUnit.{1}) where
  has_limit F := ⟨⟨{ cone := { pt := ⟨⟨⟩⟩, π := { app := fun _ => default } }
                     isLimit := { lift := fun _ => default } }⟩⟩

theorem hasColimitsOfShape (J : Type) [Category.{0} J] :
    HasColimitsOfShape J (Discrete PUnit.{1}) where
  has_colimit F := ⟨⟨{ cocone := { pt := ⟨⟨⟩⟩, ι := { app := fun _ => default } }
                       isColimit := { desc := fun _ => default } }⟩⟩

attribute [local instance] hasLimitsOfShape hasColimitsOfShape

/-- The category with one morphism is abelian. -/
@[instance_reducible]
def abelian : Abelian (Discrete PUnit.{1}) where
  normalMonoOfMono {_ Y} _ _ :=
    ⟨{ Z := Y
       g := 0
       w := Subsingleton.elim _ _
       isLimit := { lift := fun _ => default } }⟩
  normalEpiOfEpi {X _} _ _ :=
    ⟨{ W := X
       g := 0
       w := Subsingleton.elim _ _
       isColimit := { desc := fun _ => default } }⟩
  has_finite_products := ⟨fun _ => inferInstance⟩
  has_kernels := ⟨fun _ => inferInstance⟩
  has_cokernels := ⟨fun _ => inferInstance⟩

/-- No object of the category with one morphism is simple. -/
theorem not_simple (X : Discrete PUnit.{1}) : ¬ Simple X := fun _ =>
  id_nonzero X (Subsingleton.elim _ _)

/-- The category with one morphism is finite. -/
theorem isFiniteAbelian : TensorCat.IsFiniteAbelian k (Discrete PUnit.{1}) where
  abelian := ⟨abelian, rfl⟩
  finite_hom _ _ := ⟨⟨∅, Subsingleton.elim _ _⟩⟩
  hasFiniteLength X := .zero X (PointCategory.isZero X)
  enoughProjectives := ⟨fun X => ⟨{ p := X
                                    projective := ⟨fun _ _ _ => ⟨default, Subsingleton.elim _ _⟩⟩
                                    f := 𝟙 X }⟩⟩
  finite_simples := ⟨0, Fin.elim0, fun i => i.elim0, fun X h => (not_simple X h).elim⟩

/-- The category with one morphism is semisimple. -/
theorem isSemisimple : TensorCat.IsSemisimple (Discrete PUnit.{1}) where
  isSemisimpleObject X :=
    ⟨0, Fin.elim0,
      { pt := X
        π := fun j => j.elim0
        ι := fun j => j.elim0
        ι_π := fun j => j.elim0 },
      fun j => j.elim0, ⟨⟨{ lift := fun _ => default }, { desc := fun _ => default }⟩⟩,
      ⟨Iso.refl X⟩⟩

end DefectTQFT.ZeroModuleCategory
