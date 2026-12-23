/-
Right exact linear functors to a Drinfeld centre.
-/
import Canon.Lemmas.TensorCat.DrinfeldCenterColimit
import Canon.TensorCat.LinearFunctor
import Mathlib.CategoryTheory.Abelian.Basic

/-!
# Right exact linear functors to a Drinfeld centre

The finite colimits of the Drinfeld centre of an abelian monoidal category with right exact tensor
product are those of the category. So a functor to the centre is right exact and linear exactly when
it is so after forgetting the half-braidings.

* `ComparisonTheorems.MonoidalBimodule.finiteColimits_centre`
* `ComparisonTheorems.MonoidalBimodule.isRightExactLinear_comp_forget_iff`
-/

noncomputable section

namespace ComparisonTheorems.MonoidalBimodule

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

universe w v u

variable {k : Type w} [Field k] {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  [MonoidalCategory P]

/-- A tensor product that is right exact and linear in each variable is additive in each
variable. -/
theorem monoidalPreadditive_of_isRightExactBilinear
    (hP : IsRightExactBilinear k (curriedTensor P)) : MonoidalPreadditive P where
  whiskerLeft_zero {X Y Z} := by
    have := (hP.1 X).1
    exact ((curriedTensor P).obj X).map_zero Y Z
  zero_whiskerRight {X Y Z} := by
    have := (hP.2 X).1
    exact ((curriedTensor P).flip.obj X).map_zero Y Z
  whiskerLeft_add {X Y Z} f g := by
    have := (hP.1 X).1
    exact ((curriedTensor P).obj X).map_add
  add_whiskerRight {X Y Z} f g := by
    have := (hP.2 X).1
    exact ((curriedTensor P).flip.obj X).map_add

/-- A tensor product that is right exact and linear in each variable is linear in each variable. -/
theorem monoidalLinear_of_isRightExactBilinear [MonoidalPreadditive P]
    (hP : IsRightExactBilinear k (curriedTensor P)) : MonoidalLinear k P where
  whiskerLeft_smul X {Y Z} r f := by
    have := (hP.1 X).2.1
    exact ((curriedTensor P).obj X).map_smul r f
  smul_whiskerRight r {Y Z} f X := by
    have := (hP.2 X).2.1
    exact ((curriedTensor P).flip.obj X).map_smul r f

/-- **The finite colimits of the centre** of an abelian monoidal category, whose tensor product is
right exact and linear in each variable, are those of the category. -/
theorem finiteColimits_centre (hL : ∃ a : Abelian P, a.toPreadditive = ‹Preadditive P›)
    (hP : IsRightExactBilinear k (curriedTensor P)) :
    HasFiniteColimits (DrinfeldCenter P) ∧ PreservesFiniteColimits (DrinfeldCenter.forget P) ∧
      ReflectsFiniteColimits (DrinfeldCenter.forget P) := by
  have hr : ∀ U : P, PreservesFiniteColimits (tensorRight U) := fun U => (hP.2 U).2.2
  have hl : ∀ U : P, PreservesFiniteColimits (tensorLeft U) := fun U => (hP.1 U).2.2
  have : HasFiniteColimits P := by
    obtain ⟨a, rfl⟩ := hL
    infer_instance
  exact ⟨⟨fun _ _ _ => ⟨fun K => DrinfeldCenter.hasColimit_of_forget K⟩⟩,
    DrinfeldCenter.preservesFiniteColimits_forget,
    { reflects := fun _ _ _ => ⟨fun {_} => ⟨fun {_} hc => ⟨DrinfeldCenter.isColimitOfForget hc⟩⟩⟩ }⟩

variable [MonoidalPreadditive P] [MonoidalLinear k P]

/-- A functor to the Drinfeld centre of an abelian monoidal category `P`, whose tensor product is
right exact and linear in each variable, is right exact and linear exactly when the underlying
functor to `P` is. -/
theorem isRightExactLinear_comp_forget_iff (hL : ∃ a : Abelian P, a.toPreadditive = ‹Preadditive P›)
    (hP : IsRightExactBilinear k (curriedTensor P)) {A : Type u} [Category.{v} A] [Preadditive A]
    [Linear k A] (F : A ⥤ DrinfeldCenter P) :
    IsRightExactLinear k (F ⋙ DrinfeldCenter.forget P) ↔
      F.Additive ∧ F.Linear k ∧ PreservesFiniteColimits F := by
  have hr : ∀ U : P, PreservesFiniteColimits (tensorRight U) := fun U => (hP.2 U).2.2
  have hl : ∀ U : P, PreservesFiniteColimits (tensorLeft U) := fun U => (hP.1 U).2.2
  have : HasFiniteColimits P := by
    obtain ⟨a, rfl⟩ := hL
    infer_instance
  have := DrinfeldCenter.preservesFiniteColimits_forget (C := P)
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨⟨fun {_ _ f g} => DrinfeldCenter.hom_ext h₁.map_add⟩,
      ⟨fun f r => DrinfeldCenter.hom_ext (h₂.map_smul f r)⟩,
      DrinfeldCenter.preservesFiniteColimits_of_comp_forget F⟩
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨inferInstance, inferInstance, comp_preservesFiniteColimits F (DrinfeldCenter.forget P)⟩

end ComparisonTheorems.MonoidalBimodule

end
