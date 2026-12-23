import Canon.CategoryTheory.Monoidal.TensorCategory.Basic
import Mathlib.CategoryTheory.Abelian.Basic


universe v u

namespace CategoryTheory

namespace Endofunctors

open MonoidalCategory Limits MonoidalOpposite

variable (C : Type u) [Category.{v} C]

theorem unmop_mop_tensor_mop (F G : C ⥤ C) :
    unmop ((mop F : Endofunctors C) ⊗ (mop G : Endofunctors C) :
      Endofunctors C) = G ⋙ F :=
  rfl

theorem additive_isMonoidal [Abelian C] :
    ObjectProperty.IsMonoidal (C := Endofunctors C) fun F => (unmop F).Additive where
  prop_unit := show (𝟭 C).Additive from inferInstance
  prop_tensor F G hF hG := by
    have h₁ : (unmop F).Additive := hF
    have h₂ : (unmop G).Additive := hG
    exact (inferInstance : (unmop G ⋙ unmop F).Additive)

theorem preservesFiniteLimits_isMonoidal [Abelian C] :
    ObjectProperty.IsMonoidal (C := Endofunctors C)
      fun F => PreservesFiniteLimits (unmop F) where
  prop_unit := show PreservesFiniteLimits (𝟭 C) from inferInstance
  prop_tensor F G hF hG := by
    have h₁ : PreservesFiniteLimits (unmop F) := hF
    have h₂ : PreservesFiniteLimits (unmop G) := hG
    exact comp_preservesFiniteLimits (unmop G) (unmop F)

theorem preservesFiniteColimits_isMonoidal [Abelian C] :
    ObjectProperty.IsMonoidal (C := Endofunctors C)
      fun F => PreservesFiniteColimits (unmop F) where
  prop_unit := show PreservesFiniteColimits (𝟭 C) from inferInstance
  prop_tensor F G hF hG := by
    have h₁ : PreservesFiniteColimits (unmop F) := hF
    have h₂ : PreservesFiniteColimits (unmop G) := hG
    exact comp_preservesFiniteColimits (unmop G) (unmop F)

theorem exact_isMonoidal [Abelian C] :
    ObjectProperty.IsMonoidal (C := Endofunctors C)
      fun F => PreservesFiniteLimits (unmop F) ∧ PreservesFiniteColimits (unmop F) where
  prop_unit := ⟨show PreservesFiniteLimits (𝟭 C) from inferInstance,
    show PreservesFiniteColimits (𝟭 C) from inferInstance⟩
  prop_tensor F G hF hG := by
    have h₁ : PreservesFiniteLimits (unmop F) := hF.1
    have h₂ : PreservesFiniteColimits (unmop F) := hF.2
    have h₃ : PreservesFiniteLimits (unmop G) := hG.1
    have h₄ : PreservesFiniteColimits (unmop G) := hG.2
    exact ⟨comp_preservesFiniteLimits (unmop G) (unmop F),
      comp_preservesFiniteColimits (unmop G) (unmop F)⟩

end Endofunctors

end CategoryTheory
