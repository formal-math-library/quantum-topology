import Canon.CategoryTheory.Monoidal.TensorCategory.Basic
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

universe v u

namespace CategoryTheory

namespace Endofunctors

open MonoidalCategory Limits

variable {C : Type u} [Category.{v} C]

/-- In `Endofunctors C`, `mop F ⊗ mop G` is the functor `F ∘ G = G ⋙ F`: `G` is applied
first.
Catalogue: qt-con-end-c-is-monoidal-under-composition. -/
theorem unmop_mop_tensor_mop_d9 (F G : C ⥤ C) :
    MonoidalOpposite.unmop ((MonoidalOpposite.mop F : Endofunctors C) ⊗
      (MonoidalOpposite.mop G : Endofunctors C) : Endofunctors C) = G ⋙ F :=
  rfl

/-- The unit object of `Endofunctors C` is the identity functor `𝟭 C`.
Catalogue: qt-con-end-c-is-monoidal-under-composition. -/
theorem tensorUnit_eq_mop_id :
    (𝟙_ (Endofunctors C)) = (MonoidalOpposite.mop (𝟭 C) : Endofunctors C) :=
  rfl

variable (C)

/-- For abelian `C`, the additive endofunctors form a monoidal class of objects of
`Endofunctors C`: `𝟭 C` is additive, and so is `F ∘ G` for additive `F` and `G`.
Catalogue: qt-con-end-c-is-monoidal-under-composition. -/
theorem additive_isMonoidal_d9 [Abelian C] :
    ObjectProperty.IsMonoidal
      (fun F : Endofunctors C => (MonoidalOpposite.unmop F).Additive) where
  prop_unit := show (𝟭 C).Additive from inferInstance
  prop_tensor F G hF hG := by
    have := hF
    have := hG
    show (MonoidalOpposite.unmop G ⋙ MonoidalOpposite.unmop F).Additive
    infer_instance

/-- For abelian `C`, the left exact endofunctors (those preserving finite limits) form a monoidal
class of objects of `Endofunctors C`.
Catalogue: qt-con-end-c-is-monoidal-under-composition. -/
theorem preservesFiniteLimits_isMonoidal_d9 [Abelian C] :
    ObjectProperty.IsMonoidal
      (fun F : Endofunctors C => PreservesFiniteLimits (MonoidalOpposite.unmop F)) where
  prop_unit := show PreservesFiniteLimits (𝟭 C) from inferInstance
  prop_tensor F G hF hG := by
    have := hF
    have := hG
    exact comp_preservesFiniteLimits (MonoidalOpposite.unmop G) (MonoidalOpposite.unmop F)

/-- For abelian `C`, the right exact endofunctors (those preserving finite colimits) form a
monoidal class of objects of `Endofunctors C`.
Catalogue: qt-con-end-c-is-monoidal-under-composition. -/
theorem preservesFiniteColimits_isMonoidal_d9 [Abelian C] :
    ObjectProperty.IsMonoidal
      (fun F : Endofunctors C => PreservesFiniteColimits (MonoidalOpposite.unmop F)) where
  prop_unit := show PreservesFiniteColimits (𝟭 C) from inferInstance
  prop_tensor F G hF hG := by
    have := hF
    have := hG
    exact comp_preservesFiniteColimits (MonoidalOpposite.unmop G) (MonoidalOpposite.unmop F)

/-- For abelian `C`, the exact endofunctors (those preserving both finite limits and finite
colimits) form a monoidal class of objects of `Endofunctors C`.
Catalogue: qt-con-end-c-is-monoidal-under-composition. -/
theorem exact_isMonoidal_d9 [Abelian C] :
    ObjectProperty.IsMonoidal
      (fun F : Endofunctors C => PreservesFiniteLimits (MonoidalOpposite.unmop F) ∧
        PreservesFiniteColimits (MonoidalOpposite.unmop F)) where
  prop_unit := ⟨(preservesFiniteLimits_isMonoidal_d9 C).prop_unit,
    (preservesFiniteColimits_isMonoidal_d9 C).prop_unit⟩
  prop_tensor F G hF hG :=
    ⟨(preservesFiniteLimits_isMonoidal_d9 C).prop_tensor F G hF.1 hG.1,
      (preservesFiniteColimits_isMonoidal_d9 C).prop_tensor F G hF.2 hG.2⟩

end Endofunctors

end CategoryTheory
