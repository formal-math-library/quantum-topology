import Canon.CategoryTheory.Presentable.DGCategory
import Canon.Lemmas.ComplementaryLemmas.ObjectFamily.Laws

/-!
# The monoidal category of families

The families of objects of an infinity-category with a tensor product form a monoidal category.

## Main definitions

* `ComplementaryLemmas.ObjectFamily.monoidalCategory`: the monoidal category.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace ComplementaryLemmas.ObjectFamily

variable {K C M : SSet.{u}} {tensor : C ⊗ C ⟶ C} {unit : C _⦋0⦌} {act : C ⊗ M ⟶ M}

/-- The associativity of an action is an isomorphism. -/
theorem isIso_actAssoc [Quasicategory M]
    {H : SSet.Homotopy ((α_ C C M).inv ≫ tensor ▷ M ≫ act) (C ◁ act ≫ act)}
    (hH : H.ComponentwiseInvertible) (a b : ObjectFamily K C) (m : ObjectFamily K M) :
    IsIso (actAssoc H a b m) :=
  isIso_homMk_whiskerRight ((CoherentMonoidal.componentwiseInvertible_iff H).1 hH) _ _ _

/-- The unit isomorphism of an action is an isomorphism. -/
theorem isIso_actUnit [Quasicategory M]
    {H : SSet.Homotopy (lift (SSet.const unit) (𝟙 M) ≫ act) (𝟙 M)}
    (hH : H.ComponentwiseInvertible) (m : ObjectFamily K M) : IsIso (actUnit H m) :=
  isIso_homMk_whiskerRight ((CoherentMonoidal.componentwiseInvertible_iff H).1 hH) _ _ _

/-- The right unit isomorphism is an isomorphism. -/
theorem isIso_rightUnit [Quasicategory C]
    {H : SSet.Homotopy (lift (𝟙 C) (SSet.const unit) ≫ tensor) (𝟙 C)}
    (hH : H.ComponentwiseInvertible) (a : ObjectFamily K C) : IsIso (rightUnit H a) :=
  isIso_homMk_whiskerRight ((CoherentMonoidal.componentwiseInvertible_iff H).1 hH) _ _ _

variable [Quasicategory C]

/-- The tensor product of families. -/
noncomputable abbrev monoidalCategoryStruct (μ : MonoidalData C) (K : SSet.{u}) :
    MonoidalCategoryStruct (ObjectFamily K C) where
  tensorObj := obj₂ μ.tensor
  whiskerLeft a _ _ f := map₂ μ.tensor (𝟙 a) f
  whiskerRight f b := map₂ μ.tensor f (𝟙 b)
  tensorHom := map₂ μ.tensor
  tensorUnit := constant μ.unit
  associator a b c := @asIso _ _ _ _ (actAssoc μ.associator a b c)
    (isIso_actAssoc μ.invertible.1 a b c)
  leftUnitor a := @asIso _ _ _ _ (actUnit μ.leftUnitor a) (isIso_actUnit μ.invertible.2.1 a)
  rightUnitor a := @asIso _ _ _ _ (rightUnit μ.rightUnitor a) (isIso_rightUnit μ.invertible.2.2 a)

/-- The families of objects of an infinity-category with a tensor product form a monoidal
category. -/
noncomputable abbrev monoidalCategory (μ : MonoidalData C)
    [laws : ActionLaws μ.associator μ.rightUnitor μ.associator μ.leftUnitor] (K : SSet.{u}) :
    MonoidalCategory (ObjectFamily K C) :=
  letI := monoidalCategoryStruct μ K
  .ofTensorHom (map₂_id μ.tensor) (fun _ _ _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ _ => (map₂_comp μ.tensor _ _ _ _).symm) (map₂_actAssoc μ.associator)
    (map₂_actUnit μ.leftUnitor) (map₂_rightUnit μ.rightUnitor) (pentagon laws) (triangle laws)

end ComplementaryLemmas.ObjectFamily
