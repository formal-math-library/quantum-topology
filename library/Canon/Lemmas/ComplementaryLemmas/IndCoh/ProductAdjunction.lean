import Canon.InfinityCat.Adjunction
import Canon.Lemmas.IntegralTransform.BaseChange.Product

/-!
# Adjunctions with parameters

The product of a quasicategory with an adjunction is an adjunction.

## Main definitions

* `ComplementaryLemmas.timesFunctor K F`: the product of the identity of `K` with the functor `F`.
* `ComplementaryLemmas.timesAdjunction K adj`: the product of `K` with an adjunction.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat
open InfinityCat.TwoCells

noncomputable section

namespace ComplementaryLemmas

variable (K : SSet.QCat.{u}) {C D : SSet.QCat.{u}}

/-- The product of the identity of `K` with a functor. -/
def timesFunctor (F : C ⟶ D) : timesQCat K C ⟶ timesQCat K D :=
  ObjectProperty.homMk (K.obj ◁ F.hom)

/-- A transformation with parameters in `K`. -/
def timesTransformation {A B S : SSet.{u}} (h : A ⊗ S ⟶ B) : (K.obj ⊗ A) ⊗ S ⟶ K.obj ⊗ B :=
  lift (fst _ _ ≫ fst _ _) ((snd K.obj A ▷ S) ≫ h)

variable {K} in
theorem whiskerLeft_timesTransformation {A B S R : SSet.{u}} (j : R ⟶ S) (h : A ⊗ S ⟶ B) :
    ((K.obj ⊗ A) ◁ j) ≫ timesTransformation K h = timesTransformation K ((A ◁ j) ≫ h) := by
  ext m p <;> rfl

variable {K} in
theorem lift_const_timesTransformation {A B S : SSet.{u}} (v : S _⦋0⦌) (h : A ⊗ S ⟶ B) :
    lift (𝟙 _) (SSet.const v) ≫ timesTransformation K h =
      K.obj ◁ (lift (𝟙 A) (SSet.const v) ≫ h) := by
  ext m p <;> rfl

/-- The product of `K` with the adjunction of `F` and `G` is an adjunction. -/
def timesAdjunction {F : C ⟶ D} {G : D ⟶ C} (adj : InfinityCat.Adjunction F G) :
    InfinityCat.Adjunction (timesFunctor K F) (timesFunctor K G) where
  unit := timesTransformation K adj.unit
  counit := timesTransformation K adj.counit
  ι₀_unit := (lift_const_timesTransformation _ _).trans
    ((congrArg (K.obj ◁ ·) adj.ι₀_unit).trans (MonoidalCategory.whiskerLeft_id _ _))
  ι₁_unit := (lift_const_timesTransformation _ _).trans
    ((congrArg (K.obj ◁ ·) adj.ι₁_unit).trans (MonoidalCategory.whiskerLeft_comp _ _ _))
  ι₀_counit := (lift_const_timesTransformation _ _).trans
    ((congrArg (K.obj ◁ ·) adj.ι₀_counit).trans (MonoidalCategory.whiskerLeft_comp _ _ _))
  ι₁_counit := (lift_const_timesTransformation _ _).trans
    ((congrArg (K.obj ◁ ·) adj.ι₁_counit).trans (MonoidalCategory.whiskerLeft_id _ _))
  left_triangle := by
    obtain ⟨σ, h₂, h₀, h₁⟩ := adj.left_triangle
    exact ⟨timesTransformation K σ,
      (whiskerLeft_timesTransformation _ _).trans ((congrArg (timesTransformation K) h₂).trans rfl),
      (whiskerLeft_timesTransformation _ _).trans ((congrArg (timesTransformation K) h₀).trans rfl),
      (whiskerLeft_timesTransformation _ _).trans ((congrArg (timesTransformation K) h₁).trans rfl)⟩
  right_triangle := by
    obtain ⟨σ, h₂, h₀, h₁⟩ := adj.right_triangle
    exact ⟨timesTransformation K σ,
      (whiskerLeft_timesTransformation _ _).trans ((congrArg (timesTransformation K) h₂).trans rfl),
      (whiskerLeft_timesTransformation _ _).trans ((congrArg (timesTransformation K) h₀).trans rfl),
      (whiskerLeft_timesTransformation _ _).trans ((congrArg (timesTransformation K) h₁).trans rfl)⟩

end ComplementaryLemmas
