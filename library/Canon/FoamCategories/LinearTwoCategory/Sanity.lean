/-
Tests for the structures of linear 2-categories.
-/
import Canon.CategoryTheory.Bicategory.Linear.BicategoryLinear.Sanity
import Canon.FoamCategories.LinearTwoCategory

/-!
# Tests for the structures of linear 2-categories

* A bicategory with linear categories of 1-morphisms has a structure of a linear 2-category with
  these data exactly when it is a linear bicategory, so juxtaposition of 2-morphisms is bilinear
  in every such structure.
* The modules over `ℚ` and the linearisation of a category give structures; the bicategory with
  two objects and conjugated scalars on the second gives none.
-/

namespace FoamCat.LinearTwoCategorySanity

open CategoryTheory Bicategory

universe w w₁ v₁ u₁

/-- The bicategory, the sums and the scalars form a structure exactly when whiskering is
linear. -/
theorem exists_str_iff (k : Type w) [CommRing k] (C : Type u₁) [B : Bicategory.{w₁, v₁} C]
    [P : ∀ a b : C, Preadditive (a ⟶ b)] [L : ∀ a b : C, Linear k (a ⟶ b)] :
    (∃ S : LinearTwoCategoryStr.{w, w₁, v₁} k C, S.bicategory = B ∧ S.preadditive ≍ P ∧ S.linear ≍ L) ↔
      BicategoryLinear k C := by
  constructor
  · rintro ⟨⟨B', P', L', h⟩, h₁, h₂, h₃⟩
    subst h₁
    cases eq_of_heq h₂
    cases eq_of_heq h₃
    exact h
  · exact fun h => ⟨⟨B, P, L, h⟩, rfl, HEq.rfl, HEq.rfl⟩

/-- In every structure juxtaposition of 2-morphisms is bilinear for the scalars. -/
theorem juxtaposition_smul {k : Type w} [CommRing k] {C : Type u₁}
    (S : LinearTwoCategoryStr.{w, w₁, v₁} k C) :
    let := S.bicategory
    let := S.preadditive
    let := S.linear
    ∀ {a b c : C} {f g : a ⟶ b} {f' g' : b ⟶ c} (r s : k) (η : f ⟶ g) (θ : f' ⟶ g'),
      (r • η) ▷ f' ≫ g ◁ (s • θ) = (r * s) • (η ▷ f' ≫ g ◁ θ) := by
  intro _ _ _ a b c f g f' g' r s η θ
  have : BicategoryLinear k C := S.bicategoryLinear
  exact BicategoryLinear.juxtaposition_smul k r s η θ

/-- The modules over `ℚ`, as a bicategory with one object, form a linear 2-category. -/
theorem exists_str_moduleCat :
    ∃ S : LinearTwoCategoryStr.{0, 0, 1} ℚ (MonoidalSingleObj (ModuleCat.{0} ℚ)),
      S.bicategory = (inferInstance : Bicategory (MonoidalSingleObj (ModuleCat.{0} ℚ))) :=
  ⟨⟨_, _, _, bicategoryLinear_moduleCat ℚ⟩, rfl⟩

/-- The linearisation of a category forms a linear 2-category. -/
theorem exists_str_linearisation (R : Type) [CommRing R] (C : Type) [Category.{0} C] :
    ∃ S : LinearTwoCategoryStr.{0, 0, 0} R (Linearisation R C),
      S.bicategory = (inferInstance : Bicategory (Linearisation R C)) :=
  ⟨⟨_, _, _, bicategoryLinear_linearisation R C⟩, rfl⟩

attribute [local instance] arrowTwistLinear

/-- Linear categories of 1-morphisms in a bicategory are not enough: with the scalars conjugated
on the 2-morphisms into the second object they form no structure. -/
theorem not_exists_str_arrowTwist :
    ¬ ∃ S : LinearTwoCategoryStr.{0, 0, 0} ℂ (ArrowBicat ℂ),
      S.bicategory = (inferInstance : Bicategory (ArrowBicat ℂ)) ∧
      S.preadditive ≍ (inferInstance : ∀ a b : ArrowBicat ℂ, Preadditive (a ⟶ b)) ∧
      S.linear ≍ arrowTwistLinear := fun h =>
  not_bicategoryLinear_arrowTwist ((exists_str_iff ℂ (ArrowBicat ℂ)).mp h)

end FoamCat.LinearTwoCategorySanity
