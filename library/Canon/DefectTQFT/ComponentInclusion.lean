/-
The inclusion of a component category.
-/
import Canon.DefectTQFT.MapAlgebras
import Canon.Lemmas.DefectTQFT.ComponentColimits
import Canon.TensorCat.ComponentCategory
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Inclusion of a component category

The component of a direct summand `U` of the unit of a monoidal category is a monoidal category
with unit `U`.  Its inclusion keeps tensor products, and compares the units by the projection
`𝟙 ⟶ U`: an algebra of the component thereby is an algebra of the whole category.

* `DefectTQFT.componentInclusion R`: the inclusion.
* `DefectTQFT.includedAlgebras R`: the pseudofunctor it gives on algebras and bimodules.
-/

universe v u

namespace DefectTQFT

open CategoryTheory MonoidalCategory Limits TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] {U : C} (R : Retract U (𝟙_ C))

/-- The inclusion of the component category of a direct summand `U` of the unit. -/
def componentInclusion : (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory ⥤ C :=
  (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).ι

/-- The inclusion is lax monoidal: products are kept and the unit comparison is the projection
`𝟙 ⟶ U`. -/
instance componentInclusion_laxMonoidal : (componentInclusion R).LaxMonoidal where
  ε := R.r
  μ X Y := 𝟙 (X.obj ⊗ Y.obj)
  μ_natural_left f X := (Category.comp_id _).trans (Category.id_comp _).symm
  μ_natural_right X f := (Category.comp_id _).trans (Category.id_comp _).symm
  associativity X Y Z := by
    change 𝟙 (X.obj ⊗ Y.obj) ▷ Z.obj ≫ 𝟙 _ ≫ (α_ X.obj Y.obj Z.obj).hom =
      (α_ X.obj Y.obj Z.obj).hom ≫ X.obj ◁ 𝟙 (Y.obj ⊗ Z.obj) ≫ 𝟙 _
    simp
  left_unitality X := by
    have h := X.property.1
    rw [comp_whiskerRight] at h
    change (λ_ X.obj).hom = R.r ▷ X.obj ≫ 𝟙 _ ≫ R.i ▷ X.obj ≫ (λ_ X.obj).hom
    rw [Category.id_comp, reassoc_of% h]
  right_unitality X := by
    have h := X.property.2
    rw [MonoidalCategory.whiskerLeft_comp] at h
    change (ρ_ X.obj).hom = X.obj ◁ R.r ≫ 𝟙 _ ≫ X.obj ◁ R.i ≫ (ρ_ X.obj).hom
    rw [Category.id_comp, reassoc_of% h]

/-- The comparisons of products of the inclusion are isomorphisms. -/
theorem componentInclusion_isIso_μ
    (X Y : (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory) :
    IsIso (Functor.LaxMonoidal.μ (componentInclusion R) X Y) :=
  inferInstanceAs (IsIso (𝟙 (X.obj ⊗ Y.obj)))

/-- The inclusion preserves coequalisers. -/
theorem componentInclusion_preservesCoequalizers [HasCoequalizers C] :
    PreservesColimitsOfShape WalkingParallelPair (componentInclusion R) :=
  component_ι_preservesColimitsOfShape WalkingParallelPair

instance (X Y : (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory) :
    IsIso (Functor.LaxMonoidal.μ (componentInclusion R) X Y) :=
  componentInclusion_isIso_μ R X Y

instance [HasCoequalizers C] :
    PreservesColimitsOfShape WalkingParallelPair (componentInclusion R) :=
  componentInclusion_preservesCoequalizers R

variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  [HasCoequalizers (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory]
  [∀ X : (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory,
    PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory,
    PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- **Inclusion of algebras and bimodules** of a component: an algebra `(X, μ, η)` goes to
`(X, μ, r ≫ η)` with `r : 𝟙 ⟶ U` the projection, a bimodule to the same object and actions.

See more: kmrs-domain-walls-between p.28
Convention: stated for any direct summand of the unit of a monoidal category with coequalisers preserved by the product; the source's category is indecomposable multifusion and the summand simple. -/
noncomputable def includedAlgebras :
    Pseudofunctor (AlgebraBicat (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory)
      (AlgebraBicat C) :=
  mapAlgebras (componentInclusion R)

end DefectTQFT
