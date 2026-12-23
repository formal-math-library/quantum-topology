/-
Frobenius algebras of a component as Frobenius algebras of the category.
-/
import Canon.DefectTQFT.ComponentInclusion

/-!
# Included Frobenius algebras

* `DefectTQFT.includedFrobenius R X`: an algebra of the component of a direct summand `U` of the
  unit with a Frobenius structure, as one of the whole category; coproduct and counit are kept.
-/

universe v u

namespace DefectTQFT

open CategoryTheory MonoidalCategory Limits TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] {U : C} (R : Retract U (𝟙_ C))

open MonObj ComonObj in
/-- The Frobenius structure of an included Frobenius algebra: the product and coproduct are
those of `X`, the unit is that of `X` after `𝟙 ⟶ U` and the counit is followed by `U ⟶ 𝟙`.
 -/
@[instance_reducible]
def includedFrobenius (X : (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory)
    [FrobeniusObj X] : FrobeniusObj X.obj where
  toMonObj := ((componentInclusion R).mapMon.obj (Mon.mk X)).mon
  comul := Δ[X].hom
  counit := ε[X].hom ≫ R.i
  counit_comul := by
    have h := congrArg InducedCategory.Hom.hom (ComonObj.counit_comul X)
    change Δ[X].hom ≫ (ε[X].hom ≫ R.i) ▷ X.obj = (λ_ X.obj).inv
    change Δ[X].hom ≫ ε[X].hom ▷ X.obj = (λ_ X.obj).inv ≫ R.r ▷ X.obj at h
    have h' := X.property.1
    rw [comp_whiskerRight] at h'
    rw [comp_whiskerRight, reassoc_of% h, h', Category.comp_id]
  comul_counit := by
    have h := congrArg InducedCategory.Hom.hom (ComonObj.comul_counit X)
    change Δ[X].hom ≫ X.obj ◁ (ε[X].hom ≫ R.i) = (ρ_ X.obj).inv
    change Δ[X].hom ≫ X.obj ◁ ε[X].hom = (ρ_ X.obj).inv ≫ X.obj ◁ R.r at h
    have h' := X.property.2
    rw [MonoidalCategory.whiskerLeft_comp] at h'
    rw [MonoidalCategory.whiskerLeft_comp, reassoc_of% h, h', Category.comp_id]
  comul_assoc := congrArg InducedCategory.Hom.hom (ComonObj.comul_assoc X)
  mul_comul := by
    have h := congrArg InducedCategory.Hom.hom (FrobeniusObj.mul_comul X)
    change (𝟙 _ ≫ μ[X].hom) ≫ Δ[X].hom =
      Δ[X].hom ▷ X.obj ≫ (α_ X.obj X.obj X.obj).hom ≫ X.obj ◁ (𝟙 _ ≫ μ[X].hom)
    simp only [Category.id_comp]
    exact h
  mul_comul' := by
    have h := congrArg InducedCategory.Hom.hom (FrobeniusObj.mul_comul' X)
    change (𝟙 _ ≫ μ[X].hom) ≫ Δ[X].hom =
      X.obj ◁ Δ[X].hom ≫ (α_ X.obj X.obj X.obj).inv ≫ (𝟙 _ ≫ μ[X].hom) ▷ X.obj
    simp only [Category.id_comp]
    exact h

end DefectTQFT
