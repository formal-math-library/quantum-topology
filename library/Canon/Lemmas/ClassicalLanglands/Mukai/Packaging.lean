import Canon.Lemmas.ClassicalLanglands.SchemeFamily
import Canon.Lemmas.InfinityCat.CoCartesian

/-!
# Chosen composites as integral functors, shifts and external tensor products

Functors written with chosen pullbacks, pushforwards and tensor products of a family of derived
categories of quasi-coherent sheaves are integral functors, shifts and external tensor products.

## Main results

* `AlgebraicGeometry.Scheme.isIntegralFunctor_lift`: a chosen composite is an integral functor.
* `AlgebraicGeometry.Scheme.isShiftFunctor_lift`: a chosen tensoring is a shift.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat

noncomputable section

namespace AlgebraicGeometry.Scheme

variable {S : Scheme.{u}} {P : ObjectProperty (Over S)} {E : SSet.{u + 1}}
  {q : E ⟶ operatorBase P} {L : nerve (KFlatTuple P) ⟶ E}

/-- A chosen tensoring is tensoring. -/
theorem isTensorWith_lift {X : P.FullSubcategory} (c : (familyValue q X : SSet.{u + 1}) _⦋0⦌)
    {T : (familyValue q X : SSet.{u + 1}) ⊗ (familyValue q X : SSet.{u + 1}) ⟶ familyValue q X}
    (hT : IsFamilyTensor q X T) :
    IsTensoringWith q c (lift (𝟙 _) (SSet.const c) ≫ T) :=
  ⟨T, hT, areNaturallyEquivalent_refl _⟩

/-- Tensoring with the structure sheaf in degree `-n` is the shift by `n`. -/
theorem isShiftFunctor_lift {X : P.FullSubcategory} {n : ℤ}
    {c : (familyValue q X : SSet.{u + 1}) _⦋0⦌}
    (hc : IsPlacedSheaf q L (SheafOfModules.unit X.obj.left.ringCatSheaf) (-n) c)
    {T : (familyValue q X : SSet.{u + 1}) ⊗ (familyValue q X : SSet.{u + 1}) ⟶ familyValue q X}
    (hT : IsFamilyTensor q X T) :
    IsFamilyShift q L n (lift (𝟙 _) (SSet.const c) ≫ T) :=
  ⟨c, hc, isTensorWith_lift c hT⟩

/-- **A chosen composite of pullback, tensor product and pushforward is an integral functor.** -/
theorem isIntegralFunctor_lift {X Y Z : P.FullSubcategory} {p₁ : Z ⟶ X} {p₂ : Z ⟶ Y}
    {F : (familyValue q X : SSet.{u + 1}) ⟶ familyValue q Z}
    (hF : IsFamilyPullback q p₁ F) (c : (familyValue q Z : SSet.{u + 1}) _⦋0⦌)
    {T : (familyValue q Z : SSet.{u + 1}) ⊗ (familyValue q Z : SSet.{u + 1}) ⟶ familyValue q Z}
    (hT : IsFamilyTensor q Z T) {R : (familyValue q Z : SSet.{u + 1}) ⟶ familyValue q Y}
    (hR : IsFamilyPushforward q p₂ R) :
    IsFamilyIntegral q p₁ p₂ c (lift F (SSet.const c) ≫ T ≫ R) := by
  refine ⟨F, _, R, hF, isTensorWith_lift c hT, hR, ?_⟩
  rw [Category.assoc, comp_lift_assoc, Category.comp_id, SSet.comp_const]
  exact areNaturallyEquivalent_refl _

/-- A chosen composite is an external tensor product. -/
theorem isExternalTensor_tensorHom {X Y Z : P.FullSubcategory} {p₁ : Z ⟶ X} {p₂ : Z ⟶ Y}
    {F₁ : (familyValue q X : SSet.{u + 1}) ⟶ familyValue q Z}
    {F₂ : (familyValue q Y : SSet.{u + 1}) ⟶ familyValue q Z}
    (h₁ : IsFamilyPullback q p₁ F₁) (h₂ : IsFamilyPullback q p₂ F₂)
    {T : (familyValue q Z : SSet.{u + 1}) ⊗ (familyValue q Z : SSet.{u + 1}) ⟶ familyValue q Z}
    (hT : IsFamilyTensor q Z T) : IsFamilyExternalTensor q p₁ p₂ ((F₁ ⊗ₘ F₂) ≫ T) :=
  ⟨F₁, F₂, T, h₁, h₂, hT, areNaturallyEquivalent_refl _⟩

end AlgebraicGeometry.Scheme
