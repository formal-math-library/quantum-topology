import Canon.Lemmas.Algebra.Homology.Map2CochainComplex
import Canon.Lemmas.CategoryTheory.Localization.LeftDerivedOfResolution

/-!
# Left derived bifunctors from functorial resolutions

A bifunctor lifted to localisations, with a transformation to a second bifunctor that is an
isomorphism at resolved objects, is the left derived functor of the second in the two variables
together.

## Main results

* `CategoryTheory.Localization.exists_isLeftDerivedFunctor_uncurry`
-/

noncomputable section

namespace CategoryTheory.Localization

open CategoryTheory.Functor

variable {C₁ C₂ D₁ D₂ A B DA DB : Type*} [Category* C₁] [Category* C₂] [Category* D₁]
  [Category* D₂] [Category* A] [Category* B] [Category* DA] [Category* DB] {L₁ : C₁ ⥤ D₁}
  {L₂ : C₂ ⥤ D₂} {W₁ : MorphismProperty C₁} {W₂ : MorphismProperty C₂}
  [W₁.ContainsIdentities] [W₂.ContainsIdentities] [L₁.IsLocalization W₁] [L₂.IsLocalization W₂]
  {LA : A ⥤ DA} {LB : B ⥤ DB}

/-- **A lifted functor after a lifted bifunctor is a left derived functor.**  Let the functor `Ψ`
map to a functor `T`, isomorphically at the values of the bifunctor `E` at resolved objects.  Then
`Ψ` after `E`, on the localisations, is the left derived functor of `T` after `E`. -/
theorem exists_isLeftDerivedFunctor_uncurry {E : C₁ ⥤ C₂ ⥤ A}
    (hE : MorphismProperty.IsInvertedBy₂ W₁ W₂ (E ⋙ (whiskeringRight _ _ _).obj LA))
    {Ψ T : A ⥤ B} {Ψ' : DA ⥤ DB} (sq : LA ⋙ Ψ' ≅ Ψ ⋙ LB) (μ : Ψ ⟶ T) {S : C₁ ⥤ C₂ ⥤ B}
    (θ : E ⋙ (whiskeringRight _ _ _).obj T ≅ S) {F : D₁ ⥤ D₂ ⥤ DB}
    (hF : F = lift₂ _ hE L₁ L₂ ⋙ (whiskeringRight _ _ _).obj Ψ')
    {R₁ : C₁ ⥤ C₁} (r₁ : R₁ ⟶ 𝟭 C₁) (hr₁ : ∀ X, W₁ (r₁.app X))
    {R₂ : C₂ ⥤ C₂} (r₂ : R₂ ⟶ 𝟭 C₂) (hr₂ : ∀ Y, W₂ (r₂.app Y))
    (hμ : ∀ X Y, IsIso (LB.map (μ.app ((E.obj (R₁.obj X)).obj (R₂.obj Y))))) :
    ∃ α : L₁.prod L₂ ⋙ uncurry.obj F ⟶ uncurry.obj (S ⋙ (whiskeringRight _ _ _).obj LB),
      (uncurry.obj F).IsLeftDerivedFunctor α (W₁.prod W₂) ∧
        ∀ X Y, IsIso (LB.map (μ.app ((E.obj X).obj Y))) → IsIso (α.app (X, Y)) := by
  subst hF
  let := Lifting₂.compSquare (L₁ := L₁) (L₂ := L₂) W₁ W₂ sq E (lift₂ _ hE L₁ L₂)
  let α : L₁.prod L₂ ⋙ uncurry.obj (lift₂ _ hE L₁ L₂ ⋙ (whiskeringRight _ _ _).obj Ψ') ⟶
      uncurry.obj (S ⋙ (whiskeringRight _ _ _).obj LB) :=
    (Lifting.iso (L₁.prod L₂) (W₁.prod W₂)
        (uncurry.obj ((E ⋙ (whiskeringRight _ _ _).obj Ψ) ⋙ (whiskeringRight _ _ _).obj LB)) _).hom ≫
      uncurry.map (whiskerRight (whiskerLeft E ((whiskeringRight _ _ _).map μ) ≫ θ.hom)
        ((whiskeringRight _ _ _).obj LB))
  have hα (X : C₁) (Y : C₂) (h : IsIso (LB.map (μ.app ((E.obj X).obj Y)))) :
      IsIso (α.app (X, Y)) := by
    have : IsIso (LB.map (μ.app ((E.obj X).obj Y) ≫ (θ.hom.app X).app Y)) := by
      rw [LB.map_comp]
      infer_instance
    exact inferInstanceAs (IsIso (_ ≫ LB.map (μ.app ((E.obj X).obj Y) ≫ (θ.hom.app X).app Y)))
  exact ⟨α, isLeftDerivedFunctor_of_isIso_app (L₁.prod L₂) (W₁.prod W₂) (R := R₁.prod R₂)
    (NatTrans.prod r₁ r₂) (fun X => ⟨hr₁ X.1, hr₂ X.2⟩) _ _ fun X => hα _ _ (hμ X.1 X.2), hα⟩

end CategoryTheory.Localization

end
