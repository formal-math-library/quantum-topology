import Canon.Lemmas.DerivedGeometry.SimplicialAlgebra.ProductDiagrams
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.LeftStraighten.CanonicalSpan
import Canon.Lemmas.InfinityCat.RelativeTensor.Invariance

/-!
# Evaluation of strict diagrams and straightening

The index of a small category in the universe of spaces is the lift of the nerve of a category
with a small type of objects.  So an equivalence of functors to spaces with left fibrations over
that nerve takes the evaluation of strict diagrams to their left fibrations of sections.

## Main definitions and results

* `DerivedGeometry.opIndexUliftIso C`: the identification of indices.
* `DerivedGeometry.smallDiagrams C`: diagrams on the small copy of the index category.
* `DerivedGeometry.exists_straightening_diagramsToSpaces`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  InfinityFoundations InfinityCat.LeftStraighten CobordismGeneral.Localisation

namespace DerivedGeometry

variable (C : Type) [Category.{u} C]

/-- The index of a small category is the lift of the nerve of its small copy. -/
def opIndexUliftIso :
    opIndex C ≅ SSet.uliftFunctor.{u + 1, u}.obj (nerve (AsSmall.{u} Cᵒᵖ)) :=
  NatIso.ofComponents fun d ↦ Equiv.toIso
    { toFun x := ULift.up ((x : ComposableArrows (AsSmall.{u + 1} Cᵒᵖ) d.unop.len) ⋙
        AsSmall.down ⋙ AsSmall.up)
      invFun x := (x.down : ComposableArrows (AsSmall.{u} Cᵒᵖ) d.unop.len) ⋙ AsSmall.down ⋙
        AsSmall.up
      left_inv _ := rfl
      right_inv _ := rfl }

/-- Diagrams on the opposite of `C`, as diagrams on its small copy. -/
abbrev smallDiagrams :
    (Cᵒᵖ ⥤ InfinityCat.Kan.{u}) ⥤ AsSmall.{u} Cᵒᵖ ⥤ InfinityCat.Kan.{u} :=
  (Functor.whiskeringLeft _ _ _).obj AsSmall.down

/-- The evaluation of diagrams is that of diagrams on the small copy. -/
theorem whiskerLeft_nerveMap_comp_evalChains :
    (opIndex C ◁ nerveMap (smallDiagrams C)) ≫ ((opIndexUliftIso C).hom ▷ _) ≫
        evalChains (𝟙 (nerve (AsSmall.{u} Cᵒᵖ))) ≫ CoherentNerve.ofNerve InfinityCat.Kan.{u} =
      diagramsToSpaces C := by
  ext d p
  rfl

/-- The transpose of the evaluation, moved to the lifted index, is that on the small copy. -/
theorem curry_diagramsToSpaces_comp_pre :
    curry (diagramsToSpaces C) ≫
        (pre (opIndexUliftIso C).inv).app SSet.infinityCategoryOfSpaces.{u} =
      nerveMap (smallDiagrams C) ≫
        curry (evalChains (𝟙 (nerve (AsSmall.{u} Cᵒᵖ))) ≫
          CoherentNerve.ofNerve InfinityCat.Kan.{u}) := by
  refine (curry_pre_app _ _).trans (Eq.trans (congrArg curry ?_) (curry_natural_left _ _))
  rw [← whiskerLeft_nerveMap_comp_evalChains C]
  ext d p
  rfl

/-- **An equivalence with left fibrations takes evaluations of strict diagrams to their left
fibrations of sections.** -/
theorem exists_straightening_diagramsToSpaces :
    ∃ Φ : (ihom (opIndex C)).obj SSet.infinityCategoryOfSpaces.{u} ⟶
        leftFibrationCategory (nerve (AsSmall.{u} Cᵒᵖ)),
      InfinityCat.IsEquivalence Φ ∧
        SSet.NatEquiv (curry (diagramsToSpaces C) ≫ Φ)
          (nerveMap (smallDiagrams C ⋙ diagramsToLFib (𝟙 (nerve (AsSmall.{u} Cᵒᵖ)))) ≫
            CoherentNerve.ofNerve (SSet.LFib (nerve (AsSmall.{u} Cᵒᵖ)))) := by
  obtain ⟨Φ, hΦ, h⟩ := exists_straightening_of_diagrams (𝟙 (nerve (AsSmall.{u} Cᵒᵖ)))
  have : SSet.infinityCategoryOfSpaces.{u}.Quasicategory :=
    SSet.quasicategory_infinityCategoryOfSpaces
  let θ := opIndexUliftIso C
  let ρ : (ihom (opIndex C)).obj SSet.infinityCategoryOfSpaces.{u} ⟶ _ :=
    (pre θ.inv).app SSet.infinityCategoryOfSpaces.{u}
  have : IsIso ρ := ⟨(pre θ.hom).app _, by
    rw [← NatTrans.comp_app, ← pre_map, θ.hom_inv_id, pre_id]; rfl, by
    rw [← NatTrans.comp_app, ← pre_map, θ.inv_hom_id, pre_id]; rfl⟩
  refine ⟨ρ ≫ Φ, (InfinityCat.isEquivalence_of_isIso ρ).comp_isEquivalence hΦ, ?_⟩
  have gen : ∀ {W V V' X Y Z : SSet.{u + 1}} (f : W ⟶ X) (r : X ⟶ Y) (g : Y ⟶ Z) (m : W ⟶ V)
      (c : V ⟶ Y) (n : V ⟶ V') (n' : V' ⟶ Z), f ≫ r = m ≫ c →
        SSet.NatEquiv (c ≫ g) (n ≫ n') → SSet.NatEquiv (f ≫ r ≫ g) ((m ≫ n) ≫ n') :=
    fun f r g m c n n' e he => by
      rw [← Category.assoc f, e, Category.assoc, Category.assoc]
      exact natEquiv_comp_left m he
  rw [show nerveMap (smallDiagrams C ⋙ diagramsToLFib (𝟙 (nerve (AsSmall.{u} Cᵒᵖ)))) =
    nerveMap (smallDiagrams C) ≫ nerveMap (diagramsToLFib (𝟙 _)) from rfl]
  exact gen (curry (diagramsToSpaces C)) ρ Φ (nerveMap (smallDiagrams C)) _
    (nerveMap (diagramsToLFib (𝟙 _))) _ (curry_diagramsToSpaces_comp_pre C) h

end DerivedGeometry
