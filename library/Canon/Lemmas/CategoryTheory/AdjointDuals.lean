import Canon.Lemmas.CobordismGeneral.Bicategory.ReversedAdjunction
import Canon.Lemmas.TensorCat.PivotalOfDuals
import Mathlib.CategoryTheory.Bicategory.SingleObj
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# Right adjoints of an evaluation and a coevaluation

The isomorphism classes of 1-morphisms of a symmetric monoidal bicategory form a symmetric monoidal
category, in which some morphisms have adjoints. If the evaluation and the coevaluation of a dual
pair have right adjoints, then these are again the coevaluation and the evaluation of a dual pair.
So up to automorphisms of one of the objects they are the given coevaluation and evaluation with the
two factors exchanged.

## Main results

* `CobordismGeneral.Values.AdjointRelation.exists_exactPairing`
* `CobordismGeneral.Values.AdjointRelation.exists_iso`: the automorphism.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace CobordismGeneral.Values.AdjointRelation

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  (R : AdjointRelation (MonoidalSingleObj C)) {X Y : C} (p : ExactPairing X Y) {r : 𝟙_ C ⟶ Y ⊗ X}
  {r' : X ⊗ Y ⟶ 𝟙_ C}

/-- Right adjoints of the evaluation and the coevaluation of a dual pair are the coevaluation and
the evaluation of a dual pair in the other order. -/
theorem exists_exactPairing (he : R.rel (a := .star C) (b := .star C) p.evaluation' r)
    (hc : R.rel (a := .star C) (b := .star C) p.coevaluation' r') :
    ∃ q : ExactPairing Y X, q.coevaluation' = r ∧ q.evaluation' = r' := by
  have left {f g : C} (η : 𝟙_ C ⟶ f ⊗ g) (ε : g ⊗ f ⟶ 𝟙_ C) :
      Bicategory.leftZigzag (B := MonoidalSingleObj C) (a := .star C) (b := .star C) η ε =
        η ▷ f ≫ (α_ f g f).hom ≫ f ◁ ε := by
    simp only [Bicategory.leftZigzag, CategoryTheory.bicategoricalComp,
      BicategoricalCoherence.iso, Iso.trans_hom, Iso.refl_hom, Bicategory.whiskerRightIso_hom,
      Category.comp_id, Bicategory.id_whiskerRight]
    rfl
  have right {f g : C} (η : 𝟙_ C ⟶ f ⊗ g) (ε : g ⊗ f ⟶ 𝟙_ C) :
      Bicategory.rightZigzag (B := MonoidalSingleObj C) (a := .star C) (b := .star C) η ε =
        g ◁ η ≫ (α_ g f g).inv ≫ ε ▷ g := by
    simp only [Bicategory.rightZigzag, CategoryTheory.bicategoricalComp,
      BicategoricalCoherence.iso, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
      Bicategory.whiskerRightIso_hom, Category.id_comp, Bicategory.id_whiskerRight]
    rfl
  obtain ⟨adj, rfl, rfl⟩ := R.exists_adjunction (a := .star C) (b := .star C)
    ⟨p.coevaluation', p.evaluation', (left _ _).trans p.evaluation_coevaluation',
      (right _ _).trans p.coevaluation_evaluation'⟩ hc he
  exact ⟨⟨adj.unit, adj.counit, (right _ _).symm.trans adj.right_triangle,
    (left _ _).symm.trans adj.left_triangle⟩, rfl, rfl⟩

/-- **The Serre automorphism.** In a braided monoidal category, right adjoints of the evaluation and
the coevaluation of a dual pair are, up to an automorphism of the first object, the coevaluation and
the evaluation with the factors exchanged. -/
theorem exists_iso [BraidedCategory C]
    (he : R.rel (a := .star C) (b := .star C) p.evaluation' r)
    (hc : R.rel (a := .star C) (b := .star C) p.coevaluation' r') :
    ∃ s : X ≅ X, r = (p.coevaluation' ≫ (β_ Y X).inv) ≫ Y ◁ s.hom ∧
      r' = s.inv ▷ Y ≫ (β_ X Y).hom ≫ p.evaluation' := by
  obtain ⟨q, rfl, rfl⟩ := R.exists_exactPairing p he hc
  let q' : ExactPairing Y X := BraidedCategory.exactPairing_swap X Y
  exact ⟨(rightDualIso q q').symm,
    (PivotalCategoryB.coevaluation_comp_whiskerLeft_rightDualIso_inv q q').symm,
    (PivotalCategoryB.rightDualIso_hom_whiskerRight_evaluation q q').symm⟩

end CobordismGeneral.Values.AdjointRelation
