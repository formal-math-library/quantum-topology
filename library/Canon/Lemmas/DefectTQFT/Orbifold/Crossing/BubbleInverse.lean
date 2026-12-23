/-
The inverse of the bubble braiding.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.BubbleSlide

/-!
# The inverse bubble

Crossing `T` onto the two sheets, braiding backwards and crossing back averages to a map that is
inverse to the bubble braiding up to the contraction over `A`.

* `DefectTQFT.SpecialOrbifoldDatum.CrossingObject.bubbleBraidingInv`: the map.
* `CrossingObject.bubbleBraiding_inv`, `bubbleBraidingInv_bubbleBraiding`: it is the inverse.
-/

universe w v u

noncomputable section

namespace DefectTQFT

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}

namespace SpecialOrbifoldDatum.CrossingObject

variable {D : SpecialOrbifoldDatum k θ} (X Y : D.CrossingObject)

/-- An action of the other sheet passes a crossing of the first of two objects. -/
theorem sigma_one_whiskerRight_contraction :
    X.sigma 1 ▷ Y.X ≫ contraction (actFirstRight false (D.actAt 0) X.X) Y.bimodule.actLeft =
      (α_ X.X D.T Y.X).hom ≫ X.X ◁ Y.above 0 ≫ (α_ X.X D.T Y.X).inv ≫ X.sigma 1 ▷ Y.X := by
  have h : X.sigma 1 ▷ D.A ≫ actFirstRight false (D.actAt 0) X.X =
      actSecondRight (D.actAt 0) X.X ≫ X.sigma 1 := (X.isCrossing_sigma 1).rightOther.symm
  have e := contraction_natural (g := 𝟙 Y.X) (l := Y.bimodule.actLeft) (l' := Y.bimodule.actLeft) h
    (by simp)
  simp only [tensorHom_id, contraction_actSecondRight, Category.assoc] at e
  exact e

/-- An action of the other sheet passes a crossing of the first of two objects. -/
theorem sigma_zero_whiskerRight_contraction :
    Y.sigma 0 ▷ X.X ≫ contraction (actFirstRight true (D.actAt 1) Y.X) X.bimodule.actLeft =
      (α_ Y.X D.T X.X).hom ≫ Y.X ◁ X.above 1 ≫ (α_ Y.X D.T X.X).inv ≫ Y.sigma 0 ▷ X.X := by
  have h : Y.sigma 0 ▷ D.A ≫ actFirstRight true (D.actAt 1) Y.X =
      actSecondRight (D.actAt 1) Y.X ≫ Y.sigma 0 := (Y.isCrossing_sigma 0).rightOther.symm
  have e := contraction_natural (g := 𝟙 X.X) (l := X.bimodule.actLeft) (l' := X.bimodule.actLeft) h
    (by simp)
  simp only [tensorHom_id, contraction_actSecondRight, Category.assoc] at e
  exact e

/-- The map on two crossed strands that crosses, braids backwards and crosses back. -/
def doubleCrossingInv : (Y.X ⊗ X.X) ⊗ D.T ⟶ (X.X ⊗ Y.X) ⊗ D.T :=
  mixedPairSwap X Y ≫ D.T ◁ (β_ X.X Y.X).inv ≫ crossPairBar (X.sigmaBar 1) (Y.sigmaBar 0)

/-- The average of the backwards double crossing. -/
def bubbleBraidingInv : Y.X ⊗ X.X ⟶ X.X ⊗ Y.X :=
  D.average (doubleCrossingInv X Y)

/-- The backwards double crossing absorbs the contraction beside `T` below. -/
theorem below_doubleCrossingInv :
    contraction (actSecondRight X.bimodule.actRight Y.X) D.bimodule.actLeft ≫
      doubleCrossingInv X Y = doubleCrossingInv X Y := by
  rw [doubleCrossingInv, reassoc_of% contraction_crossPair (X.below_sigma 1)]

/-- The backwards double crossing absorbs the contraction beside `T` above. -/
theorem doubleCrossingInv_below :
    doubleCrossingInv X Y ≫
      contraction (actSecondRight Y.bimodule.actRight X.X) D.bimodule.actLeft =
      doubleCrossingInv X Y := by
  simp only [doubleCrossingInv, Category.assoc]
  rw [crossPairBar_contraction (Y.sigmaBar_below 0)]

/-- The crossings back and forth fix the backwards braided crossings. -/
theorem mixedPairSwap_braiding_absorb :
    mixedPairSwap X Y ≫ D.T ◁ (β_ X.X Y.X).inv ≫ crossPairBar (X.sigmaBar 1) (Y.sigmaBar 0) ≫
      mixedPair X Y = mixedPairSwap X Y ≫ D.T ◁ (β_ X.X Y.X).inv := by
  let R₀ := contraction (actFirstRight false (D.actAt 0) X.X) Y.bimodule.actLeft
  let R₁ := contraction (actFirstRight true (D.actAt 1) Y.X) X.bimodule.actLeft
  have e1 : crossPairBar (X.sigmaBar 1) (Y.sigmaBar 0) ≫ mixedPair X Y =
      (α_ D.T X.X Y.X).inv ≫ X.above 1 ▷ Y.X ≫ R₀ ≫ (α_ D.T X.X Y.X).hom := by
    simp only [mixedPair, crossPairBar, crossPair, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, Y.sigmaBar_sigma 0, ← X.sigmaBar_sigma 1,
      comp_whiskerRight, Category.assoc, reassoc_of% sigma_one_whiskerRight_contraction X Y]
  have h₀ : R₀ = (α_ D.T X.X Y.X).hom ≫ D.T ◁ (β_ X.X Y.X).hom ≫ (α_ D.T Y.X X.X).inv ≫
      Y.above 0 ▷ X.X ≫ (α_ D.T Y.X X.X).hom ≫ D.T ◁ (β_ X.X Y.X).inv ≫
        (α_ D.T X.X Y.X).inv := contraction_actFirstRight false _ _ _
  have h₁ : R₁ = (α_ D.T Y.X X.X).hom ≫ D.T ◁ (β_ X.X Y.X).inv ≫ (α_ D.T X.X Y.X).inv ≫
      X.above 1 ▷ Y.X ≫ (α_ D.T X.X Y.X).hom ≫ D.T ◁ (β_ X.X Y.X).hom ≫
        (α_ D.T Y.X X.X).inv := contraction_actFirstRight true _ _ _
  have e2 : mixedPairSwap X Y ≫ (α_ D.T Y.X X.X).inv ≫ R₁ =
      mixedPairSwap X Y ≫ (α_ D.T Y.X X.X).inv := by
    simp only [mixedPairSwap, crossPair, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id]
    rw [sigma_zero_whiskerRight_contraction X Y]
    simp only [Iso.inv_hom_id_assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, X.sigma_above 1]
    simp
  have e3 : mixedPairSwap X Y ≫ (α_ D.T Y.X X.X).inv ≫ Y.above 0 ▷ X.X =
      mixedPairSwap X Y ≫ (α_ D.T Y.X X.X).inv := by
    simp only [mixedPairSwap, crossPair, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id]
    rw [← comp_whiskerRight, Y.sigma_above 0]
    simp
  rw [e1, h₀]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [h₁] at e2
  simp only [Iso.inv_hom_id_assoc] at e2
  rw [reassoc_of% e2, reassoc_of% e3, Iso.inv_hom_id_assoc]

/-- The bubble braiding and the backwards bubble compose to the contraction. -/
theorem bubbleBraiding_inv :
    bubbleBraiding X Y ≫ bubbleBraidingInv X Y =
      contraction X.bimodule.actRight Y.bimodule.actLeft := by
  have h : bubbleBraiding X Y ▷ D.T ≫ doubleCrossingInv X Y =
      contraction (actSecondRight Y.bimodule.actRight X.X) D.bimodule.actLeft ≫
        contraction X.bimodule.actRight Y.bimodule.actLeft ▷ D.T := by
    rw [← below_doubleCrossingInv, reassoc_of% bubbleBraiding_whiskerRight_below X Y,
      doubleCrossing, doubleCrossingInv]
    simp only [Category.assoc]
    rw [reassoc_of% mixedPair_braiding_absorb X Y, ← MonoidalCategory.whiskerLeft_comp_assoc,
      Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id, Category.id_comp,
      crossPair_sigma_sigmaBar, contraction_actSecondRight]
    simp
  rw [bubbleBraidingInv, ← D.average_whiskerRight_comp, h, D.average_comp_whiskerRight,
    D.average_contraction (r := actSecondRight Y.bimodule.actRight X.X)
      (pairBimodule X.bimodule Y.bimodule).actRight_one, Category.id_comp]

/-- The backwards bubble and the bubble braiding compose to the contraction. -/
theorem bubbleBraidingInv_bubbleBraiding :
    bubbleBraidingInv X Y ≫ bubbleBraiding X Y =
      contraction Y.bimodule.actRight X.bimodule.actLeft := by
  have h : doubleCrossingInv X Y ≫ bubbleBraiding X Y ▷ D.T =
      contraction (actSecondRight X.bimodule.actRight Y.X) D.bimodule.actLeft ≫
        contraction Y.bimodule.actRight X.bimodule.actLeft ▷ D.T := by
    conv_lhs => rw [← doubleCrossingInv_below]
    rw [Category.assoc, ← average_doubleCrossing, contraction_average_doubleCrossing,
      doubleCrossing, doubleCrossingInv]
    simp only [Category.assoc]
    rw [reassoc_of% mixedPairSwap_braiding_absorb X Y, ← MonoidalCategory.whiskerLeft_comp_assoc,
      Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.id_comp,
      mixedPairSwap_mixedPairBar, contraction_actSecondRight]
    simp
  rw [bubbleBraidingInv, ← D.average_comp_whiskerRight, h, D.average_comp_whiskerRight,
    D.average_contraction (r := actSecondRight X.bimodule.actRight Y.X)
      (pairBimodule Y.bimodule X.bimodule).actRight_one, Category.id_comp]

end SpecialOrbifoldDatum.CrossingObject

end DefectTQFT
