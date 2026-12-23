/-
The hexagons of the bubble braiding.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.BubbleInverse

/-!
# Hexagons

The double crossing of an object past a pair is the composite of the two double crossings: the
crossings back of one bubble meet the crossings of the next one and cancel.

* `DefectTQFT.SpecialOrbifoldDatum.CrossingObject.average_crossPair_right`: an object past a pair.
* `CrossingObject.average_crossPair_left`: a pair past an object.
-/

universe w v u

noncomputable section

namespace DefectTQFT

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}

namespace SpecialOrbifoldDatum.CrossingObject

variable {D : SpecialOrbifoldDatum k θ} (X Y Z : D.CrossingObject) (i : Fin 2)

/-- The weighted crossing back of a pair. -/
abbrev pairSigmaBar : D.T ⊗ (X.X ⊗ Y.X) ⟶ (X.X ⊗ Y.X) ⊗ D.T :=
  crossPairBar (X.sigmaBar i) (Y.sigmaBar i)

/-- Above the bubble the first object crosses onto the second sheet at once. -/
theorem bubbleBraiding_sigma_one :
    bubbleBraiding X Y ▷ D.T ≫ (α_ Y.X X.X D.T).hom ≫ Y.X ◁ X.sigma 1 =
      mixedPair X Y ≫ D.T ◁ (β_ X.X Y.X).hom ≫ (α_ D.T Y.X X.X).inv ≫ Y.sigmaBar 0 ▷ X.X ≫
        (α_ Y.X D.T X.X).hom := by
  let R₁ := contraction (actFirstRight true (D.actAt 1) Y.X) X.bimodule.actLeft
  have hd : bubbleBraiding X Y ▷ D.T ≫ (α_ Y.X X.X D.T).hom ≫ Y.X ◁ X.sigma 1 =
      doubleCrossing X Y ≫ (α_ Y.X X.X D.T).hom ≫ Y.X ◁ X.sigma 1 := by
    rw [← bubbleBraiding_whiskerRight_below, contraction_actSecondRight]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp]
    rw [X.below_sigma]
  have hY : Y.sigmaBar 0 ▷ X.X ≫ (α_ Y.X D.T X.X).hom ≫ Y.X ◁ X.above 1 =
      R₁ ≫ Y.sigmaBar 0 ▷ X.X ≫ (α_ Y.X D.T X.X).hom := by
    have h : Y.sigmaBar 0 ▷ D.A ≫ actSecondRight (D.actAt 1) Y.X =
        actFirstRight true (D.actAt 1) Y.X ≫ Y.sigmaBar 0 :=
      (Y.isCrossingBar_sigmaBar 0).rightOther.symm
    have e := contraction_natural (g := 𝟙 X.X) (l := X.bimodule.actLeft)
      (l' := X.bimodule.actLeft) h (by simp)
    simp only [tensorHom_id, contraction_actSecondRight] at e
    rw [← cancel_mono (α_ Y.X D.T X.X).inv]
    simpa [R₁] using e
  have hR : mixedPair X Y ≫ D.T ◁ (β_ X.X Y.X).hom ≫ (α_ D.T Y.X X.X).inv ≫ R₁ =
      mixedPair X Y ≫ D.T ◁ (β_ X.X Y.X).hom ≫ (α_ D.T Y.X X.X).inv := by
    have h : R₁ = (α_ D.T Y.X X.X).hom ≫ D.T ◁ (β_ X.X Y.X).inv ≫ (α_ D.T X.X Y.X).inv ≫
        X.above 1 ▷ Y.X ≫ (α_ D.T X.X Y.X).hom ≫ D.T ◁ (β_ X.X Y.X).hom ≫
          (α_ D.T Y.X X.X).inv := contraction_actFirstRight true _ _ _
    rw [h]
    simp only [mixedPair, crossPair, Category.assoc, Iso.inv_hom_id_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id,
      Category.id_comp, Iso.hom_inv_id_assoc]
    rw [← comp_whiskerRight_assoc, X.sigma_above 1]
  rw [hd, doubleCrossing, mixedPairBar, crossPairBar]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp,
    X.sigmaBar_sigma 1]
  rw [hY, reassoc_of% hR]

/-- Below the bubble the second object crosses back from the first sheet at the last. -/
theorem sigmaBar_zero_bubbleBraiding :
    X.X ◁ Y.sigmaBar 0 ≫ (α_ X.X Y.X D.T).inv ≫ bubbleBraiding X Y ▷ D.T =
      (α_ X.X D.T Y.X).inv ≫ X.sigma 1 ▷ Y.X ≫ (α_ D.T X.X Y.X).hom ≫
        D.T ◁ (β_ X.X Y.X).hom ≫ mixedPairBar X Y := by
  have hd : X.X ◁ Y.sigmaBar 0 ≫ (α_ X.X Y.X D.T).inv ≫ bubbleBraiding X Y ▷ D.T =
      X.X ◁ Y.sigmaBar 0 ≫ (α_ X.X Y.X D.T).inv ≫ doubleCrossing X Y := by
    conv_lhs => rw [← Y.sigmaBar_below 0, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [← contraction_average_doubleCrossing, average_doubleCrossing, contraction_actSecondRight]
    simp
  have h₀ : contraction (actFirstRight false (D.actAt 0) X.X) Y.bimodule.actLeft =
      (α_ D.T X.X Y.X).hom ≫ D.T ◁ (β_ X.X Y.X).hom ≫ (α_ D.T Y.X X.X).inv ≫
      Y.above 0 ▷ X.X ≫ (α_ D.T Y.X X.X).hom ≫ D.T ◁ (β_ X.X Y.X).inv ≫
        (α_ D.T X.X Y.X).inv := contraction_actFirstRight false _ _ _
  rw [hd, doubleCrossing]
  simp only [mixedPair, crossPair, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, Y.sigmaBar_sigma 0]
  have e := sigma_one_whiskerRight_contraction X Y
  rw [← cancel_epi (α_ X.X D.T Y.X).inv, Iso.inv_hom_id_assoc] at e
  rw [← reassoc_of% e, h₀]
  simp only [mixedPairBar, crossPairBar, Category.assoc, Iso.inv_hom_id_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
    Category.id_comp, Iso.hom_inv_id_assoc]
  rw [← comp_whiskerRight_assoc, Y.above_sigmaBar 0]

/-- The double crossing of an object past a pair averages to the two bubble braidings. -/
theorem average_crossPair_right :
    D.average (crossPair (X.sigma 1) (pairSigma Y Z 0) ≫ D.T ◁ (β_ X.X (Y.X ⊗ Z.X)).hom ≫
        crossPairBar (pairSigmaBar Y Z 0) (X.sigmaBar 1)) =
      (α_ X.X Y.X Z.X).inv ≫ bubbleBraiding X Y ▷ Z.X ≫ (α_ Y.X X.X Z.X).hom ≫
        Y.X ◁ bubbleBraiding X Z ≫ (α_ Y.X Z.X X.X).inv := by
  let C₁ := (α_ X.X Y.X Z.X).inv ≫ bubbleBraiding X Y ▷ Z.X ≫ (α_ Y.X X.X Z.X).hom ≫
    Y.X ◁ bubbleBraiding X Z ≫ (α_ Y.X Z.X X.X).inv
  have h : C₁ ▷ D.T ≫ contraction (actSecondRight X.bimodule.actRight (Y.X ⊗ Z.X))
      D.bimodule.actLeft =
      crossPair (X.sigma 1) (pairSigma Y Z 0) ≫ D.T ◁ (β_ X.X (Y.X ⊗ Z.X)).hom ≫
        crossPairBar (pairSigmaBar Y Z 0) (X.sigmaBar 1) := by
    calc
      _ = 𝟙 _ ⊗≫ bubbleBraiding X Y ▷ (Z.X ⊗ D.T) ⊗≫
          Y.X ◁ (bubbleBraiding X Z ▷ D.T ≫
            contraction (actSecondRight X.bimodule.actRight Z.X) D.bimodule.actLeft) ⊗≫ 𝟙 _ := by
        simp only [C₁, contraction_actSecondRight]; monoidal
      _ = 𝟙 _ ⊗≫ (bubbleBraiding X Y ▷ (Z.X ⊗ D.T) ≫ (Y.X ⊗ X.X) ◁ Z.sigma 0) ⊗≫
          Y.X ◁ X.sigma 1 ▷ Z.X ⊗≫ Y.X ◁ D.T ◁ (β_ X.X Z.X).hom ⊗≫
            Y.X ◁ mixedPairBar X Z ⊗≫ 𝟙 _ := by
        rw [bubbleBraiding_whiskerRight_below]
        simp only [doubleCrossing, mixedPair, crossPair]
        monoidal
      _ = 𝟙 _ ⊗≫ (X.X ⊗ Y.X) ◁ Z.sigma 0 ⊗≫
          (bubbleBraiding X Y ▷ D.T ≫ (α_ Y.X X.X D.T).hom ≫ Y.X ◁ X.sigma 1) ▷ Z.X ⊗≫
            Y.X ◁ D.T ◁ (β_ X.X Z.X).hom ⊗≫ Y.X ◁ mixedPairBar X Z ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ (X.X ⊗ Y.X) ◁ Z.sigma 0 ⊗≫ mixedPair X Y ▷ Z.X ⊗≫
          D.T ◁ (β_ X.X Y.X).hom ▷ Z.X ⊗≫
          (Y.sigmaBar 0 ▷ (X.X ⊗ Z.X) ≫ (Y.X ⊗ D.T) ◁ (β_ X.X Z.X).hom) ⊗≫
            Y.X ◁ mixedPairBar X Z ⊗≫ 𝟙 _ := by
        rw [bubbleBraiding_sigma_one]; monoidal
      _ = _ := by
        rw [← whisker_exchange, braiding_tensor_right_hom]
        simp only [mixedPair, mixedPairBar, pairSigma, pairSigmaBar, crossPair, crossPairBar]
        monoidal
  rw [← h, D.average_whiskerRight_comp, D.average_contraction
    (r := actSecondRight X.bimodule.actRight (Y.X ⊗ Z.X))
    (pairBimodule (pairBimodule Y.bimodule Z.bimodule) X.bimodule).actRight_one, Category.comp_id]

/-- The double crossing of a pair past an object averages to the two bubble braidings. -/
theorem average_crossPair_left :
    D.average (crossPair (pairSigma X Y 1) (Z.sigma 0) ≫ D.T ◁ (β_ (X.X ⊗ Y.X) Z.X).hom ≫
        crossPairBar (Z.sigmaBar 0) (pairSigmaBar X Y 1)) =
      (α_ X.X Y.X Z.X).hom ≫ X.X ◁ bubbleBraiding Y Z ≫ (α_ X.X Z.X Y.X).inv ≫
        bubbleBraiding X Z ▷ Y.X ≫ (α_ Z.X X.X Y.X).hom := by
  let C₂ := (α_ X.X Y.X Z.X).hom ≫ X.X ◁ bubbleBraiding Y Z ≫ (α_ X.X Z.X Y.X).inv ≫
    bubbleBraiding X Z ▷ Y.X ≫ (α_ Z.X X.X Y.X).hom
  have h : C₂ ▷ D.T ≫ contraction (actSecondRight (actSecondRight Y.bimodule.actRight X.X) Z.X)
      D.bimodule.actLeft =
      crossPair (pairSigma X Y 1) (Z.sigma 0) ≫ D.T ◁ (β_ (X.X ⊗ Y.X) Z.X).hom ≫
        crossPairBar (Z.sigmaBar 0) (pairSigmaBar X Y 1) := by
    calc
      _ = 𝟙 _ ⊗≫ X.X ◁ bubbleBraiding Y Z ▷ D.T ⊗≫
          (bubbleBraiding X Z ▷ (Y.X ⊗ D.T) ≫ (Z.X ⊗ X.X) ◁ Y.below) ⊗≫ 𝟙 _ := by
        simp only [C₂, contraction_actSecondRight]; monoidal
      _ = 𝟙 _ ⊗≫ X.X ◁ (bubbleBraiding Y Z ▷ D.T ≫
            contraction (actSecondRight Y.bimodule.actRight Z.X) D.bimodule.actLeft) ⊗≫
          bubbleBraiding X Z ▷ (Y.X ⊗ D.T) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        simp only [contraction_actSecondRight]
        monoidal
      _ = 𝟙 _ ⊗≫ X.X ◁ (mixedPair Y Z ≫ D.T ◁ (β_ Y.X Z.X).hom) ⊗≫
          X.X ◁ Z.sigmaBar 0 ▷ Y.X ⊗≫
          ((X.X ⊗ Z.X) ◁ Y.sigmaBar 1 ≫ bubbleBraiding X Z ▷ (Y.X ⊗ D.T)) ⊗≫ 𝟙 _ := by
        rw [bubbleBraiding_whiskerRight_below]
        simp only [doubleCrossing, mixedPairBar, crossPairBar]
        monoidal
      _ = 𝟙 _ ⊗≫ X.X ◁ (mixedPair Y Z ≫ D.T ◁ (β_ Y.X Z.X).hom) ⊗≫
          (X.X ◁ Z.sigmaBar 0 ≫ (α_ X.X Z.X D.T).inv ≫ bubbleBraiding X Z ▷ D.T) ▷ Y.X ⊗≫
            (Z.X ⊗ X.X) ◁ Y.sigmaBar 1 ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ X.X ◁ mixedPair Y Z ⊗≫
          ((X.X ⊗ D.T) ◁ (β_ Y.X Z.X).hom ≫ X.sigma 1 ▷ (Z.X ⊗ Y.X)) ⊗≫
            D.T ◁ (β_ X.X Z.X).hom ▷ Y.X ⊗≫ mixedPairBar X Z ▷ Y.X ⊗≫
              (Z.X ⊗ X.X) ◁ Y.sigmaBar 1 ⊗≫ 𝟙 _ := by
        rw [sigmaBar_zero_bubbleBraiding]; monoidal
      _ = _ := by
        rw [whisker_exchange, braiding_tensor_left_hom]
        simp only [mixedPair, mixedPairBar, pairSigma, pairSigmaBar, crossPair, crossPairBar]
        monoidal
  rw [← h, D.average_whiskerRight_comp, D.average_contraction
    (r := actSecondRight (actSecondRight Y.bimodule.actRight X.X) Z.X)
    (pairBimodule Z.bimodule (pairBimodule X.bimodule Y.bimodule)).actRight_one, Category.comp_id]

end SpecialOrbifoldDatum.CrossingObject

end DefectTQFT
