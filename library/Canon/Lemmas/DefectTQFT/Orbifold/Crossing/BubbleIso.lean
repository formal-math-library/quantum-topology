/-
The braiding of products in `C_A`.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.BubbleHexagon
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.Monoidal

/-!
# The braiding of products

The bubble braiding descends to an isomorphism of products in `C_A`; past a product it is the
composite of the braidings past the factors.

* `DefectTQFT.SpecialOrbifoldDatum.CrossingObject.pairBraiding`: the isomorphism.
* `CrossingObject.pairProj_pairBraiding`: it is the bubble braiding on pairs.
* `CrossingObject.pairProj_bubbleBraiding_right`, `pairProj_bubbleBraiding_left`: the hexagons.
-/

universe w v u

noncomputable section

namespace DefectTQFT

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory Limits

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [IsIdempotentComplete C] {k : Type w} [Field k] [Preadditive C]
  [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}

namespace SpecialOrbifoldDatum.CrossingObject

variable {D : SpecialOrbifoldDatum k θ} (X Y Z : D.CrossingObject)

/-- The bubble braiding followed by the projection is a morphism out of the product. -/
def pairBraidingHom : pairObject X Y ⟶ pairObject Y X :=
  pairLift X Y (bubbleBraiding X Y ≫ pairProj Y X)
    ((bubbleBraiding_isBalanced X Y).comp _)
    (by rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, pairProj_left,
      reassoc_of% bubbleBraiding_left X Y])
    (by rw [comp_whiskerRight, Category.assoc, pairProj_right,
      reassoc_of% bubbleBraiding_right X Y])
    (fun i => by rw [comp_whiskerRight, Category.assoc, pairProj_tau,
      reassoc_of% bubbleBraiding_pairTau X Y i, MonoidalCategory.whiskerLeft_comp])

/-- On pairs the morphism of products is the bubble braiding. -/
@[reassoc]
theorem pairProj_pairBraidingHom :
    pairProj X Y ≫ (pairBraidingHom X Y).1 = bubbleBraiding X Y ≫ pairProj Y X :=
  pairProj_incl_comp X Y ((bubbleBraiding_isBalanced X Y).comp _)

/-- The braiding of two products. -/
def pairBraiding : pairObject X Y ≅ pairObject Y X :=
  isoMk (pairBraidingHom X Y) (pairIncl Y X ≫ bubbleBraidingInv X Y ≫ pairProj X Y)
    (by
      have h : pairProj X Y ≫ (pairBraidingHom X Y).1 ≫
          pairIncl Y X ≫ bubbleBraidingInv X Y ≫ pairProj X Y = pairProj X Y := by
        rw [pairProj_pairBraidingHom_assoc, pairProj_incl_assoc, bubbleBraiding_contraction_assoc,
          reassoc_of% bubbleBraiding_inv X Y, ← pairProj_incl]
        simp
      rw [← cancel_epi (pairProj X Y), h, Category.comp_id])
    (by
      simp only [Category.assoc]
      rw [pairProj_pairBraidingHom, reassoc_of% bubbleBraidingInv_bubbleBraiding X Y,
        ← pairProj_incl_assoc, pairIncl_proj_assoc]
      simp)

/-- On pairs the braiding of products is the bubble braiding. -/
@[reassoc]
theorem pairProj_pairBraiding :
    pairProj X Y ≫ (pairBraiding X Y).hom.1 = bubbleBraiding X Y ≫ pairProj Y X :=
  pairProj_pairBraidingHom X Y

/-- The weighted crossing of a product is that of the pair. -/
theorem pairProj_sigma (i : Fin 2) :
    pairProj X Y ▷ D.T ≫ (pairObject X Y).sigma i =
      pairSigma X Y i ≫ D.T ◁ pairProj X Y := by
  rw [← weighted_pairTau, sigma, weighted, weighted, ← whisker_exchange_assoc,
    pairProj_tau_assoc, whisker_exchange]
  simp only [Category.assoc]

omit [IsIdempotentComplete C] in
/-- The weighted crossing back of a pair is its crossing back with the weights. -/
theorem weighted_pairTauBar (i : Fin 2) :
    (D.sheetWeight i).hom ▷ (X.X ⊗ Y.X) ≫ pairTauBar X Y i ≫
        (X.X ⊗ Y.X) ◁ D.leftWeight.hom = pairSigmaBar X Y i := by
  have hp : X.tauBar i ≫ X.rightWeight.hom ▷ D.T = X.tauBar i ≫ X.X ◁ D.leftWeight.hom := by
    have hr : X.rightWeight.hom ▷ D.A ≫ X.bimodule.actRight =
        X.bimodule.actRight ≫ X.rightWeight.hom :=
      whiskerRight_actRightBy X.bimodule.actRight_mul D.psi_mul_left D.psi_mul_right
    rw [← X.tauBar_contraction i, Category.assoc, Category.assoc,
      ← whiskerRight_comp_contraction D hr,
      ← whiskerLeft_comp_contraction D D.actLeft_leftWeight,
      X.rightWeight_comp (X.below_below)]
  have hs : D.T ◁ X.rightWeight.hom ≫ X.tauBar i = X.tauBar i ≫ X.X ◁ (D.sheetWeight i).hom := by
    have h := actRightBy_naturality (X.tauBar_right i).symm D.psi.hom
    rwa [actRightBy_actSecondRight, actRightBy_actSecondRight] at h
  have hw : X.weightedTauBar i =
      X.tauBar i ≫ X.X ◁ D.leftWeight.hom ≫ X.X ◁ (D.sheetWeight i).hom := by
    rw [weightedTauBar]
    change D.T ◁ X.rightWeight.hom ≫ X.tauBar i ≫ X.rightWeight.hom ▷ D.T = _
    rw [reassoc_of% hs, whisker_exchange, reassoc_of% hp]
  rw [pairTauBar_eq, crossPairBar_whiskerLeft, whiskerRight_crossPairBar, hw]
  simp only [← Category.assoc]
  rw [crossPairBar_mid]
  simp only [pairSigmaBar, sigmaBar, Category.assoc]

/-- The weighted crossing back of a product is that of the pair. -/
theorem pairProj_sigmaBar (i : Fin 2) :
    D.T ◁ pairProj X Y ≫ (pairObject X Y).sigmaBar i =
      pairSigmaBar X Y i ≫ pairProj X Y ▷ D.T := by
  rw [← weighted_pairTauBar, sigmaBar, whisker_exchange_assoc, pairProj_tauBar_assoc,
    ← whisker_exchange]
  simp only [Category.assoc]

/-- Past a product the bubble braiding is that past the factors. -/
theorem pairProj_bubbleBraiding_right :
    X.X ◁ pairProj Y Z ≫ bubbleBraiding X (pairObject Y Z) =
      (α_ X.X Y.X Z.X).inv ≫ bubbleBraiding X Y ▷ Z.X ≫ (α_ Y.X X.X Z.X).hom ≫
        Y.X ◁ bubbleBraiding X Z ≫ (α_ Y.X Z.X X.X).inv ≫ pairProj Y Z ▷ X.X := by
  have hp : (X.X ◁ pairProj Y Z) ▷ D.T ≫ mixedPair X (pairObject Y Z) =
      crossPair (X.sigma 1) (pairSigma Y Z 0) ≫ D.T ◁ (X.X ◁ pairProj Y Z) := by
    simpa using crossPair_natural (f := 𝟙 X.X) (g := pairProj Y Z) (a := X.sigma 1)
      (a' := X.sigma 1) (by simp) (pairProj_sigma Y Z 0)
  have hq : D.T ◁ (pairProj Y Z ▷ X.X) ≫ mixedPairBar X (pairObject Y Z) =
      crossPairBar (pairSigmaBar Y Z 0) (X.sigmaBar 1) ≫ (pairProj Y Z ▷ X.X) ▷ D.T := by
    simpa using crossPairBar_natural (f := pairProj Y Z) (g := 𝟙 X.X) (b := X.sigmaBar 1)
      (b' := X.sigmaBar 1) (pairProj_sigmaBar Y Z 0) (by simp)
  have h : (X.X ◁ pairProj Y Z) ▷ D.T ≫ doubleCrossing X (pairObject Y Z) =
      (crossPair (X.sigma 1) (pairSigma Y Z 0) ≫ D.T ◁ (β_ X.X (Y.X ⊗ Z.X)).hom ≫
        crossPairBar (pairSigmaBar Y Z 0) (X.sigmaBar 1)) ≫ (pairProj Y Z ▷ X.X) ▷ D.T := by
    simp only [doubleCrossing, Category.assoc]
    rw [← hq, reassoc_of% hp, ← MonoidalCategory.whiskerLeft_comp_assoc,
      braiding_naturality_right, MonoidalCategory.whiskerLeft_comp_assoc]
  rw [← average_doubleCrossing, ← D.average_whiskerRight_comp, h, D.average_comp_whiskerRight,
    average_crossPair_right]
  simp only [Category.assoc]

/-- Past an object the bubble braiding of a product is that of the factors. -/
theorem pairProj_bubbleBraiding_left :
    pairProj X Y ▷ Z.X ≫ bubbleBraiding (pairObject X Y) Z =
      (α_ X.X Y.X Z.X).hom ≫ X.X ◁ bubbleBraiding Y Z ≫ (α_ X.X Z.X Y.X).inv ≫
        bubbleBraiding X Z ▷ Y.X ≫ (α_ Z.X X.X Y.X).hom ≫ Z.X ◁ pairProj X Y := by
  have hp : (pairProj X Y ▷ Z.X) ▷ D.T ≫ mixedPair (pairObject X Y) Z =
      crossPair (pairSigma X Y 1) (Z.sigma 0) ≫ D.T ◁ (pairProj X Y ▷ Z.X) := by
    simpa using crossPair_natural (f := pairProj X Y) (g := 𝟙 Z.X) (b := Z.sigma 0)
      (b' := Z.sigma 0) (pairProj_sigma X Y 1) (by simp)
  have hq : D.T ◁ (Z.X ◁ pairProj X Y) ≫ mixedPairBar (pairObject X Y) Z =
      crossPairBar (Z.sigmaBar 0) (pairSigmaBar X Y 1) ≫ (Z.X ◁ pairProj X Y) ▷ D.T := by
    simpa using crossPairBar_natural (f := 𝟙 Z.X) (g := pairProj X Y) (a := Z.sigmaBar 0)
      (a' := Z.sigmaBar 0) (by simp) (pairProj_sigmaBar X Y 1)
  have h : (pairProj X Y ▷ Z.X) ▷ D.T ≫ doubleCrossing (pairObject X Y) Z =
      (crossPair (pairSigma X Y 1) (Z.sigma 0) ≫ D.T ◁ (β_ (X.X ⊗ Y.X) Z.X).hom ≫
        crossPairBar (Z.sigmaBar 0) (pairSigmaBar X Y 1)) ≫ (Z.X ◁ pairProj X Y) ▷ D.T := by
    simp only [doubleCrossing, Category.assoc]
    rw [← hq, reassoc_of% hp, ← MonoidalCategory.whiskerLeft_comp_assoc,
      braiding_naturality_left, MonoidalCategory.whiskerLeft_comp_assoc]
  rw [← average_doubleCrossing, ← D.average_whiskerRight_comp, h, D.average_comp_whiskerRight,
    average_crossPair_left]
  simp only [Category.assoc]

end SpecialOrbifoldDatum.CrossingObject

end DefectTQFT
