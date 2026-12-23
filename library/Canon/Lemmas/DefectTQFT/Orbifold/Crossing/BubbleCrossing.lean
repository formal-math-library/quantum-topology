/-
The double crossing of two objects, and its passage past the vertex.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.BubbleAverage
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.PairActions

/-!
# The double crossing

Two objects cross `T` onto different sheets, are braided there and cross back.  Sliding the two
strands past the vertex shows that this map passes the vertex, so that it is the contraction
with its average beside `T`.

* `DefectTQFT.SpecialOrbifoldDatum.CrossingObject.doubleCrossing`: the map.
* `doubleCrossing_vertex`: it passes the vertex.
* `contraction_average_doubleCrossing`: it does not see `T`.
-/

universe w v u

noncomputable section

namespace DefectTQFT

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- A contraction with an action that passes a third object is the contraction conjugated by
that crossing. -/
theorem contraction_actFirstRight {A M N : C} [FrobeniusObj A] (ov : Bool) (r : M ⊗ A ⟶ M)
    (l : A ⊗ N ⟶ N) (X : C) :
    contraction (actFirstRight ov r X) l =
      (α_ M X N).hom ≫ M ◁ (crossLeftwards ov N X).hom ≫ (α_ M N X).inv ≫ contraction r l ▷ X ≫
        (α_ M N X).hom ≫ M ◁ (crossLeftwards ov N X).inv ≫ (α_ M X N).inv := by
  let cN := crossLeftwards ov N X
  let cA := crossLeftwards ov A X
  let e : 𝟙_ C ⟶ A ⊗ A := η[A] ≫ Δ[A]
  have hl : X ◁ l ≫ cN.hom = (α_ X A N).inv ≫ cA.hom ▷ N ≫ (α_ A X N).hom ≫ A ◁ cN.hom ≫
      (α_ A N X).inv ≫ l ▷ X := by
    rw [crossLeftwards_naturality ov l X, crossLeftwards_tensor]
    simp [cN, cA]
  have he : X ◁ e ≫ (α_ X A A).inv ≫ cA.hom ▷ A ≫ (α_ A X A).hom ≫ A ◁ cA.hom ≫ (α_ A A X).inv =
      (ρ_ X).hom ≫ (λ_ X).inv ≫ e ▷ X := by
    rw [← crossLeftwards_tensor, crossLeftwards_naturality,
      CategoryTheory.BraidedCategory.crossLeftwards_unit]
    simp
  simp only [contraction, actFirstRight, MonoidalCategory.tensorHom_def]
  rw [← cancel_mono ((α_ M X N).hom ≫ M ◁ cN.hom)]
  symm
  calc
    _ = 𝟙 _ ⊗≫ M ◁ ((X ⊗ 𝟙_ C) ◁ (𝟙 N) ≫ ((ρ_ X).hom ≫ (λ_ X).inv) ▷ N ≫
          (α_ (𝟙_ C) X N).hom ≫ 𝟙_ C ◁ cN.hom ≫ e ▷ (N ⊗ X)) ⊗≫
        r ▷ ((A ⊗ N) ⊗ X) ⊗≫ M ◁ (l ▷ X) ⊗≫ 𝟙 _ := by
      simp only [cN, e, Category.assoc, Iso.inv_hom_id_assoc,
        ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id]
      monoidal
    _ = 𝟙 _ ⊗≫ M ◁ (((ρ_ X).hom ≫ (λ_ X).inv ≫ e ▷ X) ▷ N ⊗≫ (A ⊗ A) ◁ cN.hom) ⊗≫
        r ▷ ((A ⊗ N) ⊗ X) ⊗≫ M ◁ (l ▷ X) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ M ◁ (X ◁ e ▷ N) ⊗≫ M ◁ (cA.hom ▷ (A ⊗ N)) ⊗≫
        ((M ⊗ A) ◁ (cA.hom ▷ N ⊗≫ A ◁ cN.hom) ≫ r ▷ (A ⊗ (N ⊗ X))) ⊗≫
          M ◁ (l ▷ X) ⊗≫ 𝟙 _ := by
      rw [← he]; monoidal
    _ = 𝟙 _ ⊗≫ M ◁ (X ◁ e ▷ N) ⊗≫ M ◁ (cA.hom ▷ (A ⊗ N)) ⊗≫ r ▷ (X ⊗ (A ⊗ N)) ⊗≫
        M ◁ ((α_ X A N).inv ≫ cA.hom ▷ N ≫ (α_ A X N).hom ≫ A ◁ cN.hom ≫
          (α_ A N X).inv ≫ l ▷ X) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by
      rw [← hl]
      simp only [cN, cA, e, Category.assoc]
      monoidal

/-- An object passing over commutes with a braiding. -/
theorem crossPair_braiding_over {X Y S S' : C} (b : Y ⊗ S ⟶ S' ⊗ Y) :
    crossPair (β_ X S').hom b ≫ S' ◁ (β_ X Y).hom =
      (β_ X Y).hom ▷ S ≫ crossPair b (β_ X S).hom := by
  simp only [crossPair]
  have h := braiding_naturality_right X b
  rw [braiding_tensor_right_hom, braiding_tensor_right_hom] at h
  simp only [Category.assoc] at h ⊢
  rw [← cancel_mono (α_ S' Y X).inv, ← cancel_epi (α_ X Y S).inv]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id]
  exact h

/-- An object passing under commutes with a braiding. -/
theorem crossPair_braiding_under {X Y S S' : C} (a : X ⊗ S ⟶ S' ⊗ X) :
    crossPair a (β_ S Y).inv ≫ S' ◁ (β_ X Y).hom =
      (β_ X Y).hom ▷ S ≫ crossPair (β_ S' Y).inv a := by
  simp only [crossPair]
  have h := braiding_naturality_left a Y
  rw [braiding_tensor_left_hom, braiding_tensor_left_hom] at h
  simp only [Category.assoc] at h ⊢
  rw [← cancel_mono ((α_ S' Y X).inv ≫ (β_ S' Y).hom ▷ X ≫ (α_ Y S' X).hom),
    ← cancel_epi ((α_ X Y S).inv)]
  have e := congrArg (fun t => X ◁ (β_ S Y).inv ≫ (α_ X S Y).inv ≫ t) h
  simpa using e

omit [BraidedCategory C] in
/-- Two objects crossing two strands slide past a map of the strands when each does. -/
theorem dblCross_crossPair_slide {X Y T : C} {aX bX aX' bX' : X ⊗ T ⟶ T ⊗ X}
    {aY bY aY' bY' : Y ⊗ T ⟶ T ⊗ Y} {v : T ⊗ T ⟶ T ⊗ T}
    (hX : dblCross aX bX ≫ v ▷ X = X ◁ v ≫ dblCross aX' bX')
    (hY : dblCross aY bY ≫ v ▷ Y = Y ◁ v ≫ dblCross aY' bY') :
    dblCross (crossPair aX aY) (crossPair bX bY) ≫ v ▷ (X ⊗ Y) =
      (X ⊗ Y) ◁ v ≫ dblCross (crossPair aX' aY') (crossPair bX' bY') := by
  rw [dblCross_crossPair, dblCross_crossPair, crossPair_whiskerRight, hX, crossPair_mid, hY,
    whiskerLeft_crossPair]

variable [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C]
  [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}

namespace SpecialOrbifoldDatum

variable {D : SpecialOrbifoldDatum k θ}

/-- The weighted vertex is linear for the left action. -/
theorem vertex_left :
    actFirstLeft D.bimodule.actLeft D.T ≫ D.vertex =
      D.A ◁ D.vertex ≫ actFirstLeft D.bimodule.actLeft D.T := by
  simp only [vertex, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [actFirstLeft_natural_fst (D.actLeft_sheetWeight 0), ← reassoc_of% D.alpha_left,
    reassoc_of% actFirstLeft_natural_fst (D.actLeft_sheetWeight 1) D.T]

namespace CrossingObject

variable (X Y : D.CrossingObject)

/-- The slide onto the first sheet, on two strands. -/
theorem sigma_dblCross_fst :
    dblCross (X.sigma 0) (β_ D.T X.X).inv ≫ D.vertex ▷ X.X =
      X.X ◁ D.vertex ≫ dblCross (X.sigma 0) (X.sigma 0) := by
  rw [← cancel_mono (α_ D.T D.T X.X).hom]
  simpa [dblCross] using X.sigma_slide_fst

/-- The slide between the sheets, on two strands. -/
theorem sigma_dblCross_snd :
    dblCross (X.sigma 1) (X.sigma 0) ≫ D.vertex ▷ X.X =
      X.X ◁ D.vertex ≫ dblCross (X.sigma 0) (X.sigma 1) := by
  rw [← cancel_mono (α_ D.T D.T X.X).hom]
  simpa [dblCross] using X.sigma_slide_snd

/-- The slide onto the second sheet, on two strands. -/
theorem sigma_dblCross_third :
    dblCross (X.sigma 1) (X.sigma 1) ≫ D.vertex ▷ X.X =
      X.X ◁ D.vertex ≫ dblCross (X.sigma 1) (β_ X.X D.T).hom := by
  rw [← cancel_mono (α_ D.T D.T X.X).hom]
  simpa [dblCross] using X.sigma_slide_third

/-- The crossing of `X` onto the second and of `Y` onto the first sheet. -/
abbrev mixedPair : (X.X ⊗ Y.X) ⊗ D.T ⟶ D.T ⊗ (X.X ⊗ Y.X) :=
  crossPair (X.sigma 1) (Y.sigma 0)

/-- The crossing back of `Y` from the first and of `X` from the second sheet. -/
abbrev mixedPairBar : D.T ⊗ (Y.X ⊗ X.X) ⟶ (Y.X ⊗ X.X) ⊗ D.T :=
  crossPairBar (Y.sigmaBar 0) (X.sigmaBar 1)

/-- The crossing of `Y` onto the first and of `X` onto the second sheet. -/
abbrev mixedPairSwap : (Y.X ⊗ X.X) ⊗ D.T ⟶ D.T ⊗ (Y.X ⊗ X.X) :=
  crossPair (Y.sigma 0) (X.sigma 1)

/-- The double crossing of two objects: across `T` onto different sheets, braided, and back. -/
def doubleCrossing : (X.X ⊗ Y.X) ⊗ D.T ⟶ (Y.X ⊗ X.X) ⊗ D.T :=
  mixedPair X Y ≫ D.T ◁ (β_ X.X Y.X).hom ≫ mixedPairBar X Y

/-- The double crossing absorbs the contraction beside `T` below. -/
@[reassoc]
theorem below_doubleCrossing :
    contraction (actSecondRight Y.bimodule.actRight X.X) D.bimodule.actLeft ≫
      doubleCrossing X Y = doubleCrossing X Y := by
  rw [doubleCrossing, reassoc_of% contraction_crossPair (Y.below_sigma 0)]

/-- The double crossing is balanced beside `T`. -/
theorem doubleCrossing_isBalanced :
    IsBalancedPairing (actSecondRight Y.bimodule.actRight X.X) D.bimodule.actLeft
      (doubleCrossing X Y) := by
  have h := (contraction_isBalanced (pairBimodule X.bimodule Y.bimodule).actRight_mul
    D.bimodule.mul_actLeft).comp (doubleCrossing X Y)
  rwa [show contraction (pairBimodule X.bimodule Y.bimodule).actRight D.bimodule.actLeft ≫
    doubleCrossing X Y = doubleCrossing X Y from below_doubleCrossing X Y] at h

/-- The double crossing absorbs the contraction between the objects below. -/
@[reassoc]
theorem contraction_doubleCrossing :
    contraction X.bimodule.actRight Y.bimodule.actLeft ▷ D.T ≫ doubleCrossing X Y =
      doubleCrossing X Y := by
  rw [doubleCrossing, reassoc_of% contraction_whiskerRight_crossPair (X.below_sigma 1)
    (Y.isCrossing_sigma 0).left]

/-- The double crossing absorbs the contraction between the objects above. -/
@[reassoc]
theorem doubleCrossing_contraction :
    doubleCrossing X Y ≫ contraction Y.bimodule.actRight X.bimodule.actLeft ▷ D.T =
      doubleCrossing X Y := by
  simp only [doubleCrossing, mixedPairBar, Category.assoc]
  rw [crossPairBar_contraction_whiskerRight (Y.sigmaBar_below 0) (X.isCrossingBar_sigmaBar 1).left]

/-- The double crossing absorbs the contraction beside `T` above. -/
@[reassoc]
theorem doubleCrossing_below :
    doubleCrossing X Y ≫ (α_ Y.X X.X D.T).hom ≫ Y.X ◁ X.below ≫ (α_ Y.X X.X D.T).inv =
      doubleCrossing X Y := by
  simp only [doubleCrossing, mixedPairBar, crossPairBar, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, X.sigmaBar_below 1]

/-- The two crossings back and forth above `T` fix the braided double crossing. -/
theorem mixedPair_braiding_absorb :
    mixedPair X Y ≫ D.T ◁ (β_ X.X Y.X).hom ≫ mixedPairBar X Y ≫ mixedPairSwap X Y =
      mixedPair X Y ≫ D.T ◁ (β_ X.X Y.X).hom := by
  let R₁ := contraction (actFirstRight true (D.actAt 1) Y.X) X.bimodule.actLeft
  let R₀ := contraction (actFirstRight false (D.actAt 0) X.X) Y.bimodule.actLeft
  have hY : (Y.sigma 0) ▷ X.X ≫ R₁ =
      contraction (actSecondRight (D.actAt 1) Y.X) X.bimodule.actLeft ≫ (Y.sigma 0) ▷ X.X := by
    have h : Y.sigma 0 ▷ D.A ≫ actFirstRight true (D.actAt 1) Y.X =
        actSecondRight (D.actAt 1) Y.X ≫ Y.sigma 0 := (Y.isCrossing_sigma 0).rightOther.symm
    simpa using contraction_natural (g := 𝟙 X.X) (l' := X.bimodule.actLeft) h (by simp)
  have hX : (X.sigma 1) ▷ Y.X ≫ R₀ =
      contraction (actSecondRight (D.actAt 0) X.X) Y.bimodule.actLeft ≫ (X.sigma 1) ▷ Y.X := by
    have h : X.sigma 1 ▷ D.A ≫ actFirstRight false (D.actAt 0) X.X =
        actSecondRight (D.actAt 0) X.X ≫ X.sigma 1 := (X.isCrossing_sigma 1).rightOther.symm
    simpa using contraction_natural (g := 𝟙 Y.X) (l' := Y.bimodule.actLeft) h (by simp)
  have e1 : mixedPairBar X Y ≫ mixedPairSwap X Y =
      (α_ D.T Y.X X.X).inv ≫ Y.above 0 ▷ X.X ≫ R₁ ≫ (α_ D.T Y.X X.X).hom := by
    simp only [mixedPairBar, mixedPairSwap, crossPairBar, crossPair, Category.assoc,
      Iso.inv_hom_id_assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, X.sigmaBar_sigma 1, ← Y.sigmaBar_sigma 0,
      comp_whiskerRight, Category.assoc, reassoc_of% hY, contraction_actSecondRight]
    simp
  have e2 : mixedPair X Y ≫ D.T ◁ (β_ X.X Y.X).hom ≫ (α_ D.T Y.X X.X).inv ≫ Y.above 0 ▷ X.X =
      mixedPair X Y ≫ D.T ◁ (β_ X.X Y.X).hom ≫ (α_ D.T Y.X X.X).inv := by
    have h : R₀ = (α_ D.T X.X Y.X).hom ≫ D.T ◁ (β_ X.X Y.X).hom ≫ (α_ D.T Y.X X.X).inv ≫
        Y.above 0 ▷ X.X ≫ (α_ D.T Y.X X.X).hom ≫ D.T ◁ (β_ X.X Y.X).inv ≫
          (α_ D.T X.X Y.X).inv := contraction_actFirstRight false _ _ _
    have h' : mixedPair X Y ≫ (α_ D.T X.X Y.X).inv ≫ R₀ =
        mixedPair X Y ≫ (α_ D.T X.X Y.X).inv := by
      simp only [mixedPair, crossPair, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id]
      rw [hX, contraction_actSecondRight]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, Y.sigma_above 0]
      simp
    rw [h] at h'
    simp only [Iso.inv_hom_id_assoc] at h'
    rw [← cancel_mono ((α_ D.T Y.X X.X).hom ≫ D.T ◁ (β_ X.X Y.X).inv ≫ (α_ D.T X.X Y.X).inv)]
    simpa using h'
  have e3 : mixedPair X Y ≫ D.T ◁ (β_ X.X Y.X).hom ≫ (α_ D.T Y.X X.X).inv ≫ R₁ =
      mixedPair X Y ≫ D.T ◁ (β_ X.X Y.X).hom ≫ (α_ D.T Y.X X.X).inv := by
    have h : R₁ = (α_ D.T Y.X X.X).hom ≫ D.T ◁ (β_ X.X Y.X).inv ≫ (α_ D.T X.X Y.X).inv ≫
        X.above 1 ▷ Y.X ≫ (α_ D.T X.X Y.X).hom ≫ D.T ◁ (β_ X.X Y.X).hom ≫
          (α_ D.T Y.X X.X).inv := contraction_actFirstRight true _ _ _
    rw [h]
    simp only [mixedPair, crossPair, Category.assoc, Iso.inv_hom_id_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id,
      Category.id_comp, Iso.hom_inv_id_assoc]
    rw [← comp_whiskerRight_assoc, X.sigma_above 1]
  rw [e1, reassoc_of% e2, reassoc_of% e3]
  simp

/-- The double crossing followed by the crossings is the crossings followed by the braiding. -/
theorem doubleCrossing_mixedPairSwap :
    doubleCrossing X Y ≫ mixedPairSwap X Y = mixedPair X Y ≫ D.T ◁ (β_ X.X Y.X).hom := by
  rw [doubleCrossing, Category.assoc, Category.assoc, mixedPair_braiding_absorb]

/-- Above the double crossing a second crossing of the braided pair is one of the pair, braided. -/
theorem doubleCrossing_dblCross {Q Q' : C} (g : (Y.X ⊗ X.X) ⊗ Q ⟶ Q' ⊗ (Y.X ⊗ X.X))
    (g' : (X.X ⊗ Y.X) ⊗ Q ⟶ Q' ⊗ (X.X ⊗ Y.X))
    (hg : g' ≫ Q' ◁ (β_ X.X Y.X).hom = (β_ X.X Y.X).hom ▷ Q ≫ g) :
    doubleCrossing X Y ▷ Q ≫ (α_ (Y.X ⊗ X.X) D.T Q).hom ≫ dblCross (mixedPairSwap X Y) g =
      (α_ (X.X ⊗ Y.X) D.T Q).hom ≫ dblCross (mixedPair X Y) g' ≫
        (D.T ⊗ Q') ◁ (β_ X.X Y.X).hom := by
  calc
    _ = 𝟙 _ ⊗≫ (doubleCrossing X Y ≫ mixedPairSwap X Y) ▷ Q ⊗≫ D.T ◁ g ⊗≫ 𝟙 _ := by
      simp only [dblCross]; monoidal
    _ = 𝟙 _ ⊗≫ mixedPair X Y ▷ Q ⊗≫ D.T ◁ ((β_ X.X Y.X).hom ▷ Q ≫ g) ⊗≫ 𝟙 _ := by
      rw [doubleCrossing_mixedPairSwap]; monoidal
    _ = _ := by rw [← hg]; simp only [dblCross]; monoidal

end CrossingObject

end SpecialOrbifoldDatum

end DefectTQFT
