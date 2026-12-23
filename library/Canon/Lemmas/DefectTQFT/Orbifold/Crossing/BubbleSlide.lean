/-
The bubble braiding commutes with the crossings of the pairs.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.BubbleBimodule
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.Pair

/-!
# The bubble braiding passes the crossings

Sliding the two objects past the vertex moves the double crossing through a crossing of the
pair; the average of the line in between then cancels the vertex.

* `DefectTQFT.SpecialOrbifoldDatum.CrossingObject.bubbleBraiding_sigma`: the weighted crossings
  of the pairs are intertwined by the bubble braiding.
* `CrossingObject.bubbleBraiding_pairTau`: so are the crossings of the pairs.
-/

universe w v u

noncomputable section

namespace DefectTQFT

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}

namespace SpecialOrbifoldDatum

variable {D : SpecialOrbifoldDatum k θ}

/-- A contraction above a crossing onto the sheet `i` is the contraction at that sheet below. -/
theorem whiskerRight_contraction_below {M W : C} {i : Fin 2} {r : W ⊗ D.A ⟶ W}
    {f : M ⊗ D.T ⟶ D.T ⊗ W}
    (hf : f ▷ D.A ≫ actSecondRight r D.T = actSecondRight (D.actAt i) M ≫ f) :
    f ▷ D.T ≫ (α_ D.T W D.T).hom ≫ D.T ◁ contraction r D.bimodule.actLeft =
      (α_ M D.T D.T).hom ≫ M ◁ contraction (D.actAt i) D.bimodule.actLeft ≫
        (α_ M D.T D.T).inv ≫ f ▷ D.T ≫ (α_ D.T W D.T).hom := by
  have h := contraction_natural (g := 𝟙 D.T) (l := D.bimodule.actLeft) (l' := D.bimodule.actLeft)
    hf (by simp)
  simp only [tensorHom_id, contraction_actSecondRight, Category.assoc] at h
  rw [← cancel_mono (α_ D.T W D.T).inv]
  simpa using h

/-- Crossings of two lines absorb the contraction between the lines above them. -/
theorem dblCross_contraction_above {W : C} {i : Fin 2} {l : D.A ⊗ W ⟶ W}
    {a b : W ⊗ D.T ⟶ D.T ⊗ W} (ha : a ≫ contraction (D.actAt i) l = a)
    (hb : actFirstLeft l D.T ≫ b = D.A ◁ b ≫ actFirstLeft D.bimodule.actLeft W) :
    dblCross a b ≫ contraction (D.actAt i) D.bimodule.actLeft ▷ W = dblCross a b := by
  have h := contraction_natural (f := 𝟙 D.T) (r := D.actAt i) (r' := D.actAt i) (by simp) hb.symm
  simp only [id_tensorHom, contraction_actFirstLeft, Category.assoc] at h
  simp only [dblCross, Category.assoc]
  rw [← cancel_mono (α_ D.T D.T W).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [h, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, ha]

/-- Maps that agree beside the contraction at a sheet are equal. -/
theorem eq_of_contraction_whiskerRight {M N : C} (i : Fin 2) {f g : M ⊗ D.T ⟶ N}
    (h : (α_ M D.T D.T).hom ≫ M ◁ contraction (D.actAt i) D.bimodule.actLeft ≫
        (α_ M D.T D.T).inv ≫ f ▷ D.T =
      (α_ M D.T D.T).hom ≫ M ◁ contraction (D.actAt i) D.bimodule.actLeft ≫
        (α_ M D.T D.T).inv ≫ g ▷ D.T) : f = g := by
  let K := (α_ M D.T D.T).hom ≫ M ◁ contraction (D.actAt i) D.bimodule.actLeft ≫
    (α_ M D.T D.T).inv
  have hK : D.average K = 𝟙 _ := by
    have e : M ◁ D.average (contraction (D.actAt i) D.bimodule.actLeft) = D.average K := by
      rw [average, average, MonoidalLinear.whiskerLeft_smul, ← loop_whiskerLeft]
      congr 2
      simp only [K, MonoidalCategory.whiskerLeft_comp, Category.assoc]
      rw [associator_inv_naturality_right]
    rw [← e, D.average_contraction (D.actAt_one i), MonoidalCategory.whiskerLeft_id]
  have e := congrArg D.average (show K ≫ f ▷ D.T = K ≫ g ▷ D.T by simpa [K] using h)
  rwa [D.average_comp_whiskerRight, D.average_comp_whiskerRight, hK, Category.id_comp,
    Category.id_comp] at e

namespace CrossingObject

variable (X Y : D.CrossingObject) (i : Fin 2)

/-- The weighted crossing of a pair. -/
abbrev pairSigma : (X.X ⊗ Y.X) ⊗ D.T ⟶ D.T ⊗ (X.X ⊗ Y.X) :=
  crossPair (X.sigma i) (Y.sigma i)

/-- The bubble braiding beside `T` passes the contraction onto `T`. -/
theorem bubbleBraiding_whiskerRight_below :
    bubbleBraiding X Y ▷ D.T ≫
      contraction (actSecondRight X.bimodule.actRight Y.X) D.bimodule.actLeft =
      doubleCrossing X Y := by
  have h := contraction_natural (g := 𝟙 D.T) (l := D.bimodule.actLeft) (l' := D.bimodule.actLeft)
    (bubbleBraiding_right X Y) (by simp)
  simp only [tensorHom_id] at h
  rw [h, ← average_doubleCrossing, contraction_average_doubleCrossing]

/-- Above two crossings of the pair the double crossing is the braiding. -/
theorem doubleCrossing_pairSigma :
    doubleCrossing X Y ▷ D.T ≫ (α_ (Y.X ⊗ X.X) D.T D.T).hom ≫
        dblCross (pairSigma Y X i) (mixedPairSwap X Y) =
      (α_ (X.X ⊗ Y.X) D.T D.T).hom ≫ dblCross (pairSigma X Y i) (mixedPair X Y) ≫
        (D.T ⊗ D.T) ◁ (β_ X.X Y.X).hom := by
  let h := doubleCrossing X Y
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · let g := crossPair (β_ D.T Y.X).inv (X.sigma 0)
    let g' := crossPair (X.sigma 0) (β_ D.T Y.X).inv
    have hW : dblCross (mixedPairSwap X Y) g ≫ D.vertex ▷ (Y.X ⊗ X.X) =
        (Y.X ⊗ X.X) ◁ D.vertex ≫ dblCross (pairSigma Y X 0) (mixedPairSwap X Y) :=
      dblCross_crossPair_slide Y.sigma_dblCross_fst X.sigma_dblCross_snd
    have hW' : dblCross (mixedPair X Y) g' ≫ D.vertex ▷ (X.X ⊗ Y.X) =
        (X.X ⊗ Y.X) ◁ D.vertex ≫ dblCross (pairSigma X Y 0) (mixedPair X Y) :=
      dblCross_crossPair_slide X.sigma_dblCross_snd Y.sigma_dblCross_fst
    let F₁ := (α_ (X.X ⊗ Y.X) D.T D.T).inv ≫ h ▷ D.T ≫ (α_ (Y.X ⊗ X.X) D.T D.T).hom ≫
      dblCross (pairSigma Y X 0) (mixedPairSwap X Y)
    let F₂ := dblCross (pairSigma X Y 0) (mixedPair X Y) ≫ (D.T ⊗ D.T) ◁ (β_ X.X Y.X).hom
    have hV : (X.X ⊗ Y.X) ◁ D.vertex ≫ F₁ = (X.X ⊗ Y.X) ◁ D.vertex ≫ F₂ := by
      rw [← cancel_epi (α_ (X.X ⊗ Y.X) D.T D.T).hom]
      simp only [F₁, F₂, h]
      rw [← reassoc_of% doubleCrossing_vertex, ← hW,
        reassoc_of% doubleCrossing_dblCross X Y g g' (crossPair_braiding_under _),
        whisker_exchange, reassoc_of% hW']
    have hC : (X.X ⊗ Y.X) ◁ contraction (D.actAt 0) D.bimodule.actLeft ≫ F₁ = F₁ ∧
        (X.X ⊗ Y.X) ◁ contraction (D.actAt 0) D.bimodule.actLeft ≫ F₂ = F₂ := by
      have hb : (h ≫ pairSigma Y X 0) ▷ D.A ≫
          actSecondRight (actSecondRight X.bimodule.actRight Y.X) D.T =
          actSecondRight (D.actAt 0) (X.X ⊗ Y.X) ≫ h ≫ pairSigma Y X 0 := by
        rw [comp_whiskerRight, Category.assoc, ← crossPair_right (X.isCrossing_sigma 0).right,
          ← Category.assoc, doubleCrossing_actAt, Category.assoc]
      have ha : pairSigma X Y 0 ▷ D.A ≫
          actSecondRight (actSecondRight Y.bimodule.actRight X.X) D.T =
          actSecondRight (D.actAt 0) (X.X ⊗ Y.X) ≫ pairSigma X Y 0 :=
        (crossPair_right (Y.isCrossing_sigma 0).right).symm
      have eb := whiskerRight_contraction_below hb
      have ea := whiskerRight_contraction_below ha
      constructor
      · rw [← cancel_epi (α_ (X.X ⊗ Y.X) D.T D.T).hom]
        simp only [F₁, dblCross, Iso.hom_inv_id_assoc]
        rw [← comp_whiskerRight_assoc, ← reassoc_of% eb,
          ← MonoidalCategory.whiskerLeft_comp_assoc, contraction_crossPair (X.below_sigma 1)]
      · rw [← cancel_epi (α_ (X.X ⊗ Y.X) D.T D.T).hom]
        simp only [F₂, dblCross, Category.assoc, Iso.hom_inv_id_assoc]
        rw [← reassoc_of% ea, ← MonoidalCategory.whiskerLeft_comp_assoc,
          contraction_crossPair (Y.below_sigma 0)]
    have e := congrArg ((X.X ⊗ Y.X) ◁ D.vertexBar ≫ ·) hV
    simp only [← MonoidalCategory.whiskerLeft_comp_assoc, D.vertexBar_vertex] at e
    rw [hC.1, hC.2] at e
    rw [← cancel_epi (α_ (X.X ⊗ Y.X) D.T D.T).inv]
    simpa [F₁, F₂, h] using e
  · let g := crossPair (Y.sigma 1) (β_ X.X D.T).hom
    let g' := crossPair (β_ X.X D.T).hom (Y.sigma 1)
    have hW : dblCross (pairSigma Y X 1) (mixedPairSwap X Y) ≫ D.vertex ▷ (Y.X ⊗ X.X) =
        (Y.X ⊗ X.X) ◁ D.vertex ≫ dblCross (mixedPairSwap X Y) g :=
      dblCross_crossPair_slide Y.sigma_dblCross_snd X.sigma_dblCross_third
    have hW' : dblCross (pairSigma X Y 1) (mixedPair X Y) ≫ D.vertex ▷ (X.X ⊗ Y.X) =
        (X.X ⊗ Y.X) ◁ D.vertex ≫ dblCross (mixedPair X Y) g' :=
      dblCross_crossPair_slide X.sigma_dblCross_third Y.sigma_dblCross_snd
    have hV : (doubleCrossing X Y ▷ D.T ≫ (α_ (Y.X ⊗ X.X) D.T D.T).hom ≫
          dblCross (pairSigma Y X 1) (mixedPairSwap X Y)) ≫ D.vertex ▷ (Y.X ⊗ X.X) =
        ((α_ (X.X ⊗ Y.X) D.T D.T).hom ≫ dblCross (pairSigma X Y 1) (mixedPair X Y) ≫
          (D.T ⊗ D.T) ◁ (β_ X.X Y.X).hom) ≫ D.vertex ▷ (Y.X ⊗ X.X) := by
      simp only [Category.assoc]
      rw [hW, reassoc_of% doubleCrossing_vertex,
        doubleCrossing_dblCross X Y g g' (crossPair_braiding_over _), whisker_exchange,
        reassoc_of% hW', Iso.inv_hom_id_assoc]
    have h₁ : dblCross (pairSigma Y X 1) (mixedPairSwap X Y) ≫
        contraction (D.actAt 1) D.bimodule.actLeft ▷ (Y.X ⊗ X.X) =
        dblCross (pairSigma Y X 1) (mixedPairSwap X Y) :=
      dblCross_contraction_above (crossPair_contraction (Y.sigma_above 1))
        (crossPair_left (Y.isCrossing_sigma 0).left)
    have h₂ : dblCross (pairSigma X Y 1) (mixedPair X Y) ≫
        contraction (D.actAt 1) D.bimodule.actLeft ▷ (X.X ⊗ Y.X) =
        dblCross (pairSigma X Y 1) (mixedPair X Y) :=
      dblCross_contraction_above (crossPair_contraction (X.sigma_above 1))
        (crossPair_left (X.isCrossing_sigma 1).left)
    have e := congrArg (· ≫ D.vertexBar ▷ (Y.X ⊗ X.X)) hV
    simp only [Category.assoc, ← comp_whiskerRight, D.vertex_vertexBar] at e
    rwa [h₁, whisker_exchange, reassoc_of% h₂] at e

/-- The bubble braiding intertwines the weighted crossings of the pairs. -/
theorem bubbleBraiding_sigma :
    bubbleBraiding X Y ▷ D.T ≫ pairSigma Y X i = pairSigma X Y i ≫ D.T ◁ bubbleBraiding X Y := by
  let c := bubbleBraiding X Y
  let f₁ := c ▷ D.T ≫ pairSigma Y X i
  let f₂ := pairSigma X Y i ≫ D.T ◁ c
  let E := contraction Y.bimodule.actRight X.bimodule.actLeft
  have hd : doubleCrossing X Y ≫ pairSigma Y X i = f₁ := by
    rw [← bubbleBraiding_whiskerRight_below, Category.assoc,
      contraction_crossPair (X.below_sigma i)]
  have hK : doubleCrossing X Y ≫ mixedPairSwap X Y = c ▷ D.T ≫ mixedPairSwap X Y := by
    rw [← bubbleBraiding_whiskerRight_below, Category.assoc,
      contraction_crossPair (X.below_sigma 1)]
  have h := doubleCrossing_pairSigma X Y i
  have h' : f₁ ▷ D.T ≫ (α_ _ _ _).hom ≫ D.T ◁ mixedPairSwap X Y =
      f₂ ▷ D.T ≫ (α_ _ _ _).hom ≫ D.T ◁ mixedPairSwap X Y := by
    rw [← cancel_mono (α_ D.T D.T (Y.X ⊗ X.X)).inv]
    calc
      _ = doubleCrossing X Y ▷ D.T ≫ (α_ (Y.X ⊗ X.X) D.T D.T).hom ≫
          dblCross (pairSigma Y X i) (mixedPairSwap X Y) := by
        rw [← hd]; simp [dblCross]
      _ = _ := h
      _ = pairSigma X Y i ▷ D.T ≫ (α_ _ _ _).hom ≫
          D.T ◁ (mixedPair X Y ≫ D.T ◁ (β_ X.X Y.X).hom) ≫ (α_ _ _ _).inv := by
        simp [dblCross]
      _ = _ := by
        rw [← doubleCrossing_mixedPairSwap, hK]
        simp [f₂, c]
  have e₁ : f₁ ≫ D.T ◁ E = f₁ := by
    simp only [f₁, Category.assoc]
    rw [crossPair_whiskerLeft_contraction (Y.isCrossing_sigma i).right (X.sigma_above i)]
  have e₂ : f₂ ≫ D.T ◁ E = f₂ := by
    simp only [f₂, c, E, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
      bubbleBraiding_contraction]
  have r₁ : f₁ ▷ D.A ≫ actSecondRight (actSecondRight X.bimodule.actRight Y.X) D.T =
      actSecondRight (D.actAt i) (X.X ⊗ Y.X) ≫ f₁ := by
    simp only [f₁, comp_whiskerRight, Category.assoc]
    rw [← crossPair_right (X.isCrossing_sigma i).right, ← Category.assoc, ← Category.assoc,
      actSecondRight_natural_fst]
  have r₂ : f₂ ▷ D.A ≫ actSecondRight (actSecondRight X.bimodule.actRight Y.X) D.T =
      actSecondRight (D.actAt i) (X.X ⊗ Y.X) ≫ f₂ := by
    simp only [f₂, c, comp_whiskerRight, Category.assoc]
    rw [actSecondRight_natural_snd (bubbleBraiding_right X Y),
      ← reassoc_of% crossPair_right (Y.isCrossing_sigma i).right]
  refine eq_of_contraction_whiskerRight i ?_
  have e := congrArg (· ≫ D.T ◁ mixedPairBar X Y) h'
  simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp] at e
  rw [mixedPairSwap_mixedPairBar] at e
  have hc := contraction_actSecondRight X.bimodule.actRight Y.X D.bimodule.actLeft
  rw [← reassoc_of% hc] at e
  have hz {f : (X.X ⊗ Y.X) ⊗ D.T ⟶ D.T ⊗ (Y.X ⊗ X.X)} (he : f ≫ D.T ◁ E = f)
      (hr : f ▷ D.A ≫ actSecondRight (actSecondRight X.bimodule.actRight Y.X) D.T =
        actSecondRight (D.actAt i) (X.X ⊗ Y.X) ≫ f) :
      f ▷ D.T ≫ (α_ _ _ _).hom ≫ D.T ◁ (contraction
          (actSecondRight X.bimodule.actRight Y.X) D.bimodule.actLeft ≫ E ▷ D.T) =
        ((α_ _ _ _).hom ≫ (X.X ⊗ Y.X) ◁ contraction (D.actAt i) D.bimodule.actLeft ≫
          (α_ _ _ _).inv ≫ f ▷ D.T) ≫ (α_ D.T (Y.X ⊗ X.X) D.T).hom := by
    rw [MonoidalCategory.whiskerLeft_comp, reassoc_of% whiskerRight_contraction_below hr,
      ← associator_naturality_middle, ← comp_whiskerRight_assoc, he]
    simp
  have e' := hz e₁ r₁
  rw [e, hz e₂ r₂, cancel_mono] at e'
  exact e'.symm

/-- The weighted crossing of a pair is its crossing with one weight on each middle region. -/
theorem weighted_pairTau : D.weighted i (pairTau X Y i) = pairSigma X Y i := by
  have hs : X.X ◁ (D.sheetWeight i).hom ≫ X.tau i =
      X.tau i ≫ D.T ◁ X.rightWeight.hom := (X.isCrossing_tau i).whiskerLeft_actRightBy _
  have hp : X.rightWeight.hom ▷ D.T ≫ X.tau i = X.X ◁ D.leftWeight.hom ≫ X.tau i :=
    X.rightWeight_comp (X.contraction_tau i)
  have hw : X.weightedTau i =
      X.X ◁ (D.sheetWeight i).hom ≫ X.X ◁ D.leftWeight.hom ≫ X.tau i := by
    rw [weightedTau]
    change X.rightWeight.hom ▷ D.T ≫ X.tau i ≫ D.T ◁ X.rightWeight.hom = _
    rw [← hs, ← whisker_exchange_assoc, hp]
  rw [weighted, pairTau_eq, crossPair_whiskerRight, whiskerLeft_crossPair, hw]
  simp only [Category.assoc]
  rw [crossPair_mid]
  simp only [pairSigma, sigma, weighted, Category.assoc]

/-- The bubble braiding intertwines the crossings of the pairs. -/
theorem bubbleBraiding_pairTau :
    bubbleBraiding X Y ▷ D.T ≫ pairTau Y X i = pairTau X Y i ≫ D.T ◁ bubbleBraiding X Y := by
  have h := bubbleBraiding_sigma X Y i
  rw [← weighted_pairTau, ← weighted_pairTau, weighted, weighted] at h
  simp only [Category.assoc] at h
  rw [← whisker_exchange_assoc, ← whisker_exchange] at h
  rw [← cancel_epi (whiskerLeftIso (X.X ⊗ Y.X) D.leftWeight).hom,
    ← cancel_mono (whiskerRightIso (D.sheetWeight i) (Y.X ⊗ X.X)).hom]
  simp only [whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  exact h

end CrossingObject

end SpecialOrbifoldDatum

end DefectTQFT
