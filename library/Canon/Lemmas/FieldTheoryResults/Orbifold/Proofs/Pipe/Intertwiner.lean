/-
Crossings of an object over the strands of a pipe that give the bubble braiding.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.BubbleBimodule
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Pipe.LineStrand

/-!
# Intertwiners of mixed crossings

A map between an object and a strand that carries the crossings of the two onto different sheets
into each other gives the bubble braiding.  Such maps compose along strands; for the line label
they are the crossings of the object, for its dual their bends, by the slides past the vertex.

## Main definitions

* `FieldTheoryResults.Orbifold.dualFront`: an object passes the dual line onto the second sheet.

## Main results

* `FieldTheoryResults.Orbifold.comp_bubbleBraiding_of_intertwine`: such a map gives the bubble braiding.
* `FieldTheoryResults.Orbifold.intertwine_front_pair`, `intertwine_back_pair`: the composition.
* `FieldTheoryResults.Orbifold.line_front`, `line_back`, `dualLine_front`, `dualLine_back`: the lines.
-/

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory DefectTQFT
  DefectTQFT.SpecialOrbifoldDatum DefectTQFT.SpecialOrbifoldDatum.CrossingObject

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

section Strands

variable {X S₁ S₂ T : C} {a : X ⊗ T ⟶ T ⊗ X} {s₁ : S₁ ⊗ T ⟶ T ⊗ S₁} {s₂ : S₂ ⊗ T ⟶ T ⊗ S₂}

/-- Intertwiners in front of two strands compose. -/
theorem intertwine_front_pair {g₁ : X ⊗ S₁ ⟶ S₁ ⊗ X} {g₂ : X ⊗ S₂ ⟶ S₂ ⊗ X}
    (h₁ : crossPair a s₁ ≫ T ◁ (β_ X S₁).hom = g₁ ▷ T ≫ crossPair s₁ a)
    (h₂ : crossPair a s₂ ≫ T ◁ (β_ X S₂).hom = g₂ ▷ T ≫ crossPair s₂ a) :
    crossPair a (crossPair s₁ s₂) ≫ T ◁ (β_ X (S₁ ⊗ S₂)).hom =
      crossPairBar g₁ g₂ ▷ T ≫ crossPair (crossPair s₁ s₂) a := by
  calc
    _ = 𝟙 _ ⊗≫ (X ⊗ S₁) ◁ s₂ ⊗≫ (crossPair a s₁ ≫ T ◁ (β_ X S₁).hom) ▷ S₂ ⊗≫
        (T ⊗ S₁) ◁ (β_ X S₂).hom ⊗≫ 𝟙 _ := by
      rw [braiding_tensor_right_hom]; simp only [crossPair]; monoidal
    _ = 𝟙 _ ⊗≫ ((X ⊗ S₁) ◁ s₂ ≫ g₁ ▷ (T ⊗ S₂)) ⊗≫ S₁ ◁ a ▷ S₂ ⊗≫
        (s₁ ▷ (X ⊗ S₂) ≫ (T ⊗ S₁) ◁ (β_ X S₂).hom) ⊗≫ 𝟙 _ := by
      rw [h₁]; simp only [crossPair]; monoidal
    _ = 𝟙 _ ⊗≫ g₁ ▷ (S₂ ⊗ T) ⊗≫ S₁ ◁ (crossPair a s₂ ≫ T ◁ (β_ X S₂).hom) ⊗≫
        s₁ ▷ (S₂ ⊗ X) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, ← whisker_exchange (f := s₁)]; simp only [crossPair]; monoidal
    _ = _ := by rw [h₂]; simp only [crossPair, crossPairBar]; monoidal

/-- Intertwiners behind two strands compose. -/
theorem intertwine_back_pair {g₁ : S₁ ⊗ X ⟶ X ⊗ S₁} {g₂ : S₂ ⊗ X ⟶ X ⊗ S₂}
    (h₁ : crossPair s₁ a ≫ T ◁ (β_ S₁ X).hom = g₁ ▷ T ≫ crossPair a s₁)
    (h₂ : crossPair s₂ a ≫ T ◁ (β_ S₂ X).hom = g₂ ▷ T ≫ crossPair a s₂) :
    crossPair (crossPair s₁ s₂) a ≫ T ◁ (β_ (S₁ ⊗ S₂) X).hom =
      crossPair g₁ g₂ ▷ T ≫ crossPair a (crossPair s₁ s₂) := by
  calc
    _ = 𝟙 _ ⊗≫ (S₁ ⊗ S₂) ◁ a ⊗≫ S₁ ◁ s₂ ▷ X ⊗≫
        (s₁ ▷ (S₂ ⊗ X) ≫ (T ⊗ S₁) ◁ (β_ S₂ X).hom) ⊗≫ T ◁ (β_ S₁ X).hom ▷ S₂ ⊗≫ 𝟙 _ := by
      rw [braiding_tensor_left_hom]; simp only [crossPair]; monoidal
    _ = 𝟙 _ ⊗≫ S₁ ◁ (crossPair s₂ a ≫ T ◁ (β_ S₂ X).hom) ⊗≫ s₁ ▷ (X ⊗ S₂) ⊗≫
        T ◁ (β_ S₁ X).hom ▷ S₂ ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; simp only [crossPair]; monoidal
    _ = 𝟙 _ ⊗≫ S₁ ◁ g₂ ▷ T ⊗≫ (S₁ ⊗ X) ◁ s₂ ⊗≫
        (crossPair s₁ a ≫ T ◁ (β_ S₁ X).hom) ▷ S₂ ⊗≫ 𝟙 _ := by
      rw [h₂]; simp only [crossPair]; monoidal
    _ = 𝟙 _ ⊗≫ S₁ ◁ g₂ ▷ T ⊗≫ ((S₁ ⊗ X) ◁ s₂ ≫ g₁ ▷ (T ⊗ S₂)) ⊗≫
        X ◁ s₁ ▷ S₂ ⊗≫ a ▷ (S₁ ⊗ S₂) ⊗≫ 𝟙 _ := by
      rw [h₁]; simp only [crossPair]; monoidal
    _ = _ := by rw [whisker_exchange]; simp only [crossPair]; monoidal

variable [RightRigidCategory C]

omit [BraidedCategory C] in
/-- A slide past a map of two lines, with the strand turned round. -/
theorem transpose_slide {S : C} {b : X ⊗ S ⟶ S ⊗ X} {v : S ⊗ S ⟶ S ⊗ S} {c : X ⊗ S ⟶ S ⊗ X}
    (h : dblCross c b ≫ v ▷ X = X ◁ v ≫ dblCross c c) :
    transpose S (Sᘁ : C) c ▷ S ≫ crossPair c (transpose S (Sᘁ : C) v) =
      crossPair (transpose S (Sᘁ : C) v) c ≫ S ◁ transpose S (Sᘁ : C) b := by
  have e : crossPair c v ≫ S ◁ c = c ▷ S ≫ crossPair v b := by
    have h' := congrArg (fun f => (α_ X S S).hom ≫ f ≫ (α_ S S X).hom) h
    simp only [dblCross, crossPair, Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id,
      Category.comp_id] at h' ⊢
    exact h'.symm
  have e' := congrArg (transpose S (Sᘁ : C)) e
  rw [transpose_whiskerLeft, transpose_whiskerRight, transpose_crossPair, transpose_crossPair]
    at e'
  calc
    _ = 𝟙 _ ⊗≫ (crossPairBar (transpose S (Sᘁ : C) c) (transpose S (Sᘁ : C) v) ≫
        c ▷ (Sᘁ : C)) ⊗≫ 𝟙 _ := by simp only [crossPair, crossPairBar]; monoidal
    _ = _ := by rw [e']; simp only [crossPair, crossPairBar]; monoidal

end Strands

variable [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}
  (X Y : D.CrossingObject)

/-- The weight of the middle with the line reversed and then its inverse. -/
theorem reversedWeight_comp_inv :
    reversedWeight D X.bimodule ≫ reversedWeightInv D X.bimodule = 𝟙 X.X := by
  have ha := D.isCentralEnd_psi.comp D.isCentralEnd_psi
  have hb := D.isCentralEnd_psi_inv.comp D.isCentralEnd_psi_inv
  simp only [reversedWeight, reversedWeightInv, Category.assoc]
  rw [← reassoc_of% actLeftBy_naturality
      (actRightBy_actLeft X.bimodule.actLeft_actRight (D.psi.hom ≫ D.psi.hom)),
    reassoc_of% actLeftBy_comp X.bimodule.mul_actLeft _ ha.mul_right,
    actRightBy_comp X.bimodule.actRight_mul _ hb.mul_left]
  simp [actLeftBy_id X.bimodule.one_actLeft, actRightBy_id X.bimodule.actRight_one]

/-- A map that carries the two mixed crossings into each other is the bubble braiding. -/
theorem comp_bubbleBraiding_of_intertwine {M : C} {f : M ⟶ X.X ⊗ Y.X} {F : M ⟶ Y.X ⊗ X.X}
    (h : f ▷ D.T ≫ mixedPair X Y ≫ D.T ◁ (β_ X.X Y.X).hom = F ▷ D.T ≫ mixedPairSwap X Y) :
    f ≫ bubbleBraiding X Y = F ≫ contraction Y.bimodule.actRight X.bimodule.actLeft := by
  have hb : D.average ((α_ Y.X X.X D.T).hom ≫ Y.X ◁ X.below ≫ (α_ Y.X X.X D.T).inv) = 𝟙 _ := by
    have e := contraction_actSecondRight X.bimodule.actRight Y.X D.bimodule.actLeft
    rw [← e]
    exact D.average_contraction (pairBimodule Y.bimodule X.bimodule).actRight_one
  have hd : f ▷ D.T ≫ doubleCrossing X Y = F ▷ D.T ≫ ((α_ Y.X X.X D.T).hom ≫ Y.X ◁ X.below ≫
      (α_ Y.X X.X D.T).inv) ≫ contraction Y.bimodule.actRight X.bimodule.actLeft ▷ D.T := by
    rw [doubleCrossing, reassoc_of% h, mixedPairSwap_mixedPairBar]
    simp
  rw [← average_doubleCrossing, ← D.average_whiskerRight_comp, hd, D.average_whiskerRight_comp,
    D.average_comp_whiskerRight, hb, Category.id_comp]

/-- In front of the line label the intertwiner is the crossing onto the second sheet. -/
theorem line_front : crossPair (X.sigma 1) D.vertex ≫ D.T ◁ (β_ X.X D.T).hom =
    X.sigma 1 ▷ D.T ≫ crossPair D.vertex (X.sigma 1) := by
  have h := congrArg (fun f => (α_ X.X D.T D.T).hom ≫ f ≫ (α_ D.T D.T X.X).hom)
    X.sigma_dblCross_third
  simp only [dblCross, crossPair, Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id,
    Category.comp_id] at h ⊢
  exact h.symm

/-- The slide onto the second sheet in the form that names the sheet. -/
theorem slide_second : dblCross (X.sigma 1) (X.sigma 1) ≫ vertexAt D 1 ▷ X.X =
    X.X ◁ vertexAt D 1 ≫
      dblCross (X.sigma 1) (crossLeftwards (decide ((1 : Fin 2) = 0)) D.T X.X).hom := by
  simpa [crossLeftwards, vertexAt] using X.sigma_dblCross_third

/-- The slide onto the first sheet in the form that names the sheet. -/
theorem slide_first : dblCross (X.sigma 0) (X.sigma 0) ≫ vertexAt D 0 ▷ X.X =
    X.X ◁ vertexAt D 0 ≫
      dblCross (X.sigma 0) (crossLeftwards (decide ((0 : Fin 2) = 0)) D.T X.X).hom :=
  slide_of_slideBar (X.isCrossing_sigma 0)
    (by simpa [crossLeftwards, vertexAt] using X.sigma_dblCross_fst)

/-- Behind the line label the intertwiner is the crossing back from the first sheet. -/
theorem line_back : crossPair D.vertexBar (X.sigma 0) ≫ D.T ◁ (β_ D.T X.X).hom =
    X.sigmaBar 0 ▷ D.T ≫ crossPair (X.sigma 0) D.vertexBar := by
  have hs : dblCross (X.sigma 0) (X.sigma 0) ≫ D.vertexBar ▷ X.X =
      X.X ◁ D.vertexBar ≫ dblCross (X.sigma 0) (β_ D.T X.X).inv := by
    simpa [crossLeftwards, vertexAt] using slide_first X
  have h := congrArg (fun f => (α_ X.X D.T D.T).hom ≫ f ≫ (α_ D.T D.T X.X).hom) hs
  have e : crossPair (X.sigma 0) D.vertexBar ≫ D.T ◁ (β_ D.T X.X).inv =
      X.sigma 0 ▷ D.T ≫ crossPair D.vertexBar (X.sigma 0) := by
    simp only [dblCross, crossPair, Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id,
      Category.comp_id] at h ⊢
    exact h.symm
  have hc : X.above 0 ▷ D.T ≫ crossPair D.vertexBar (X.sigma 0) =
      crossPair D.vertexBar (X.sigma 0) :=
    contraction_whiskerRight_crossPair (by simpa [vertexAt] using contraction_vertexAt D 0)
      (X.isCrossing_sigma 0).left
  rw [← cancel_mono (D.T ◁ (β_ D.T X.X).inv), Category.assoc, Category.assoc, e,
    ← comp_whiskerRight_assoc, X.sigmaBar_sigma, hc, ← MonoidalCategory.whiskerLeft_comp,
    Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id, Category.comp_id]

/-- Behind the dual line label the intertwiner is the bent crossing onto the first sheet. -/
theorem dualLine_back :
    crossPair (transpose D.T (D.Tᘁ : C) D.vertex) (X.sigma 0) ≫
        D.T ◁ (β_ (D.Tᘁ : C) X.X).hom =
      D.bendCrossing (X.sigma 0) ▷ D.T ≫
        crossPair (X.sigma 0) (transpose D.T (D.Tᘁ : C) D.vertex) := by
  rw [← transpose_braiding_inv (X := D.T) (S := (D.Tᘁ : C))]
  exact (transpose_slide X.sigma_dblCross_fst).symm

/-- The bent crossing absorbs the contraction above it. -/
theorem bendCrossing_sigma_contraction (i : Fin 2)
    (hS : dblCross (X.sigma i) (X.sigma i) ≫ vertexAt D i ▷ X.X = X.X ◁ vertexAt D i ≫
      dblCross (X.sigma i) (crossLeftwards (decide (i = 0)) D.T X.X).hom) :
    D.bendCrossing (X.sigma i) ≫ contraction X.bimodule.actRight (dualActRight θ (D.actAt i)) =
      D.bendCrossing (X.sigma i) := by
  let u := reversedWeight D X.bimodule
  let v := reversedWeightInv D X.bimodule
  have h := X.isCrossing_sigma i
  have h' := X.isCrossingBar_sigmaBar i
  have hS' := slideBar_of_slide h hS
  have uv : u ≫ v = 𝟙 X.X := reversedWeight_comp_inv X
  have e₁ : D.bendCrossingBar (X.sigmaBar i) ≫ (D.Tᘁ : C) ◁ v ≫ D.bendCrossing (X.sigma i) =
      v ▷ (D.Tᘁ : C) ≫ contraction X.bimodule.actRight (dualActRight θ (D.actAt i)) :=
    bendBar_bend h h' (X.sigma_sigmaBar i) (X.sigmaBar_sigma i) hS hS'
  have e₂ : D.bendCrossing (X.sigma i) ≫ u ▷ (D.Tᘁ : C) ≫ D.bendCrossingBar (X.sigmaBar i) =
      contraction (dualActLeft D.bimodule.actLeft) X.bimodule.actLeft ≫ (D.Tᘁ : C) ◁ u :=
    bend_bendBar h h' (X.sigma_sigmaBar i) (X.sigmaBar_sigma i) hS hS'
  have hc : contraction (dualActLeft D.bimodule.actLeft) X.bimodule.actLeft ≫
      D.bendCrossing (X.sigma i) = D.bendCrossing (X.sigma i) :=
    contraction_comp D.comul_mul (dualActLeft_one D.bimodule.one_actLeft)
      (dualActLeft_mul D.bimodule.mul_actLeft) (D.bendCrossing_isBalanced h.left)
  calc
    _ = D.bendCrossing (X.sigma i) ≫ (u ≫ v) ▷ (D.Tᘁ : C) ≫
        contraction X.bimodule.actRight (dualActRight θ (D.actAt i)) := by simp [uv]
    _ = D.bendCrossing (X.sigma i) ≫ u ▷ (D.Tᘁ : C) ≫ D.bendCrossingBar (X.sigmaBar i) ≫
        (D.Tᘁ : C) ◁ v ≫ D.bendCrossing (X.sigma i) := by
      rw [e₁, comp_whiskerRight_assoc]
    _ = _ := by
      rw [reassoc_of% e₂, ← MonoidalCategory.whiskerLeft_comp_assoc, uv,
        MonoidalCategory.whiskerLeft_id, Category.id_comp, hc]

/-- An object passes the dual line label in front: the crossing back, bent, with weights. -/
def dualFront : X.X ⊗ (D.Tᘁ : C) ⟶ (D.Tᘁ : C) ⊗ X.X :=
  contraction X.bimodule.actRight (dualActRight θ (D.actAt 1)) ≫
    reversedWeight D X.bimodule ▷ (D.Tᘁ : C) ≫ D.bendCrossingBar (X.sigmaBar 1) ≫
      (D.Tᘁ : C) ◁ reversedWeightInv D X.bimodule

/-- The passage in front of the dual line label absorbs the contraction below it. -/
theorem contraction_dualFront :
    contraction X.bimodule.actRight (dualActRight θ (D.actAt 1)) ≫ dualFront X = dualFront X := by
  have hc : contraction X.bimodule.actRight (dualActRight θ (D.actAt 1)) ≫
      contraction X.bimodule.actRight (dualActRight θ (D.actAt 1)) =
      contraction X.bimodule.actRight (dualActRight θ (D.actAt 1)) :=
    contraction_comp D.comul_mul X.bimodule.actRight_one X.bimodule.actRight_mul
      (contraction_balanced X.bimodule.actRight_mul
        (dualActRight_mul D.isRibbon (D.actAt_mul 1)))
  rw [dualFront, reassoc_of% hc]

/-- In front of the dual line label the intertwiner undoes the bent crossing. -/
theorem dualLine_front :
    crossPair (X.sigma 1) (transpose D.T (D.Tᘁ : C) D.vertexBar) ≫
        D.T ◁ (β_ X.X (D.Tᘁ : C)).hom =
      dualFront X ▷ D.T ≫ crossPair (transpose D.T (D.Tᘁ : C) D.vertexBar) (X.sigma 1) := by
  let u := reversedWeight D X.bimodule
  let v := reversedWeightInv D X.bimodule
  have hS' : dblCross (X.sigma 1) (β_ X.X D.T).hom ≫ D.vertexBar ▷ X.X =
      X.X ◁ D.vertexBar ≫ dblCross (X.sigma 1) (X.sigma 1) := by
    simpa [crossLeftwards, vertexAt] using
      slideBar_of_slide (X.isCrossing_sigma 1) (slide_second X)
  have e₁ : D.bendCrossingBar (X.sigmaBar 1) ≫ (D.Tᘁ : C) ◁ v ≫ D.bendCrossing (X.sigma 1) =
      v ▷ (D.Tᘁ : C) ≫ contraction X.bimodule.actRight (dualActRight θ (D.actAt 1)) :=
    bendBar_bend (X.isCrossing_sigma 1) (X.isCrossingBar_sigmaBar 1) (X.sigma_sigmaBar 1)
      (X.sigmaBar_sigma 1) (slide_second X) (slideBar_of_slide (X.isCrossing_sigma 1)
        (slide_second X))
  have e : dualFront X ≫ D.bendCrossing (X.sigma 1) =
      contraction X.bimodule.actRight (dualActRight θ (D.actAt 1)) := by
    have hc : contraction X.bimodule.actRight (dualActRight θ (D.actAt 1)) ≫
        contraction X.bimodule.actRight (dualActRight θ (D.actAt 1)) =
        contraction X.bimodule.actRight (dualActRight θ (D.actAt 1)) :=
      contraction_comp D.comul_mul X.bimodule.actRight_one X.bimodule.actRight_mul
        (contraction_balanced X.bimodule.actRight_mul
          (dualActRight_mul D.isRibbon (D.actAt_mul 1)))
    simp only [dualFront, Category.assoc]
    rw [e₁, ← comp_whiskerRight_assoc, reversedWeight_comp_inv, id_whiskerRight,
      Category.id_comp, hc]
  have hl : contraction X.bimodule.actRight (dualActRight θ (D.actAt 1)) ▷ D.T ≫
      crossPair (X.sigma 1) (transpose D.T (D.Tᘁ : C) D.vertexBar) =
      crossPair (X.sigma 1) (transpose D.T (D.Tᘁ : C) D.vertexBar) :=
    contraction_whiskerRight_crossPair (X.below_sigma 1)
      (by simpa [vertexAt, dualBimodule, sheetBimodule] using (isCrossing_dualLine D 1).left)
  have h := transpose_slide hS'
  rw [transpose_braiding] at h
  rw [← cancel_mono (D.T ◁ (β_ X.X (D.Tᘁ : C)).inv), Category.assoc, Category.assoc, ← h,
    ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id,
    Category.comp_id]
  change _ = dualFront X ▷ D.T ≫ D.bendCrossing (X.sigma 1) ▷ D.T ≫ _
  rw [← comp_whiskerRight_assoc, e, hl]

end FieldTheoryResults.Orbifold

end
