/-
The dual object in `C_A`.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.BackSlide
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.DualInverse
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.PairBend

/-!
# The dual of an object of `C_A`

The crossings of `Xᘁ` slide past the vertex because the crossings back of `X` do, so that `Xᘁ`
with the dual actions is an object of `C_A`.

## Main definitions

* `DefectTQFT.SpecialOrbifoldDatum.CrossingObject.dualObject X`.
-/

universe w v u

noncomputable section

namespace DefectTQFT

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Conjugating both crossings back conjugates their pair. -/
theorem crossPair_conj {X T : C} {g g' : X ⟶ X} (h : g' ≫ g = 𝟙 X)
    (a b : T ⊗ X ⟶ X ⊗ T) :
    crossPair (T ◁ g ≫ a ≫ g' ▷ T) (T ◁ g ≫ b ≫ g' ▷ T) =
      (T ⊗ T) ◁ g ≫ crossPair a b ≫ g' ▷ (T ⊗ T) := by
  simp only [crossPair, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  calc
    _ = 𝟙 _ ⊗≫ T ◁ (T ◁ g) ⊗≫ T ◁ b ⊗≫ (T ◁ (g' ≫ g)) ▷ T ⊗≫ a ▷ T ⊗≫
        g' ▷ T ▷ T ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [h]; monoidal

variable [BraidedCategory C]

/-- A crossing over with inverse maps around it. -/
theorem braiding_conj {X T : C} {g g' : X ⟶ X} (h : g ≫ g' = 𝟙 X) :
    T ◁ g ≫ (β_ T X).hom ≫ g' ▷ T = (β_ T X).hom := by
  rw [braiding_naturality_right_assoc, ← comp_whiskerRight, h, id_whiskerRight, Category.comp_id]

/-- A crossing under with inverse maps around it. -/
theorem braiding_inv_conj {X T : C} {g g' : X ⟶ X} (h : g ≫ g' = 𝟙 X) :
    T ◁ g ≫ (β_ X T).inv ≫ g' ▷ T = (β_ X T).inv := by
  rw [braiding_inv_naturality_right_assoc, ← comp_whiskerRight, h, id_whiskerRight,
    Category.comp_id]

variable [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C]
  [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}

namespace SpecialOrbifoldDatum.CrossingObject

variable {D : SpecialOrbifoldDatum k θ} (X : D.CrossingObject) (i : Fin 2)

/-- The weighted crossing back with the weights on the other two regions. -/
def flippedSigmaBar : D.T ⊗ X.X ⟶ X.X ⊗ D.T :=
  D.leftWeight.hom ▷ X.X ≫ X.tauBar i ≫ X.X ◁ (D.sheetWeight i).hom

/-- The weighted crossings differ by a conjugation. -/
theorem flippedSigmaBar_eq :
    X.flippedSigmaBar i = D.T ◁ (X.leftWeight.inv ≫ X.rightWeight.hom) ≫ X.sigmaBar i ≫
      (X.rightWeight.inv ≫ X.leftWeight.hom) ▷ D.T := by
  have h1 : D.leftWeight.hom ▷ X.X ≫ X.tauBar i = X.tauBar i ≫ X.leftWeight.hom ▷ D.T := by
    have e := actLeftBy_naturality (X.tauBar_left i).symm D.psi.hom
    rwa [actLeftBy_actFirstLeft, actLeftBy_actFirstLeft] at e
  have h2 : D.T ◁ X.rightWeight.hom ≫ X.tauBar i =
      X.tauBar i ≫ X.X ◁ (D.sheetWeight i).hom := by
    have e := actRightBy_naturality (X.tauBar_right i).symm D.psi.hom
    rwa [actRightBy_actSecondRight, actRightBy_actSecondRight] at e
  have h3 : (D.sheetWeight i).hom ▷ X.X ≫ X.tauBar i = D.T ◁ X.leftWeight.hom ≫ X.tauBar i :=
    X.actAtBy_tauBar i _
  have h4 : X.tauBar i ≫ X.rightWeight.hom ▷ D.T = X.tauBar i ≫ X.X ◁ D.leftWeight.hom :=
    X.tauBar_actRightBy i D.isCentralEnd_psi
  have hc : X.leftWeight.inv ≫ X.rightWeight.hom = X.rightWeight.hom ≫ X.leftWeight.inv :=
    (X.psi_comm_left _).symm
  rw [flippedSigmaBar, sigmaBar, ← h2, ← whisker_exchange_assoc, h1, ← h4, reassoc_of% h3]
  simp only [Category.assoc]
  conv_rhs => rw [← MonoidalCategory.whiskerLeft_comp_assoc, hc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, ← comp_whiskerRight, Iso.hom_inv_id_assoc]

/-- The weighted crossing of a dual is the transpose of the flipped one. -/
theorem weighted_dualTau :
    D.weighted i (X.dualTau i) = transpose X.X (X.Xᘁ : C) (X.flippedSigmaBar i) := by
  rw [weighted, dualTau, flippedSigmaBar, transpose_whiskerRight, transpose_whiskerLeft]

/-- The conjugations around the weighted crossing back cancel. -/
theorem flip_cancel :
    (X.rightWeight.inv ≫ X.leftWeight.hom) ≫ X.leftWeight.inv ≫ X.rightWeight.hom = 𝟙 X.X := by
  simp

/-- The conjugations cancel the other way round. -/
theorem flip_cancel' :
    (X.leftWeight.inv ≫ X.rightWeight.hom) ≫ X.rightWeight.inv ≫ X.leftWeight.hom = 𝟙 X.X := by
  simp

/-- The flipped crossing back slides onto the first sheet. -/
theorem flippedSigmaBar_slide_fst :
    D.vertex ▷ X.X ≫ crossPair (X.flippedSigmaBar 0) (X.flippedSigmaBar 0) =
      crossPair (X.flippedSigmaBar 0) (β_ D.T X.X).hom ≫ X.X ◁ D.vertex := by
  conv_rhs => rw [← braiding_conj X.flip_cancel']
  rw [flippedSigmaBar_eq, crossPair_conj X.flip_cancel, crossPair_conj X.flip_cancel,
    ← whisker_exchange_assoc, reassoc_of% X.sigmaBar_slide_fst]
  simp only [Category.assoc, whisker_exchange]

/-- The flipped crossing back slides between the sheets. -/
theorem flippedSigmaBar_slide_snd :
    D.vertex ▷ X.X ≫ crossPair (X.flippedSigmaBar 0) (X.flippedSigmaBar 1) =
      crossPair (X.flippedSigmaBar 1) (X.flippedSigmaBar 0) ≫ X.X ◁ D.vertex := by
  rw [flippedSigmaBar_eq, flippedSigmaBar_eq, crossPair_conj X.flip_cancel,
    crossPair_conj X.flip_cancel, ← whisker_exchange_assoc, reassoc_of% X.sigmaBar_slide_snd]
  simp only [Category.assoc, whisker_exchange]

/-- The flipped crossing back slides onto the second sheet. -/
theorem flippedSigmaBar_slide_third :
    D.vertex ▷ X.X ≫ crossPair (X.flippedSigmaBar 1) (β_ X.X D.T).inv =
      crossPair (X.flippedSigmaBar 1) (X.flippedSigmaBar 1) ≫ X.X ◁ D.vertex := by
  conv_lhs => rw [← braiding_inv_conj X.flip_cancel']
  rw [flippedSigmaBar_eq, crossPair_conj X.flip_cancel, crossPair_conj X.flip_cancel,
    ← whisker_exchange_assoc, reassoc_of% X.sigmaBar_slide_third]
  simp only [Category.assoc, whisker_exchange]

/-- A slide of crossings back becomes one of the transposed crossings. -/
theorem transpose_slide {a b a' b' : D.T ⊗ X.X ⟶ X.X ⊗ D.T}
    (h : D.vertex ▷ X.X ≫ crossPair a' b' = crossPair a b ≫ X.X ◁ D.vertex) :
    (α_ (X.Xᘁ : C) D.T D.T).inv ≫ transpose X.X (X.Xᘁ : C) a ▷ D.T ≫
        (α_ D.T (X.Xᘁ : C) D.T).hom ≫ D.T ◁ transpose X.X (X.Xᘁ : C) b ≫
        (α_ D.T D.T (X.Xᘁ : C)).inv ≫ D.vertex ▷ (X.Xᘁ : C) ≫
          (α_ D.T D.T (X.Xᘁ : C)).hom =
      (X.Xᘁ : C) ◁ D.vertex ≫ (α_ (X.Xᘁ : C) D.T D.T).inv ≫
        transpose X.X (X.Xᘁ : C) a' ▷ D.T ≫ (α_ D.T (X.Xᘁ : C) D.T).hom ≫
          D.T ◁ transpose X.X (X.Xᘁ : C) b' := by
  have e := congrArg (transpose X.X (X.Xᘁ : C)) h
  rw [transpose_whiskerRight, transpose_whiskerLeft, transpose_crossPair,
    transpose_crossPair] at e
  rw [← cancel_mono (α_ D.T D.T (X.Xᘁ : C)).inv]
  simpa [crossPairBar] using e.symm

/-- The dual of an object of `C_A`. -/
def dualObject : D.CrossingObject where
  X := (X.Xᘁ : C)
  bimodule := X.dualBimodule
  tau := X.dualTau
  tauBar := X.dualTauBar
  contraction_tau := X.contraction_dualTau
  tau_contraction := X.dualTau_contraction
  contraction_tauBar := X.contraction_dualTauBar
  tauBar_contraction := X.dualTauBar_contraction
  tau_left := X.dualTau_left
  tau_right := X.dualTau_right
  tau_right_other := X.dualTau_right_other
  tauBar_left i := (X.isCrossingBar_dualTauBar i).left
  tauBar_right i := (X.isCrossingBar_dualTauBar i).right
  tauBar_right_other i := (X.isCrossingBar_dualTauBar i).rightOther
  slide_fst := by
    refine (X.isCrossing_dualTau 0).slide_fst_iff.1 ?_
    rw [weighted_dualTau, ← transpose_braiding (X := X.X)]
    exact X.transpose_slide X.flippedSigmaBar_slide_fst
  slide_snd := by
    refine ((X.isCrossing_dualTau 0).slide_snd_iff (X.isCrossing_dualTau 1)).1 ?_
    rw [weighted_dualTau, weighted_dualTau]
    exact X.transpose_slide X.flippedSigmaBar_slide_snd
  slide_third := by
    refine (X.isCrossing_dualTau 1).slide_third_iff.1 ?_
    rw [weighted_dualTau, ← transpose_braiding_inv (X := X.X)]
    exact X.transpose_slide X.flippedSigmaBar_slide_third
  tau_tauBar := X.dualTau_dualTauBar
  tauBar_tau := X.dualTauBar_dualTau
  bend_tau_tauBar := X.bend_dualTau_dualTauBar
  bend_tauBar_tau := X.bend_dualTauBar_dualTau

end SpecialOrbifoldDatum.CrossingObject

end DefectTQFT

end
