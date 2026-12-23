/-
The crossings of a pair of objects of `C_A`.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.WeightedModule
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.PairActions

/-!
# The crossings of a pair

The crossings `pairTau`, `pairTauBar` of two objects of `C_A` absorb the contraction between the
two objects, are balanced multimodule maps and satisfy the slides and the two inverse laws.

## Main results

* `CrossingObject.contraction_whiskerRight_pairTau`, `pairTau_whiskerLeft_contraction`.
* `CrossingObject.pairTau_slide_fst`, `pairTau_slide_snd`, `pairTau_slide_third`.
* `CrossingObject.pairTau_pairTauBar`, `pairTauBar_pairTau`.
-/

universe w v u

noncomputable section

namespace DefectTQFT

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C]
  [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}

namespace SpecialOrbifoldDatum.CrossingObject

variable {D : SpecialOrbifoldDatum k θ} (X Y : D.CrossingObject) (i : Fin 2)

/-- The crossing of a pair absorbs the contraction below it. -/
theorem contraction_whiskerRight_pairTau : (contraction X.bimodule.actRight
    Y.bimodule.actLeft) ▷ D.T ≫ pairTau X Y i = pairTau X Y i := by
  rw [pairTau_eq]
  exact contraction_whiskerRight_crossPair (X.contraction_weightedTau i) (Y.tau_left i)

/-- The crossing of a pair absorbs the contraction above it. -/
theorem pairTau_whiskerLeft_contraction : pairTau X Y i ≫ D.T ◁ (contraction X.bimodule.actRight
    Y.bimodule.actLeft) = pairTau X Y i := by
  rw [pairTau_eq]
  exact crossPair_whiskerLeft_contraction (X.weightedTau_right i) (Y.tau_contraction i)

/-- The crossing back of a pair absorbs the contraction below it. -/
theorem contraction_whiskerLeft_pairTauBar : D.T ◁ (contraction X.bimodule.actRight
    Y.bimodule.actLeft) ≫ pairTauBar X Y i = pairTauBar X Y i := by
  rw [pairTauBar_eq]
  exact contraction_whiskerLeft_crossPairBar (X.weightedTauBar_right i) (Y.contraction_tauBar i)

/-- The crossing back of a pair absorbs the contraction above it. -/
theorem pairTauBar_contraction_whiskerRight : pairTauBar X Y i ≫ (contraction X.bimodule.actRight
    Y.bimodule.actLeft) ▷ D.T = pairTauBar X Y i := by
  rw [pairTauBar_eq]
  exact crossPairBar_contraction_whiskerRight (X.weightedTauBar_contraction i) (Y.tauBar_left i)

/-- The crossing of a pair is balanced below. -/
theorem contraction_pairTau :
    contraction (actSecondRight Y.bimodule.actRight
        X.X) D.bimodule.actLeft ≫ pairTau X Y i = pairTau X Y i := by
  rw [pairTau_eq]
  exact contraction_crossPair (Y.contraction_tau i)

/-- The crossing of a pair is balanced above. -/
theorem pairTau_contraction : pairTau X Y i ≫ contraction (D.actAt i) (actFirstLeft
    X.bimodule.actLeft Y.X) = pairTau X Y i := by
  rw [pairTau_eq]
  exact crossPair_contraction (X.weightedTau_contraction i)

/-- The crossing back of a pair is balanced below. -/
theorem contraction_pairTauBar :
    contraction (D.actAt i) (actFirstLeft X.bimodule.actLeft
        Y.X) ≫ pairTauBar X Y i = pairTauBar X Y i := by
  rw [pairTauBar_eq]
  exact contraction_crossPairBar (X.contraction_weightedTauBar i)

/-- The crossing back of a pair is balanced above. -/
theorem pairTauBar_contraction :
    pairTauBar X Y i ≫ contraction (actSecondRight Y.bimodule.actRight
        X.X) D.bimodule.actLeft = pairTauBar X Y i := by
  rw [pairTauBar_eq]
  exact crossPairBar_contraction (Y.tauBar_contraction i)

/-- The crossing of a pair is left linear. -/
theorem pairTau_left : actFirstLeft (actFirstLeft X.bimodule.actLeft Y.X) D.T ≫ pairTau X Y i =
    D.A ◁ pairTau X Y i ≫ actFirstLeft D.bimodule.actLeft (X.X ⊗ Y.X) := by
  rw [pairTau_eq]
  exact crossPair_left (X.weightedTau_left i)

/-- The crossing of a pair is right linear for its sheet. -/
theorem pairTau_right : actSecondRight (D.actAt i) (X.X ⊗ Y.X) ≫ pairTau X Y i =
    pairTau X Y i ▷ D.A ≫ actSecondRight (actSecondRight Y.bimodule.actRight X.X) D.T := by
  rw [pairTau_eq]
  exact crossPair_right (Y.tau_right i)

/-- The crossing of a pair lets the other sheet pass. -/
theorem pairTau_right_other : actSecondRight (D.actAt i.rev) (X.X ⊗ Y.X) ≫ pairTau X Y i =
    pairTau X Y i ▷ D.A ≫ actFirstRight (decide (i = 0)) (D.actAt i.rev) (X.X ⊗ Y.X) := by
  rw [pairTau_eq]
  exact crossPair_right_other (X.weightedTau_right_other i) (Y.tau_right_other i)

/-- The crossing back of a pair is left linear. -/
theorem pairTauBar_left : actFirstLeft D.bimodule.actLeft (X.X ⊗ Y.X) ≫ pairTauBar X Y i =
    D.A ◁ pairTauBar X Y i ≫ actFirstLeft (actFirstLeft X.bimodule.actLeft Y.X) D.T := by
  rw [pairTauBar_eq]
  exact crossPairBar_left (X.weightedTauBar_left i)

/-- The crossing back of a pair is right linear for its sheet. -/
theorem pairTauBar_right : actSecondRight (actSecondRight Y.bimodule.actRight
    X.X) D.T ≫ pairTauBar X Y i =
    pairTauBar X Y i ▷ D.A ≫ actSecondRight (D.actAt i) (X.X ⊗ Y.X) := by
  rw [pairTauBar_eq]
  exact crossPairBar_right (Y.tauBar_right i)

/-- The crossing back of a pair lets the other sheet pass. -/
theorem pairTauBar_right_other :
    actFirstRight (decide (i = 0)) (D.actAt i.rev) (X.X ⊗ Y.X) ≫ pairTauBar X Y i =
      pairTauBar X Y i ▷ D.A ≫ actSecondRight (D.actAt i.rev) (X.X ⊗ Y.X) := by
  rw [pairTauBar_eq]
  exact crossPairBar_right_other (X.weightedTauBar_right_other i) (Y.tauBar_right_other i)

/-- A pair slides past `α` onto the first sheet. -/
theorem pairTau_slide_fst :
    dblCross (pairTau X Y 0) (β_ D.T (X.X ⊗ Y.X)).inv ≫ D.alpha ▷ (X.X ⊗ Y.X) =
      (X.X ⊗ Y.X) ◁ D.alpha ≫
        dblCross (pairTau X Y 0) ((X.X ⊗ Y.X) ◁ D.weightLeft ≫ pairTau X Y 0) := by
  simp only [pairTau_eq]
  rw [← crossPair_braiding_inv, dblCross_crossPair, crossPair_whiskerRight,
    X.weightedTau_slide_fst, crossPair_mid, Y.slide_fst_dbl, ← whiskerLeft_crossPair,
    ← dblCross_crossPair, whiskerLeft_crossPair _ _ D.weightLeft]

/-- A pair slides past `α` onto the second sheet. -/
theorem pairTau_slide_snd :
    dblCross (pairTau X Y 1 ≫ D.weightAt 1 ▷ (X.X ⊗ Y.X)) (pairTau X Y 0) ≫
        D.alpha ▷ (X.X ⊗ Y.X) =
      (X.X ⊗ Y.X) ◁ D.alpha ≫
        dblCross (pairTau X Y 0) ((X.X ⊗ Y.X) ◁ D.weightLeft ≫ pairTau X Y 1) := by
  simp only [pairTau_eq]
  rw [crossPair_whiskerRight, X.weightedTau_weightAt, crossPair_mid, dblCross_crossPair,
    crossPair_whiskerRight, X.weightedTau_slide_snd, crossPair_mid, Y.slide_snd_dbl,
    ← whiskerLeft_crossPair, ← dblCross_crossPair, whiskerLeft_crossPair _ _ D.weightLeft]

/-- A pair slides past `α` onto the third sheet. -/
theorem pairTau_slide_third :
    dblCross (pairTau X Y 1 ≫ D.weightAt 1 ▷ (X.X ⊗ Y.X)) (pairTau X Y 1) ≫
        D.alpha ▷ (X.X ⊗ Y.X) =
      (X.X ⊗ Y.X) ◁ D.alpha ≫ dblCross (pairTau X Y 1) (β_ (X.X ⊗ Y.X) D.T).hom := by
  simp only [pairTau_eq]
  rw [crossPair_whiskerRight, X.weightedTau_weightAt, crossPair_mid, dblCross_crossPair,
    crossPair_whiskerRight, X.weightedTau_slide_third, crossPair_mid, Y.slide_third_dbl,
    ← whiskerLeft_crossPair, ← dblCross_crossPair, crossPair_braiding]

/-- The crossing back of a pair undoes the crossing. -/
theorem pairTau_pairTauBar :
    pairTau X Y i ≫ D.weightAt i ▷ (X.X ⊗ Y.X) ≫ pairTauBar X Y i =
      (contraction X.bimodule.actRight Y.bimodule.actLeft) ▷ D.T ≫ contraction (actSecondRight
          Y.bimodule.actRight X.X) D.bimodule.actLeft ≫ (X.X ⊗ Y.X) ◁ D.weightLeftInv := by
  have e₀ : ∀ {S : C} (l : D.A ⊗ S ⟶ S), (α_ X.X S Y.X).inv ≫
      contraction X.bimodule.actRight l ▷ Y.X ≫ (α_ X.X S Y.X).hom =
      contraction X.bimodule.actRight (actFirstLeft l Y.X) := fun l =>
    (contraction_actFirstLeft _ l Y.X).symm
  have e₁ : X.X ◁ Y.tau i ≫ contraction X.bimodule.actRight (actFirstLeft D.bimodule.actLeft Y.X) =
      contraction X.bimodule.actRight (actFirstLeft Y.bimodule.actLeft D.T) ≫ X.X ◁ Y.tau i := by
    simpa using contraction_natural (f := 𝟙 X.X) (r := X.bimodule.actRight)
      (r' := X.bimodule.actRight) (by simp) (Y.tau_left i).symm
  have e₂ : (contraction X.bimodule.actRight Y.bimodule.actLeft) ▷ D.T = (α_ X.X Y.X D.T).hom ≫
      contraction X.bimodule.actRight (actFirstLeft Y.bimodule.actLeft D.T) ≫
        (α_ X.X Y.X D.T).inv := by
    rw [contraction_actFirstLeft]; simp
  rw [pairTau_eq, pairTauBar_eq, contraction_actSecondRight, e₂]
  calc
    _ = (α_ X.X Y.X D.T).hom ≫ X.X ◁ Y.tau i ≫ (α_ X.X D.T Y.X).inv ≫
          (X.weightedTau i ≫ D.weightAt i ▷ X.X ≫ X.weightedTauBar i) ▷ Y.X ≫
            (α_ X.X D.T Y.X).hom ≫ X.X ◁ Y.tauBar i ≫ (α_ X.X Y.X D.T).inv := by
      simp [crossPair, crossPairBar]
    _ = (α_ X.X Y.X D.T).hom ≫ X.X ◁ Y.tau i ≫ ((α_ X.X D.T Y.X).inv ≫
          contraction X.bimodule.actRight D.bimodule.actLeft ▷ Y.X ≫ (α_ X.X D.T Y.X).hom) ≫
            X.X ◁ (D.weightAt i ▷ Y.X ≫ Y.tauBar i) ≫ (α_ X.X Y.X D.T).inv := by
      rw [X.weightedTau_weightedTauBar]; simp
    _ = (α_ X.X Y.X D.T).hom ≫
          contraction X.bimodule.actRight (actFirstLeft Y.bimodule.actLeft D.T) ≫
            X.X ◁ (Y.tau i ≫ D.weightAt i ▷ Y.X ≫ Y.tauBar i) ≫ (α_ X.X Y.X D.T).inv := by
      rw [e₀, reassoc_of% e₁, MonoidalCategory.whiskerLeft_comp X.X (Y.tau i), Category.assoc]
    _ = _ := by
      rw [Y.tau_tauBar]; simp

/-- The crossing of a pair undoes the crossing back. -/
theorem pairTauBar_pairTau :
    pairTauBar X Y i ≫ (X.X ⊗ Y.X) ◁ D.weightLeft ≫ pairTau X Y i =
      D.T ◁ (contraction X.bimodule.actRight Y.bimodule.actLeft) ≫ contraction (D.actAt
          i) (actFirstLeft X.bimodule.actLeft Y.X) ≫ D.weightAtInv i ▷ (X.X ⊗ Y.X) := by
  have e₁ : X.weightedTauBar i ▷ Y.X ≫
      contraction (actSecondRight (D.actAt i) X.X) Y.bimodule.actLeft =
      contraction (actSecondRight X.bimodule.actRight D.T) Y.bimodule.actLeft ≫
        X.weightedTauBar i ▷ Y.X := by
    simpa using contraction_natural (g := 𝟙 Y.X) (l' := Y.bimodule.actLeft)
      (X.weightedTauBar_right i).symm (by simp)
  have e₂ : D.T ◁ (contraction X.bimodule.actRight Y.bimodule.actLeft) = (α_ D.T X.X Y.X).inv ≫
      contraction (actSecondRight X.bimodule.actRight D.T) Y.bimodule.actLeft ≫
        (α_ D.T X.X Y.X).hom := by
    rw [contraction_actSecondRight]; simp
  rw [pairTau_eq, pairTauBar_eq, contraction_actFirstLeft, e₂]
  calc
    _ = (α_ D.T X.X Y.X).inv ≫ X.weightedTauBar i ▷ Y.X ≫ (α_ X.X D.T Y.X).hom ≫
          X.X ◁ (Y.tauBar i ≫ Y.X ◁ D.weightLeft ≫ Y.tau i) ≫ (α_ X.X D.T Y.X).inv ≫
            X.weightedTau i ▷ Y.X ≫ (α_ D.T X.X Y.X).hom := by
      simp [crossPair, crossPairBar]
    _ = (α_ D.T X.X Y.X).inv ≫ X.weightedTauBar i ▷ Y.X ≫
          contraction (actSecondRight (D.actAt i) X.X) Y.bimodule.actLeft ≫
            (X.X ◁ D.weightAtInv i ≫ X.weightedTau i) ▷ Y.X ≫ (α_ D.T X.X Y.X).hom := by
      rw [Y.tauBar_tau, contraction_actSecondRight]; simp
    _ = (α_ D.T X.X Y.X).inv ≫
          contraction (actSecondRight X.bimodule.actRight D.T) Y.bimodule.actLeft ≫
            (X.weightedTauBar i ≫ X.X ◁ D.weightAtInv i ≫ X.weightedTau i) ▷ Y.X ≫
              (α_ D.T X.X Y.X).hom := by
      rw [reassoc_of% e₁]; simp
    _ = _ := by
      rw [X.weightedTauBar_weightedTau]; simp

end SpecialOrbifoldDatum.CrossingObject

end DefectTQFT

end
