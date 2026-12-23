/-
The bent crossings of a pair of objects of `C_A`.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.Pair
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.BendActions

/-!
# The bend laws of a pair

With `T` reversed the crossings of a pair are again inverse to each other with the weights of the
regions, when the twist is ribbon.

## Main results

* `CrossingObject.pairBend_tau_tauBar`, `CrossingObject.pairBend_tauBar_tau`.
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

/-- The inverse square of `ψ` on the right as one action. -/
theorem psi_inv_sq : actRightBy X.bimodule.actRight D.psi.inv ≫
      actRightBy X.bimodule.actRight D.psi.inv =
    actRightBy X.bimodule.actRight (D.psi.inv ≫ D.psi.inv) :=
  actRightBy_comp X.bimodule.actRight_mul _ D.isCentralEnd_psi_inv.mul_left

/-- `ψ` and an element on the left commute. -/
theorem psi_comm_left (f : D.A ⟶ D.A) :
    actRightBy X.bimodule.actRight D.psi.hom ≫ actLeftBy X.bimodule.actLeft f =
      actLeftBy X.bimodule.actLeft f ≫ actRightBy X.bimodule.actRight D.psi.hom :=
  (actLeftBy_naturality X.psi_actLeft f).symm

/-- The weighted bends undo each other from below. -/
theorem bend_weightedTau_weightedTauBar :
    D.bendCrossing (X.weightedTau i) ≫ D.bendCrossingBar (X.weightedTauBar i) =
      contraction (dualActLeft D.bimodule.actLeft) X.bimodule.actLeft ≫
        (D.Tᘁ : C) ◁ (actLeftBy X.bimodule.actLeft (D.psi.inv ≫ D.psi.inv) ≫
          actRightBy X.bimodule.actRight (D.psi.hom ≫ D.psi.hom)) := by
  have hc : (D.Tᘁ : C) ◁ actRightBy X.bimodule.actRight D.psi.hom ≫
      contraction (dualActLeft D.bimodule.actLeft) X.bimodule.actLeft =
      contraction (dualActLeft D.bimodule.actLeft) X.bimodule.actLeft ≫
        (D.Tᘁ : C) ◁ actRightBy X.bimodule.actRight D.psi.hom := by
    simpa using contraction_natural (f := 𝟙 (D.Tᘁ : C)) (r := dualActLeft D.bimodule.actLeft)
      (r' := dualActLeft D.bimodule.actLeft) (by simp) X.psi_actLeft
  have hX := X.bend_tau_tauBar i
  dsimp only at hX
  simp only [weightedTau, weightedTauBar, bendCrossing_whiskerRight, bendCrossing_whiskerLeft,
    bendCrossingBar_whiskerLeft, bendCrossingBar_whiskerRight, Category.assoc]
  rw [← comp_whiskerRight_assoc, reassoc_of% hX, reassoc_of% hc,
    actLeftBy_comp X.bimodule.mul_actLeft _ D.isCentralEnd_psi_inv.mul_right,
    ← psi_psi]
  simp only [← MonoidalCategory.whiskerLeft_comp]
  rw [← Category.assoc (actRightBy X.bimodule.actRight D.psi.hom), psi_comm_left,
    Category.assoc]

/-- The weighted bends undo each other from above. -/
theorem bend_weightedTauBar_weightedTau :
    D.bendCrossingBar (X.weightedTauBar i) ≫
        (D.Tᘁ : C) ◁ actLeftBy X.bimodule.actLeft (D.psi.hom ≫ D.psi.hom) ≫
          D.bendCrossing (X.weightedTau i) =
      contraction X.bimodule.actRight (dualActRight θ (D.actAt i)) ≫
        X.X ◁ actRightBy (dualActLeft D.bimodule.actLeft) (D.psi.hom ≫ D.psi.hom) := by
  have hq : (D.Tᘁ : C) ◁ actRightBy X.bimodule.actRight (D.psi.hom ≫ D.psi.hom) ≫
      D.bendCrossing (X.tau i) = D.bendCrossing (X.tau i) ≫
        X.X ◁ actRightBy (dualActLeft D.bimodule.actLeft) (D.psi.hom ≫ D.psi.hom) := by
    have h := actRightBy_naturality (D.bendCrossing_right (X.tau_isBalanced i))
      (D.psi.hom ≫ D.psi.hom)
    rwa [actRightBy_actSecondRight, actRightBy_actSecondRight] at h
  have hc : actRightBy X.bimodule.actRight D.psi.hom ▷ (D.Tᘁ : C) ≫
      contraction X.bimodule.actRight (dualActRight θ (D.actAt i)) =
      contraction X.bimodule.actRight (dualActRight θ (D.actAt i)) ≫
        actRightBy X.bimodule.actRight D.psi.hom ▷ (D.Tᘁ : C) := by
    simpa using contraction_natural (g := 𝟙 (D.Tᘁ : C)) (l' := dualActRight θ (D.actAt i))
      X.psi_actRight (by simp)
  have hX := X.bend_tauBar_tau i
  dsimp only at hX
  rw [actLeftBy_comp X.bimodule.mul_actLeft _ D.psi_mul_right] at hX
  have hm : (D.Tᘁ : C) ◁ actRightBy X.bimodule.actRight D.psi.hom ≫
      (D.Tᘁ : C) ◁ actLeftBy X.bimodule.actLeft (D.psi.hom ≫ D.psi.hom) ≫
        (D.Tᘁ : C) ◁ actRightBy X.bimodule.actRight D.psi.hom ≫ D.bendCrossing (X.tau i) =
      (D.Tᘁ : C) ◁ actLeftBy X.bimodule.actLeft (D.psi.hom ≫ D.psi.hom) ≫
        (D.Tᘁ : C) ◁ actRightBy X.bimodule.actRight (D.psi.hom ≫ D.psi.hom) ≫
          D.bendCrossing (X.tau i) := by
    rw [← whiskerLeft_comp_assoc, psi_comm_left, whiskerLeft_comp_assoc,
      ← whiskerLeft_comp_assoc (D.Tᘁ : C) (actRightBy X.bimodule.actRight D.psi.hom), psi_psi]
  simp only [weightedTau, weightedTauBar, bendCrossing_whiskerRight, bendCrossing_whiskerLeft,
    bendCrossingBar_whiskerLeft, bendCrossingBar_whiskerRight, Category.assoc]
  rw [reassoc_of% hm, reassoc_of% hq, reassoc_of% hX, reassoc_of% hc, psi_inv_sq,
    ← comp_whiskerRight_assoc, whisker_exchange, ← comp_whiskerRight_assoc]
  rw [← psi_inv_sq, ← Category.assoc (actRightBy X.bimodule.actRight D.psi.hom), psi_psi_inv,
    Category.id_comp, psi_inv_psi, id_whiskerRight, Category.id_comp]

/-- A pair with reversed `T`: the crossing back undoes the crossing. -/
theorem pairBend_tau_tauBar (hθ : TensorCat.IsRibbon θ) :
    D.bendCrossing (pairTau X Y i) ≫
        (actRightBy (actSecondRight Y.bimodule.actRight X.X) D.psi.hom ≫ actRightBy (actSecondRight
            Y.bimodule.actRight X.X) D.psi.hom) ▷ (D.Tᘁ : C) ≫
          D.bendCrossingBar (pairTauBar X Y i) =
      (D.Tᘁ : C) ◁ (contraction X.bimodule.actRight Y.bimodule.actLeft) ≫ contraction (dualActLeft
          D.bimodule.actLeft) (actFirstLeft X.bimodule.actLeft Y.X) ≫
        (D.Tᘁ : C) ◁ (actLeftBy (actFirstLeft X.bimodule.actLeft Y.X) D.psi.inv ≫ actLeftBy
            (actFirstLeft X.bimodule.actLeft Y.X) D.psi.inv) := by
  let G := actLeftBy X.bimodule.actLeft (D.psi.inv ≫ D.psi.inv) ≫
    actRightBy X.bimodule.actRight (D.psi.hom ≫ D.psi.hom)
  have hG : G ▷ D.A ≫ X.bimodule.actRight = X.bimodule.actRight ≫ G := by
    simp only [G, comp_whiskerRight, Category.assoc]
    rw [whiskerRight_actRightBy X.bimodule.actRight_mul
          (D.isCentralEnd_psi.comp D.isCentralEnd_psi).mul_left
          (D.isCentralEnd_psi.comp D.isCentralEnd_psi).mul_right,
      reassoc_of% (actLeftBy_actRight X.bimodule.actLeft_actRight (D.psi.inv ≫ D.psi.inv))]
  have hP : (contraction X.bimodule.actRight
      Y.bimodule.actLeft) ≫ G ▷ Y.X ≫ X.X ◁ actLeftBy Y.bimodule.actLeft (D.psi.inv ≫ D.psi.inv) =
      (contraction X.bimodule.actRight
          Y.bimodule.actLeft) ≫ actLeftBy X.bimodule.actLeft (D.psi.inv ≫ D.psi.inv) ▷ Y.X := by
    have hc : G ▷ Y.X ≫ (contraction X.bimodule.actRight Y.bimodule.actLeft) = (contraction
        X.bimodule.actRight Y.bimodule.actLeft) ≫ G ▷ Y.X := by
      simpa using contraction_natural (g := 𝟙 Y.X) (l' := Y.bimodule.actLeft) hG (by simp)
    rw [← reassoc_of% hc, ← contraction_actRightBy X.bimodule.actRight_mul Y.bimodule.mul_actLeft
      (D.isCentralEnd_psi_inv.comp D.isCentralEnd_psi_inv), reassoc_of% hc, ← comp_whiskerRight]
    simp only [G, Category.assoc]
    rw [actRightBy_comp X.bimodule.actRight_mul _
      (D.isCentralEnd_psi_inv.comp D.isCentralEnd_psi_inv).mul_left, psi_sq_psi_inv_sq,
      actRightBy_id X.bimodule.actRight_one, Category.comp_id]
  have e₁ : D.bendCrossing (X.weightedTau i) ▷ Y.X ≫
      contraction (actSecondRight (dualActLeft D.bimodule.actLeft) X.X) Y.bimodule.actLeft =
      contraction (actSecondRight X.bimodule.actRight (D.Tᘁ : C)) Y.bimodule.actLeft ≫
        D.bendCrossing (X.weightedTau i) ▷ Y.X := by
    have hb : IsBalancedPairing X.bimodule.actRight D.bimodule.actLeft (X.weightedTau i) := by
      rw [← X.contraction_weightedTau i]
      exact (contraction_isBalanced X.bimodule.actRight_mul D.bimodule.mul_actLeft).comp _
    simpa using contraction_natural (g := 𝟙 Y.X) (l' := Y.bimodule.actLeft)
      (D.bendCrossing_right hb) (by simp)
  have e₂ : (D.Tᘁ : C) ◁ (contraction X.bimodule.actRight Y.bimodule.actLeft) = (α_ (D.Tᘁ : C) X.X
      Y.X).inv ≫
      contraction (actSecondRight X.bimodule.actRight (D.Tᘁ : C)) Y.bimodule.actLeft ≫
        (α_ (D.Tᘁ : C) X.X Y.X).hom := by
    rw [contraction_actSecondRight]; simp
  have e₃ : (D.Tᘁ : C) ◁ (contraction X.bimodule.actRight
      Y.bimodule.actLeft) ≫ contraction (dualActLeft D.bimodule.actLeft) (actFirstLeft X.bimodule.actLeft Y.X) =
      contraction (dualActLeft D.bimodule.actLeft) (actFirstLeft X.bimodule.actLeft Y.X) ≫ (D.Tᘁ :
          C) ◁ (contraction X.bimodule.actRight Y.bimodule.actLeft) := by
    have hl : D.A ◁ (contraction X.bimodule.actRight Y.bimodule.actLeft) ≫ (actFirstLeft
        X.bimodule.actLeft Y.X) = (actFirstLeft X.bimodule.actLeft Y.X) ≫ (contraction X.bimodule.actRight Y.bimodule.actLeft) := by
      simp only [actFirstLeft, contraction_eq]
      have hc := X.bimodule.actLeft_actRight
      calc
        _ = 𝟙 _ ⊗≫ ((D.A ⊗ X.X) ◁ (η[D.A] ≫ Δ[D.A])) ▷ Y.X ⊗≫
            ((α_ D.A X.X D.A).hom ≫ D.A ◁ X.bimodule.actRight) ▷ (D.A ⊗ Y.X) ⊗≫
              ((D.A ⊗ X.X) ◁ Y.bimodule.actLeft ≫ X.bimodule.actLeft ▷ Y.X) := by monoidal
        _ = 𝟙 _ ⊗≫ ((D.A ⊗ X.X) ◁ (η[D.A] ≫ Δ[D.A])) ▷ Y.X ⊗≫
            ((α_ D.A X.X D.A).hom ≫ D.A ◁ X.bimodule.actRight ≫ X.bimodule.actLeft) ▷
              (D.A ⊗ Y.X) ⊗≫ X.X ◁ Y.bimodule.actLeft := by
          rw [whisker_exchange]; monoidal
        _ = 𝟙 _ ⊗≫ ((D.A ⊗ X.X) ◁ (η[D.A] ≫ Δ[D.A]) ≫
            X.bimodule.actLeft ▷ (D.A ⊗ D.A)) ▷ Y.X ⊗≫
              X.bimodule.actRight ▷ (D.A ⊗ Y.X) ⊗≫ X.X ◁ Y.bimodule.actLeft := by
          rw [← hc]; monoidal
        _ = _ := by rw [whisker_exchange]; monoidal
    simpa using contraction_natural (f := 𝟙 (D.Tᘁ : C)) (r := dualActLeft D.bimodule.actLeft)
      (r' := dualActLeft D.bimodule.actLeft) (by simp) hl
  have hY := Y.bend_tau_tauBar i
  dsimp only at hY
  rw [actLeftBy_comp Y.bimodule.mul_actLeft _ D.isCentralEnd_psi_inv.mul_right] at hY
  rw [pairTau_eq, pairTauBar_eq, bendCrossing_crossPair, bendCrossingBar_crossPairBar D hθ,
    actLeftBy_comp (by
      simp only [actFirstLeft]
      rw [show μ[D.A] ▷ (X.X ⊗ Y.X) ≫ (α_ D.A X.X Y.X).inv ≫ X.bimodule.actLeft ▷ Y.X =
        𝟙 _ ⊗≫ (μ[D.A] ▷ X.X ≫ X.bimodule.actLeft) ▷ Y.X from by monoidal,
        X.bimodule.mul_actLeft]
      monoidal) _ D.isCentralEnd_psi_inv.mul_right,
    actLeftBy_actFirstLeft, actRightBy_actSecondRight]
  calc
    _ = (α_ (D.Tᘁ : C) X.X Y.X).inv ≫ D.bendCrossing (X.weightedTau i) ▷ Y.X ≫
          (α_ X.X (D.Tᘁ : C) Y.X).hom ≫
            X.X ◁ (D.bendCrossing (Y.tau i) ≫
              (actRightBy Y.bimodule.actRight D.psi.hom ≫
                actRightBy Y.bimodule.actRight D.psi.hom) ▷ (D.Tᘁ : C) ≫
                  D.bendCrossingBar (Y.tauBar i)) ≫ (α_ X.X (D.Tᘁ : C) Y.X).inv ≫
              D.bendCrossingBar (X.weightedTauBar i) ▷ Y.X ≫ (α_ (D.Tᘁ : C) X.X Y.X).hom := by
      simp [crossPair, crossPairBar]
    _ = (α_ (D.Tᘁ : C) X.X Y.X).inv ≫ D.bendCrossing (X.weightedTau i) ▷ Y.X ≫
          contraction (actSecondRight (dualActLeft D.bimodule.actLeft) X.X) Y.bimodule.actLeft ≫
            ((X.X ⊗ (D.Tᘁ : C)) ◁ actLeftBy Y.bimodule.actLeft (D.psi.inv ≫ D.psi.inv) ≫
              D.bendCrossingBar (X.weightedTauBar i) ▷ Y.X) ≫ (α_ (D.Tᘁ : C) X.X Y.X).hom := by
      rw [hY, contraction_actSecondRight]; simp
    _ = (α_ (D.Tᘁ : C) X.X Y.X).inv ≫
          contraction (actSecondRight X.bimodule.actRight (D.Tᘁ : C)) Y.bimodule.actLeft ≫
            (D.bendCrossing (X.weightedTau i) ≫ D.bendCrossingBar (X.weightedTauBar i)) ▷ Y.X ≫
              (α_ (D.Tᘁ : C) X.X Y.X).hom ≫
                (D.Tᘁ : C) ◁ (X.X ◁ actLeftBy Y.bimodule.actLeft (D.psi.inv ≫ D.psi.inv)) := by
      rw [reassoc_of% e₁, whisker_exchange]; simp
    _ = (D.Tᘁ : C) ◁ (contraction X.bimodule.actRight
        Y.bimodule.actLeft) ≫ contraction (dualActLeft D.bimodule.actLeft) (actFirstLeft X.bimodule.actLeft Y.X) ≫
          (D.Tᘁ : C) ◁ (G ▷ Y.X ≫ X.X ◁ actLeftBy Y.bimodule.actLeft (D.psi.inv ≫ D.psi.inv)) := by
      rw [X.bend_weightedTau_weightedTauBar, e₂, contraction_actFirstLeft]; simp [G]
    _ = _ := by
      rw [reassoc_of% e₃, ← MonoidalCategory.whiskerLeft_comp (D.Tᘁ : C) (contraction
          X.bimodule.actRight Y.bimodule.actLeft), hP,
        MonoidalCategory.whiskerLeft_comp, ← reassoc_of% e₃]

/-- A pair with reversed `T`: the crossing undoes the crossing back. -/
theorem pairBend_tauBar_tau (hθ : TensorCat.IsRibbon θ) :
    D.bendCrossingBar (pairTauBar X Y i) ≫
        (D.Tᘁ : C) ◁ (actLeftBy (actFirstLeft X.bimodule.actLeft Y.X) D.psi.hom ≫ actLeftBy
            (actFirstLeft X.bimodule.actLeft Y.X) D.psi.hom) ≫
          D.bendCrossing (pairTau X Y i) =
      (contraction X.bimodule.actRight Y.bimodule.actLeft) ▷ (D.Tᘁ :
          C) ≫ contraction (actSecondRight Y.bimodule.actRight X.X) (dualActRight θ (D.actAt i)) ≫
        (actRightBy (actSecondRight Y.bimodule.actRight X.X) D.psi.inv ≫ actRightBy (actSecondRight
            Y.bimodule.actRight X.X) D.psi.inv) ▷ (D.Tᘁ : C) := by
  have e₁ : X.X ◁ D.bendCrossingBar (Y.tauBar i) ≫
      contraction X.bimodule.actRight (actFirstLeft (dualActRight θ (D.actAt i)) Y.X) =
      contraction X.bimodule.actRight (actFirstLeft Y.bimodule.actLeft (D.Tᘁ : C)) ≫
        X.X ◁ D.bendCrossingBar (Y.tauBar i) := by
    simpa using contraction_natural (f := 𝟙 X.X) (r := X.bimodule.actRight)
      (r' := X.bimodule.actRight) (by simp) (D.bendCrossingBar_left hθ (Y.tauBar_isBalanced i))
  have e₂ : (contraction X.bimodule.actRight Y.bimodule.actLeft) ▷ (D.Tᘁ : C) = (α_ X.X Y.X (D.Tᘁ :
      C)).hom ≫
      contraction X.bimodule.actRight (actFirstLeft Y.bimodule.actLeft (D.Tᘁ : C)) ≫
        (α_ X.X Y.X (D.Tᘁ : C)).inv := by
    rw [contraction_actFirstLeft]; simp
  have hw : actRightBy (dualActLeft D.bimodule.actLeft) (D.psi.hom ≫ D.psi.hom) ▷ Y.X ≫
      D.bendCrossing (Y.tau i) =
      (D.Tᘁ : C) ◁ actLeftBy Y.bimodule.actLeft (D.psi.hom ≫ D.psi.hom) ≫ D.bendCrossing (Y.tau
          i) :=
    (D.bendCrossing_isBalanced (Y.tau_left i)).actRightBy_eq _
  have hY := Y.bend_tauBar_tau i
  dsimp only at hY
  rw [actLeftBy_comp Y.bimodule.mul_actLeft _ D.psi_mul_right] at hY
  rw [pairTau_eq, pairTauBar_eq, bendCrossing_crossPair, bendCrossingBar_crossPairBar D hθ,
    actLeftBy_comp (by
      simp only [actFirstLeft]
      rw [show μ[D.A] ▷ (X.X ⊗ Y.X) ≫ (α_ D.A X.X Y.X).inv ≫ X.bimodule.actLeft ▷ Y.X =
        𝟙 _ ⊗≫ (μ[D.A] ▷ X.X ≫ X.bimodule.actLeft) ▷ Y.X from by monoidal,
        X.bimodule.mul_actLeft]
      monoidal) _ D.psi_mul_right,
    actLeftBy_actFirstLeft, actRightBy_actSecondRight]
  calc
    _ = (α_ X.X Y.X (D.Tᘁ : C)).hom ≫ X.X ◁ D.bendCrossingBar (Y.tauBar i) ≫ (α_ X.X (D.Tᘁ : C)
        Y.X).inv ≫
          (D.bendCrossingBar (X.weightedTauBar i) ≫
            (D.Tᘁ : C) ◁ actLeftBy X.bimodule.actLeft (D.psi.hom ≫ D.psi.hom) ≫
              D.bendCrossing (X.weightedTau i)) ▷ Y.X ≫ (α_ X.X (D.Tᘁ : C) Y.X).hom ≫
            X.X ◁ D.bendCrossing (Y.tau i) ≫ (α_ X.X Y.X (D.Tᘁ : C)).inv := by
      simp [crossPair, crossPairBar]
    _ = (α_ X.X Y.X (D.Tᘁ : C)).hom ≫ X.X ◁ D.bendCrossingBar (Y.tauBar i) ≫
          contraction X.bimodule.actRight (actFirstLeft (dualActRight θ (D.actAt i)) Y.X) ≫
            X.X ◁ (actRightBy (dualActLeft D.bimodule.actLeft) (D.psi.hom ≫ D.psi.hom) ▷ Y.X ≫
              D.bendCrossing (Y.tau i)) ≫ (α_ X.X Y.X (D.Tᘁ : C)).inv := by
      rw [X.bend_weightedTauBar_weightedTau, contraction_actFirstLeft]; simp
    _ = (α_ X.X Y.X (D.Tᘁ : C)).hom ≫
          contraction X.bimodule.actRight (actFirstLeft Y.bimodule.actLeft (D.Tᘁ : C)) ≫
            X.X ◁ (D.bendCrossingBar (Y.tauBar i) ≫
              (D.Tᘁ : C) ◁ actLeftBy Y.bimodule.actLeft (D.psi.hom ≫ D.psi.hom) ≫
                D.bendCrossing (Y.tau i)) ≫ (α_ X.X Y.X (D.Tᘁ : C)).inv := by
      rw [reassoc_of% e₁, hw]; simp
    _ = _ := by
      rw [hY, e₂, contraction_actSecondRight]; simp

end SpecialOrbifoldDatum.CrossingObject

end DefectTQFT

end
