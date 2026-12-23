/-
The weighted crossings are balanced maps of multimodules.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.Weighted
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.Actions

/-!
# Weighted crossings as maps of multimodules

The weights `ψ` are central, so the weighted crossings keep the balance and the linearity of the
crossings.

## Main results

* `CrossingObject.contraction_weightedTau`, `weightedTau_contraction` and their analogues for
  the crossing back.
* `CrossingObject.weightedTau_left`, `weightedTau_right`, `weightedTau_right_other` and their
  analogues for the crossing back.
-/

universe w v u

noncomputable section

namespace DefectTQFT

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C]
  [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}

namespace SpecialOrbifoldDatum.CrossingObject

variable {D : SpecialOrbifoldDatum k θ} (X : D.CrossingObject) (i : Fin 2)

/-- `ψ` on the right is a map of right modules. -/
theorem psi_actRight : (actRightBy X.bimodule.actRight
    D.psi.hom) ▷ D.A ≫ X.bimodule.actRight = X.bimodule.actRight ≫ (actRightBy X.bimodule.actRight D.psi.hom) :=
  whiskerRight_actRightBy X.bimodule.actRight_mul D.psi_mul_left D.psi_mul_right

/-- `ψ` on the right is a map of left modules. -/
theorem psi_actLeft : D.A ◁ (actRightBy X.bimodule.actRight
    D.psi.hom) ≫ X.bimodule.actLeft = X.bimodule.actLeft ≫ (actRightBy X.bimodule.actRight D.psi.hom) :=
  actRightBy_actLeft X.bimodule.actLeft_actRight D.psi.hom

/-- `ψ` on the right of `X` commutes with the contraction towards `T`. -/
@[reassoc]
theorem psi_whiskerRight_contraction :
    (actRightBy X.bimodule.actRight
        D.psi.hom) ▷ D.T ≫ contraction X.bimodule.actRight D.bimodule.actLeft =
      contraction X.bimodule.actRight D.bimodule.actLeft ≫ (actRightBy X.bimodule.actRight
          D.psi.hom) ▷ D.T := by
  simpa using contraction_natural (g := 𝟙 D.T) (l' := D.bimodule.actLeft) X.psi_actRight (by simp)

/-- `ψ` on the right of `X` commutes with the contraction towards a sheet. -/
@[reassoc]
theorem psi_whiskerLeft_contraction :
    D.T ◁ (actRightBy X.bimodule.actRight D.psi.hom) ≫ contraction (D.actAt i) X.bimodule.actLeft =
      contraction (D.actAt i) X.bimodule.actLeft ≫ D.T ◁ (actRightBy X.bimodule.actRight
          D.psi.hom) := by
  simpa using contraction_natural (f := 𝟙 D.T) (r := D.actAt i) (r' := D.actAt i) (by simp)
    X.psi_actLeft

/-- The weighted crossing is balanced below. -/
@[reassoc]
theorem contraction_weightedTau :
    contraction X.bimodule.actRight D.bimodule.actLeft ≫ X.weightedTau i = X.weightedTau i := by
  rw [weightedTau, ← psi_whiskerRight_contraction_assoc, reassoc_of% (X.contraction_tau i)]

/-- The weighted crossing is balanced above. -/
@[reassoc]
theorem weightedTau_contraction :
    X.weightedTau i ≫ contraction (D.actAt i) X.bimodule.actLeft = X.weightedTau i := by
  simp only [weightedTau, Category.assoc]
  rw [psi_whiskerLeft_contraction, reassoc_of% (X.tau_contraction i)]

/-- The weighted crossing back is balanced below. -/
@[reassoc]
theorem contraction_weightedTauBar :
    contraction (D.actAt i) X.bimodule.actLeft ≫ X.weightedTauBar i = X.weightedTauBar i := by
  rw [weightedTauBar, ← psi_whiskerLeft_contraction_assoc, reassoc_of% (X.contraction_tauBar i)]

/-- The weighted crossing back is balanced above. -/
@[reassoc]
theorem weightedTauBar_contraction :
    X.weightedTauBar i ≫ contraction X.bimodule.actRight D.bimodule.actLeft =
      X.weightedTauBar i := by
  simp only [weightedTauBar, Category.assoc]
  rw [psi_whiskerRight_contraction, reassoc_of% (X.tauBar_contraction i)]

/-- The weighted crossing is left linear. -/
theorem weightedTau_left : actFirstLeft X.bimodule.actLeft D.T ≫ X.weightedTau i =
    D.A ◁ X.weightedTau i ≫ actFirstLeft D.bimodule.actLeft X.X := by
  simp only [weightedTau, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [actFirstLeft_natural_snd, ← actFirstLeft_natural_fst_assoc X.psi_actLeft,
    reassoc_of% (X.tau_left i)]

/-- The weighted crossing is right linear for its sheet. -/
theorem weightedTau_right : actSecondRight (D.actAt i) X.X ≫ X.weightedTau i =
    X.weightedTau i ▷ D.A ≫ actSecondRight X.bimodule.actRight D.T := by
  simp only [weightedTau, comp_whiskerRight, Category.assoc]
  rw [actSecondRight_natural_snd X.psi_actRight, ← actSecondRight_natural_fst_assoc,
    reassoc_of% (X.tau_right i)]

/-- The weighted crossing lets the other sheet pass. -/
theorem weightedTau_right_other : actSecondRight (D.actAt i.rev) X.X ≫ X.weightedTau i =
    X.weightedTau i ▷ D.A ≫ actFirstRight (decide (i = 0)) (D.actAt i.rev) X.X := by
  simp only [weightedTau, comp_whiskerRight, Category.assoc]
  rw [actFirstRight_natural_snd, ← actSecondRight_natural_fst_assoc,
    reassoc_of% (X.tau_right_other i)]

/-- The weighted crossing back is left linear. -/
theorem weightedTauBar_left : actFirstLeft D.bimodule.actLeft X.X ≫ X.weightedTauBar i =
    D.A ◁ X.weightedTauBar i ≫ actFirstLeft X.bimodule.actLeft D.T := by
  simp only [weightedTauBar, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [actFirstLeft_natural_fst X.psi_actLeft, ← actFirstLeft_natural_snd_assoc,
    reassoc_of% (X.tauBar_left i)]

/-- The weighted crossing back is right linear for its sheet. -/
theorem weightedTauBar_right : actSecondRight X.bimodule.actRight D.T ≫ X.weightedTauBar i =
    X.weightedTauBar i ▷ D.A ≫ actSecondRight (D.actAt i) X.X := by
  simp only [weightedTauBar, comp_whiskerRight, Category.assoc]
  rw [actSecondRight_natural_fst, ← actSecondRight_natural_snd_assoc X.psi_actRight,
    reassoc_of% (X.tauBar_right i)]

/-- The weighted crossing back lets the other sheet pass. -/
theorem weightedTauBar_right_other :
    actFirstRight (decide (i = 0)) (D.actAt i.rev) X.X ≫ X.weightedTauBar i =
      X.weightedTauBar i ▷ D.A ≫ actSecondRight (D.actAt i.rev) X.X := by
  simp only [weightedTauBar, comp_whiskerRight, Category.assoc]
  rw [actSecondRight_natural_fst, ← actFirstRight_natural_snd_assoc,
    reassoc_of% (X.tauBar_right_other i)]

end SpecialOrbifoldDatum.CrossingObject

end DefectTQFT

end
