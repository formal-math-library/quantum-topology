/-
The inverse crossings of a dual object.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.CrossingInverse
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.DualTau
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.Weighted

/-!
# The crossings back of a dual

The crossing back of `Xᘁ` is the bent crossing of `X` rotated by the duality.  The laws of the
inverse of the crossings of `Xᘁ` are the mates of those of `X`.

## Main results

* `DefectTQFT.SpecialOrbifoldDatum.CrossingObject.dualTauBar`.
* `CrossingObject.dualTau_dualTauBar`, `dualTauBar_dualTau`, `bend_dualTau_dualTauBar`,
  `bend_dualTauBar_dualTau`: the four inverse laws.
* `CrossingObject.isCrossingBar_dualTauBar`.
-/

universe w v u

noncomputable section

namespace DefectTQFT

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The mate for the chosen duals is the adjoint mate. -/
theorem rightMate_eq_rightAdjointMate [RightRigidCategory C] {X : C} (f : X ⟶ X) :
    rightMate X (Xᘁ : C) X (Xᘁ : C) f = fᘁ := rfl

variable [BraidedCategory C] [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C]
  [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}

namespace SpecialOrbifoldDatum

attribute [local instance] linePairing

variable {D : SpecialOrbifoldDatum k θ}

/-- Line maps compose. -/
theorem IsLineMap.comp {a b : D.T ⟶ D.T} (ha : D.IsLineMap a) (hb : D.IsLineMap b) :
    D.IsLineMap (a ≫ b) := by
  refine ⟨?_, fun j => ?_⟩
  · rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hb.left, reassoc_of% ha.left]
  · rw [comp_whiskerRight, Category.assoc, hb.sheet j, reassoc_of% ha.sheet j]

namespace CrossingObject

variable (X : D.CrossingObject) (i : Fin 2)

/-- The crossing back of a dual: the bent crossing, rotated. -/
def dualTauBar : D.T ⊗ (X.Xᘁ : C) ⟶ (X.Xᘁ : C) ⊗ D.T :=
  transpose (D.Tᘁ : C) D.T (transpose X.X (X.Xᘁ : C) (D.bendCrossing (X.tau i)))

/-- The mate of a bent crossing back is the crossing of the dual. -/
theorem rightMate_bendCrossingBar :
    rightMate (X.X ⊗ (D.Tᘁ : C)) (D.T ⊗ (X.Xᘁ : C)) ((D.Tᘁ : C) ⊗ X.X) ((X.Xᘁ : C) ⊗ D.T)
        (D.bendCrossingBar (X.tauBar i)) = X.dualTau i := by
  rw [rightMate_transpose', bendCrossingBar_eq_transposeBack, transpose_transposeBack]
  rfl

/-- The mate of a bent crossing is the crossing back of the dual. -/
theorem rightMate_bendCrossing :
    rightMate ((D.Tᘁ : C) ⊗ X.X) ((X.Xᘁ : C) ⊗ D.T) (X.X ⊗ (D.Tᘁ : C)) (D.T ⊗ (X.Xᘁ : C))
        (D.bendCrossing (X.tau i)) = X.dualTauBar i :=
  rightMate_transpose _

/-- The mate of a crossing back is the bent crossing of the dual. -/
theorem rightMate_tauBar :
    rightMate (D.T ⊗ X.X) ((X.Xᘁ : C) ⊗ (D.Tᘁ : C)) (X.X ⊗ D.T) ((D.Tᘁ : C) ⊗ (X.Xᘁ : C))
        (X.tauBar i) = D.bendCrossing (X.dualTau i) :=
  rightMate_transpose _

/-- The mate of a crossing is the bent crossing back of the dual. -/
theorem rightMate_tau :
    rightMate (X.X ⊗ D.T) ((D.Tᘁ : C) ⊗ (X.Xᘁ : C)) (D.T ⊗ X.X) ((X.Xᘁ : C) ⊗ (D.Tᘁ : C))
        (X.tau i) = D.bendCrossingBar (X.dualTauBar i) := by
  rw [rightMate_transpose', bendCrossingBar_eq_transposeBack, dualTauBar,
    transposeBack_transpose, bendCrossing_eq_transpose]

/-- Two weights on the right of an object, as one, dualised. -/
theorem rightAdjointMate_weightRight (f : D.A ⟶ D.A) (g : D.A ⟶ D.A)
    (hg : μ[D.A] ≫ g = D.A ◁ g ≫ μ[D.A]) :
    (actRightBy X.bimodule.actRight f ≫ actRightBy X.bimodule.actRight g)ᘁ =
      actLeftBy (dualActRight θ X.bimodule.actRight) (f ≫ g) := by
  rw [actRightBy_comp X.bimodule.actRight_mul _ hg, rightAdjointMate_actRightBy D.isRibbon]

/-- Two weights on the left of an object, as one, dualised. -/
theorem rightAdjointMate_weightLeft (f : D.A ⟶ D.A) (g : D.A ⟶ D.A)
    (hg : μ[D.A] ≫ g = g ▷ D.A ≫ μ[D.A]) :
    (actLeftBy X.bimodule.actLeft f ≫ actLeftBy X.bimodule.actLeft g)ᘁ =
      actRightBy (dualActLeft X.bimodule.actLeft) (f ≫ g) := by
  rw [actLeftBy_comp X.bimodule.mul_actLeft _ hg, rightAdjointMate_actLeftBy]

/-- An element on the sheet above a crossing of a dual is one on its left. -/
theorem dualTau_actAtBy {f : D.A ⟶ D.A} (hf : IsCentralEnd f) :
    X.dualTau i ≫ actRightBy (D.actAt i) f ▷ (X.Xᘁ : C) =
      X.dualTau i ≫ D.T ◁ actLeftBy (dualActRight θ X.bimodule.actRight) f := by
  rw [← X.dualTau_contraction i, Category.assoc, Category.assoc,
    contraction_actRightBy (D.actAt_mul i) (dualActRight_mul D.isRibbon X.bimodule.actRight_mul) hf]

/-- The crossing of a dual and then the crossing back. -/
theorem dualTau_dualTauBar :
    X.dualTau i ≫ D.weightAt i ▷ (X.Xᘁ : C) ≫ X.dualTauBar i =
      contraction (dualActLeft X.bimodule.actLeft) D.bimodule.actLeft ≫
        (X.Xᘁ : C) ◁ D.weightLeftInv := by
  have hX := X.bend_tau_tauBar i
  dsimp only at hX
  have h := congrArg (rightMate ((D.Tᘁ : C) ⊗ X.X) ((X.Xᘁ : C) ⊗ D.T)
    ((D.Tᘁ : C) ⊗ X.X) ((X.Xᘁ : C) ⊗ D.T)) hX
  rw [CenterInduction.rightMate_comp (Y := X.X ⊗ (D.Tᘁ : C)) (Y' := D.T ⊗ (X.Xᘁ : C)),
    CenterInduction.rightMate_comp (Y := X.X ⊗ (D.Tᘁ : C)) (Y' := D.T ⊗ (X.Xᘁ : C)),
    CenterInduction.rightMate_comp (Y := (D.Tᘁ : C) ⊗ X.X) (Y' := (X.Xᘁ : C) ⊗ D.T),
    CenterInduction.rightMate_whiskerRight, CenterInduction.rightMate_whiskerLeft,
    rightMate_bendCrossingBar, rightMate_bendCrossing, rightMate_bentBelow,
    rightMate_eq_rightAdjointMate, rightMate_eq_rightAdjointMate,
    rightAdjointMate_weightRight X _ _ D.psi_mul_left,
    rightAdjointMate_weightLeft X _ _ D.isCentralEnd_psi_inv.mul_right, Category.assoc] at h
  rw [weightAt_eq,
    reassoc_of% X.dualTau_actAtBy i (D.isCentralEnd_psi.comp D.isCentralEnd_psi), h,
    actRightBy_whiskerRight_comp
      (contraction_balanced (dualActLeft_mul X.bimodule.mul_actLeft) D.bimodule.mul_actLeft),
    ← weightLeftInv_eq]
  exact whiskerLeft_comp_contraction D
    (D.isLineMap_leftWeight.inv.comp D.isLineMap_leftWeight.inv).left

/-- The crossing back of a dual and then the crossing. -/
theorem dualTauBar_dualTau :
    X.dualTauBar i ≫ (X.Xᘁ : C) ◁ D.weightLeft ≫ X.dualTau i =
      contraction (D.actAt i) (dualActRight θ X.bimodule.actRight) ≫
        D.weightAtInv i ▷ (X.Xᘁ : C) := by
  have hX := X.bend_tauBar_tau i
  dsimp only at hX
  have h := congrArg (rightMate (X.X ⊗ (D.Tᘁ : C)) (D.T ⊗ (X.Xᘁ : C))
    (X.X ⊗ (D.Tᘁ : C)) (D.T ⊗ (X.Xᘁ : C))) hX
  rw [CenterInduction.rightMate_comp (Y := (D.Tᘁ : C) ⊗ X.X) (Y' := (X.Xᘁ : C) ⊗ D.T),
    CenterInduction.rightMate_comp (Y := (D.Tᘁ : C) ⊗ X.X) (Y' := (X.Xᘁ : C) ⊗ D.T),
    CenterInduction.rightMate_comp (Y := X.X ⊗ (D.Tᘁ : C)) (Y' := D.T ⊗ (X.Xᘁ : C)),
    CenterInduction.rightMate_whiskerLeft, CenterInduction.rightMate_whiskerRight,
    rightMate_bendCrossingBar, rightMate_bendCrossing, rightMate_bentAbove,
    rightMate_eq_rightAdjointMate, rightMate_eq_rightAdjointMate,
    rightAdjointMate_weightLeft X _ _ D.psi_mul_right,
    rightAdjointMate_weightRight X _ _ D.isCentralEnd_psi_inv.mul_left, Category.assoc] at h
  have e : (X.Xᘁ : C) ◁ D.weightLeft ≫ X.dualTau i =
      actRightBy (dualActLeft X.bimodule.actLeft) (D.psi.hom ≫ D.psi.hom) ▷ D.T ≫
        X.dualTau i := by
    rw [weightLeft_eq]
    exact ((X.isCrossing_dualTau i).actRightBy_comp_self _).symm
  rw [e, h, weightAtInv_eq, ← actRightBy_whiskerRight_comp
      (D.contraction_actAt_balanced i (dualActRight_mul D.isRibbon X.bimodule.actRight_mul)),
    whiskerRight_comp_contraction D (whiskerRight_actRightBy (D.actAt_mul i)
      (D.isCentralEnd_psi_inv.comp D.isCentralEnd_psi_inv).mul_left
      (D.isCentralEnd_psi_inv.comp D.isCentralEnd_psi_inv).mul_right)]

/-- With the line reversed, the crossing of a dual and then the crossing back. -/
theorem bend_dualTau_dualTauBar :
    let p := actRightBy (dualActLeft X.bimodule.actLeft) D.psi.hom
    let q := actLeftBy (dualActRight θ X.bimodule.actRight) D.psi.inv
    D.bendCrossing (X.dualTau i) ≫ (p ≫ p) ▷ (D.Tᘁ : C) ≫
        D.bendCrossingBar (X.dualTauBar i) =
      contraction (dualActLeft D.bimodule.actLeft) (dualActRight θ X.bimodule.actRight) ≫
        (D.Tᘁ : C) ◁ (q ≫ q) := by
  intro p q
  have hc := D.isCentralEnd_psi_inv.comp D.isCentralEnd_psi_inv
  have e : X.tau i ≫ D.T ◁ (actLeftBy X.bimodule.actLeft D.psi.hom ≫
      actLeftBy X.bimodule.actLeft D.psi.hom) ≫ X.tauBar i =
      X.below ≫ (actRightBy X.bimodule.actRight D.psi.inv ≫
        actRightBy X.bimodule.actRight D.psi.inv) ▷ D.T := by
    rw [actLeftBy_comp X.bimodule.mul_actLeft _ D.psi_mul_right,
      ← reassoc_of% X.tau_actAtBy i (D.isCentralEnd_psi.comp D.isCentralEnd_psi), ← weightAt_eq,
      X.tau_tauBar, actRightBy_comp X.bimodule.actRight_mul _ D.isCentralEnd_psi_inv.mul_left,
      weightLeftInv_eq]
    exact (contraction_actRightBy X.bimodule.actRight_mul D.bimodule.mul_actLeft hc).symm
  have h := congrArg (rightMate (X.X ⊗ D.T) ((D.Tᘁ : C) ⊗ (X.Xᘁ : C))
    (X.X ⊗ D.T) ((D.Tᘁ : C) ⊗ (X.Xᘁ : C))) e
  rw [CenterInduction.rightMate_comp (Y := D.T ⊗ X.X) (Y' := (X.Xᘁ : C) ⊗ (D.Tᘁ : C)),
    CenterInduction.rightMate_comp (Y := D.T ⊗ X.X) (Y' := (X.Xᘁ : C) ⊗ (D.Tᘁ : C)),
    CenterInduction.rightMate_comp (Y := X.X ⊗ D.T) (Y' := (D.Tᘁ : C) ⊗ (X.Xᘁ : C)),
    CenterInduction.rightMate_whiskerLeft, CenterInduction.rightMate_whiskerRight,
    rightMate_tau, rightMate_tauBar, rightMate_below,
    rightMate_eq_rightAdjointMate, rightMate_eq_rightAdjointMate,
    rightAdjointMate_weightLeft X _ _ D.psi_mul_right,
    rightAdjointMate_weightRight X _ _ D.isCentralEnd_psi_inv.mul_left, Category.assoc] at h
  rw [show p ≫ p = actRightBy (dualActLeft X.bimodule.actLeft) (D.psi.hom ≫ D.psi.hom) from
      actRightBy_comp (dualActLeft_mul X.bimodule.mul_actLeft) _ D.psi_mul_left,
    show q ≫ q = actLeftBy (dualActRight θ X.bimodule.actRight) (D.psi.inv ≫ D.psi.inv) from
      actLeftBy_comp (dualActRight_mul D.isRibbon X.bimodule.actRight_mul) _ D.isCentralEnd_psi_inv.mul_right, h]
  exact whiskerLeft_comp_contraction D
    (whiskerLeft_actLeftBy (dualActRight_mul D.isRibbon X.bimodule.actRight_mul) hc.mul_left hc.mul_right)

/-- With the line reversed, the crossing back of a dual and then the crossing. -/
theorem bend_dualTauBar_dualTau :
    let p := actLeftBy (dualActRight θ X.bimodule.actRight) D.psi.hom
    let q := actRightBy (dualActLeft X.bimodule.actLeft) D.psi.inv
    D.bendCrossingBar (X.dualTauBar i) ≫ (D.Tᘁ : C) ◁ (p ≫ p) ≫
        D.bendCrossing (X.dualTau i) =
      contraction (dualActLeft X.bimodule.actLeft) (dualActRight θ (D.actAt i)) ≫
        (q ≫ q) ▷ (D.Tᘁ : C) := by
  intro p q
  have hc := D.isCentralEnd_psi_inv.comp D.isCentralEnd_psi_inv
  have e : X.tauBar i ≫ (actRightBy X.bimodule.actRight D.psi.hom ≫
      actRightBy X.bimodule.actRight D.psi.hom) ▷ D.T ≫ X.tau i =
      X.above i ≫ D.T ◁ (actLeftBy X.bimodule.actLeft D.psi.inv ≫
        actLeftBy X.bimodule.actLeft D.psi.inv) := by
    rw [comp_whiskerRight, Category.assoc, psi_psi_tau, X.tauBar_tau,
      actLeftBy_comp X.bimodule.mul_actLeft _ D.isCentralEnd_psi_inv.mul_right, weightAtInv_eq]
    exact contraction_actRightBy (D.actAt_mul i) X.bimodule.mul_actLeft hc
  have h := congrArg (rightMate (D.T ⊗ X.X) ((X.Xᘁ : C) ⊗ (D.Tᘁ : C))
    (D.T ⊗ X.X) ((X.Xᘁ : C) ⊗ (D.Tᘁ : C))) e
  rw [CenterInduction.rightMate_comp (Y := X.X ⊗ D.T) (Y' := (D.Tᘁ : C) ⊗ (X.Xᘁ : C)),
    CenterInduction.rightMate_comp (Y := X.X ⊗ D.T) (Y' := (D.Tᘁ : C) ⊗ (X.Xᘁ : C)),
    CenterInduction.rightMate_comp (Y := D.T ⊗ X.X) (Y' := (X.Xᘁ : C) ⊗ (D.Tᘁ : C)),
    CenterInduction.rightMate_whiskerRight, CenterInduction.rightMate_whiskerLeft,
    rightMate_tau, rightMate_tauBar, rightMate_above,
    rightMate_eq_rightAdjointMate, rightMate_eq_rightAdjointMate,
    rightAdjointMate_weightLeft X _ _ D.isCentralEnd_psi_inv.mul_right,
    rightAdjointMate_weightRight X _ _ D.psi_mul_left, Category.assoc] at h
  rw [show p ≫ p = actLeftBy (dualActRight θ X.bimodule.actRight) (D.psi.hom ≫ D.psi.hom) from
      actLeftBy_comp (dualActRight_mul D.isRibbon X.bimodule.actRight_mul) _ D.psi_mul_right,
    show q ≫ q = actRightBy (dualActLeft X.bimodule.actLeft) (D.psi.inv ≫ D.psi.inv) from
      actRightBy_comp (dualActLeft_mul X.bimodule.mul_actLeft) _ D.isCentralEnd_psi_inv.mul_left, h]
  exact whiskerRight_comp_contraction D
    (whiskerRight_actRightBy (dualActLeft_mul X.bimodule.mul_actLeft) hc.mul_left hc.mul_right)

/-- The crossing back of a dual absorbs the contraction below. -/
theorem dualTauBar_contraction :
    X.dualTauBar i ≫ contraction (dualActLeft X.bimodule.actLeft) D.bimodule.actLeft =
      X.dualTauBar i := by
  have e : contraction (dualActLeft D.bimodule.actLeft) X.bimodule.actLeft ≫
      D.bendCrossing (X.tau i) = D.bendCrossing (X.tau i) :=
    contraction_comp D.comul_mul (dualActLeft_one D.bimodule.one_actLeft)
      (dualActLeft_mul D.bimodule.mul_actLeft) (D.bendCrossing_isBalanced (X.tau_left i))
  rw [← rightMate_bendCrossing, ← rightMate_bentBelow, ← CenterInduction.rightMate_comp, e]

/-- The crossing back of a dual absorbs the contraction above. -/
theorem contraction_dualTauBar :
    contraction (D.actAt i) (dualActRight θ X.bimodule.actRight) ≫ X.dualTauBar i =
      X.dualTauBar i := by
  have hp : (X.Xᘁ : C) ◁ D.weightLeft ≫
      contraction (dualActLeft X.bimodule.actLeft) D.bimodule.actLeft =
      contraction (dualActLeft X.bimodule.actLeft) D.bimodule.actLeft ≫
        (X.Xᘁ : C) ◁ D.weightLeft :=
    whiskerLeft_comp_contraction D (D.isLineMap_leftWeight.comp D.isLineMap_leftWeight).left
  calc
    _ = contraction (D.actAt i) (dualActRight θ X.bimodule.actRight) ≫
        (D.weightAtInv i ≫ D.weightAt i) ▷ (X.Xᘁ : C) ≫ X.dualTauBar i := by
      rw [D.weightAtInv_weightAt, id_whiskerRight, Category.id_comp]
    _ = X.dualTauBar i ≫ (X.Xᘁ : C) ◁ D.weightLeft ≫
        (X.dualTau i ≫ D.weightAt i ▷ (X.Xᘁ : C) ≫ X.dualTauBar i) := by
      rw [reassoc_of% dualTauBar_dualTau]
      simp
    _ = X.dualTauBar i ≫ (X.Xᘁ : C) ◁ (D.weightLeft ≫ D.weightLeftInv) := by
      rw [dualTau_dualTauBar, reassoc_of% hp, reassoc_of% dualTauBar_contraction]
      simp
    _ = _ := by simp [D.weightLeft_weightLeftInv]

/-- The crossing back of a dual is linear. -/
theorem isCrossingBar_dualTauBar : D.IsCrossingBar X.dualBimodule i (X.dualTauBar i) := by
  have hl : D.IsLineMap D.weightLeft := D.isLineMap_leftWeight.comp D.isLineMap_leftWeight
  have hs : D.IsLineMap (D.weightAt i) :=
    (D.isLineMap_sheetWeight i).comp (D.isLineMap_sheetWeight i)
  refine IsCrossingBar.of_inverse ((X.isCrossing_dualTau i).weight hl hs)
    (X.contraction_dualTauBar i) (X.dualTauBar_contraction i) ?_ ?_
  · simp only [Category.assoc]
    rw [dualTau_dualTauBar, reassoc_of% whiskerLeft_comp_contraction D hl.left,
      ← MonoidalCategory.whiskerLeft_comp, D.weightLeft_weightLeftInv,
      MonoidalCategory.whiskerLeft_id, Category.comp_id]
    rfl
  · rw [reassoc_of% dualTauBar_dualTau, ← comp_whiskerRight, D.weightAtInv_weightAt,
      id_whiskerRight, Category.comp_id]
    rfl

end CrossingObject

end SpecialOrbifoldDatum

end DefectTQFT

end
