/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.SegmentWeights
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Weights.TurnedLegs
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.CrossedTurns

/-!
# The four flips of crossing pipes against turned flips

The strands of two pipes cross by flips written with transposes and a dual line crossed back.
These are the turned flips of a book up to the weights of a segment on the outer lines: one square
for each of the four.

## Main results

* `FieldTheoryResults.Orbifold.dualStrandBar_eq_leftTurn`: the crossing back of a dual line as a turn.
* `FieldTheoryResults.Orbifold.crossWeights_transpose`, `crossWeights_vertexBar`, `crossWeights_dualFlip`,
  `crossWeights_dualStrandBar`: the four squares.
-/

open CategoryTheory MonoidalCategory BraidedCategory DefectTQFT DefectTQFT.SpecialOrbifoldDatum
open DefectTQFT.SurgeryHQFT (cupPair capPair)
open TangleB.RibbonCat (signedObj)

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

section Turns

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- An endomorphism at the turned upper leg of a turn to the right is before it. -/
theorem turnRight_precomp_turned {a b b' c c' d : C} (t : a ⊗ b ⟶ c ⊗ d) (cv : 𝟙_ C ⟶ b ⊗ b')
    (ev : c' ⊗ c ⟶ 𝟙_ C) {g : c ⟶ c} {g' : c' ⟶ c'} (h : g' ▷ c ≫ ev = c' ◁ g ≫ ev) :
    BookPicture.turnRight (t ≫ g ▷ d) cv ev = g' ▷ a ≫ BookPicture.turnRight t cv ev := by
  symm
  simp only [BookPicture.turnRight]
  calc
    _ = 𝟙 _ ⊗≫ (g' ▷ (a ⊗ 𝟙_ C) ≫ c' ◁ a ◁ cv) ⊗≫ c' ◁ t ▷ b' ⊗≫ ev ▷ (d ⊗ b') ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ c' ◁ a ◁ cv ⊗≫ (g' ▷ ((a ⊗ b) ⊗ b') ≫ c' ◁ t ▷ b') ⊗≫ ev ▷ (d ⊗ b') ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ c' ◁ a ◁ cv ⊗≫ c' ◁ t ▷ b' ⊗≫ (g' ▷ c ≫ ev) ▷ (d ⊗ b') ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [h]; monoidal

end Turns

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

attribute [local instance] linePairing

/-- Half a turn is two transposes. -/
theorem halfTurn_eq_dualFlip (t : D.T ⊗ D.T ⟶ D.T ⊗ D.T) :
    halfTurn θ D.T t = dualFlip D t := by
  rw [dualFlip, ← rightTurn_eq_transpose (θ := θ)]
  simp only [halfTurn, BookPicture.turnRight, transpose]
  monoidal

/-- The weight of a middle with the line reversed is the inverse square of the outer weight. -/
theorem reversedWeight_sheet :
    reversedWeight D (D.sheetBimodule 1) = (outerWeight D).inv ≫ (outerWeight D).inv ∧
      reversedWeightInv D (D.sheetBimodule 1) = (outerWeight D).hom ≫ (outerWeight D).hom := by
  have hi := D.isCentralEnd_psi_inv
  have hh := D.isCentralEnd_psi
  have ec : D.leftWeight.inv ≫ (D.sheetWeight 1).hom = (D.sheetWeight 1).hom ≫ D.leftWeight.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, D.leftWeight_sheetWeight, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  constructor
  · simp only [reversedWeight, sheetBimodule, outerWeight, Iso.trans_inv, Iso.symm_inv]
    rw [← actLeftBy_comp D.bimodule.mul_actLeft _ hi.mul_right,
      ← actRightBy_comp (D.actAt_mul 1) _ hh.mul_left]
    change (D.leftWeight.inv ≫ D.leftWeight.inv) ≫
      (D.sheetWeight 1).hom ≫ (D.sheetWeight 1).hom = _
    simp only [Category.assoc]
    rw [reassoc_of% ec, reassoc_of% ec, ec, reassoc_of% ec]
  · simp only [reversedWeightInv, sheetBimodule, outerWeight, Iso.trans_hom, Iso.symm_hom]
    rw [← actLeftBy_comp D.bimodule.mul_actLeft _ hh.mul_right,
      ← actRightBy_comp (D.actAt_mul 1) _ hi.mul_left]
    change (D.leftWeight.hom ≫ D.leftWeight.hom) ≫
      (D.sheetWeight 1).inv ≫ (D.sheetWeight 1).inv = _
    simp only [Category.assoc]
    rw [reassoc_of% leftWeight_sheetWeight_inv D 1]

/-- **The crossing back of a dual line is a turn to the left**, with outer weights. -/
theorem dualStrandBar_eq_leftTurn :
    dualStrandBar D (D.sheetBimodule 1) D.vertex =
      leftTurn θ D.T (((outerWeight D).hom ≫ (outerWeight D).hom) ▷ D.T ≫ D.vertex ≫
        D.T ◁ ((outerWeight D).inv ≫ (outerWeight D).inv)) := by
  obtain ⟨hw, hw'⟩ := reversedWeight_sheet D
  rw [dualStrandBar, hw, hw', bendCrossing_eq_transpose, rightMate_transpose', ← dualFlip,
    ← halfTurn_eq_dualFlip]
  have h : halfTurn θ D.T D.vertex = transposeBack D.T (D.Tᘁ : C) (leftTurn θ D.T D.vertex) := by
    have e := turnRight_turnRight (θ := θ) D.isRibbon.1 (a := D.T) (b := D.T) (c := D.T) (d := D.T)
      D.vertex
    refine e.trans ?_
    simp only [leftTurn, BookPicture.turnLeft, transposeBack]
    monoidal
  rw [h]
  erw [transpose_transposeBack]
  symm
  refine (turnLeft_comp_whiskerRight (a := D.T) (b := D.T) (c := D.T) (d := D.T)
    (D.vertex ≫ D.T ◁ ((outerWeight D).inv ≫ (outerWeight D).inv)) _ _
    (g' := ((outerWeight D).hom ≫ (outerWeight D).hom)ᘁ)
    (cupPair_signedEnd θ ((outerWeight D).hom ≫ (outerWeight D).hom) false).symm).trans ?_
  exact (congrArg (· ≫ _) (turnLeft_precomp (a := D.T) (b := D.T) (c := D.T) (d := D.T) D.vertex
    _ _ (capPair_signedEnd θ ((outerWeight D).inv ≫ (outerWeight D).inv) false))).trans
    (Category.assoc _ _ _)

/-- The coupon of a turned flip by outer weights. -/
theorem sideVertex_eq :
    sideVertex D = (outerWeight D).hom ▷ D.T ≫ D.vertex ≫ D.T ◁ (outerWeight D).inv := by
  simp only [sideVertex, turnWeight_eq, Iso.trans_hom, Iso.trans_inv,
    MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [reassoc_of% outerWeightInv_vertex D, ← comp_whiskerRight_assoc, Iso.inv_hom_id,
    id_whiskerRight, Category.id_comp, whisker_exchange_assoc]
  refine congrArg (_ ≫ ·) ?_
  conv_rhs => rw [← sheetRatioInv_vertex D]
  simp

/-- The square at the flip of a dual line and a line. -/
theorem crossWeights_transpose :
    ((sheetRatio D).homᘁ ⊗ₘ (outerWeight D).hom) ≫ transpose D.T (D.Tᘁ : C) D.vertex =
      rightTurn θ D.T (sideVertex D) ≫ (𝟙 D.T ⊗ₘ (sheetRatio D).homᘁ) := by
  rw [← rightTurn_eq_transpose (θ := θ) D.vertex]
  have l : ((sheetRatio D).homᘁ ⊗ₘ (outerWeight D).hom) ≫ rightTurn θ D.T D.vertex =
      rightTurn θ D.T ((outerWeight D).hom ▷ D.T ≫ D.vertex ≫ (sheetRatio D).hom ▷ D.T) := by
    symm
    refine (turnRight_precomp (a := D.T) (b := D.T) (c := D.T) (d := D.T)
      (D.vertex ≫ (sheetRatio D).hom ▷ D.T) _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) (turnRight_precomp_turned (a := D.T) (b := D.T) (c := D.T) (d := D.T)
      D.vertex _ _ (capPair_signedEnd θ (sheetRatio D).hom true))).trans ?_
    rw [MonoidalCategory.tensorHom_def]
    exact (whisker_exchange_assoc _ _ _).trans (Category.assoc _ _ _).symm
  have r := rightTurn_legs θ (sideVertex D) (𝟙 D.T) (sheetRatio D).hom
  refine l.trans (Eq.trans ?_ r.symm)
  refine congrArg (rightTurn θ D.T) ?_
  simp only [sideVertex_eq, MonoidalCategory.whiskerLeft_id, Category.comp_id]
  rw [whisker_exchange_assoc]
  refine congrArg (_ ≫ ·) ?_
  conv_rhs => rw [← sheetRatioInv_vertex D]
  simp

/-- The square at the flip of two lines. -/
theorem crossWeights_vertexBar :
    ((outerWeight D).hom ⊗ₘ 𝟙 D.T) ≫ D.vertexBar =
      D.vertexBar ≫ ((outerWeight D).hom ⊗ₘ (outerWeight D).hom) := by
  rw [tensorHom_id, outerWeight_vertexBar, MonoidalCategory.tensorHom_def]

/-- The square at the flip of two dual lines. -/
theorem crossWeights_dualFlip :
    ((sheetRatio D).homᘁ ⊗ₘ 𝟙 (D.Tᘁ : C)) ≫ dualFlip D D.vertexBar =
      halfTurn θ D.T D.vertexBar ≫ ((outerWeight D).homᘁ ⊗ₘ (sheetRatio D).homᘁ) := by
  rw [← halfTurn_eq_dualFlip]
  have l : ((sheetRatio D).homᘁ ⊗ₘ 𝟙 (D.Tᘁ : C)) ≫ halfTurn θ D.T D.vertexBar =
      halfTurn θ D.T (D.vertexBar ≫ D.T ◁ (sheetRatio D).hom) := by
    symm
    refine (congrArg (fun s => BookPicture.turnRight s (cupPair θ D.T true) (capPair θ D.T true))
      (turnRight_comp_whiskerRight (a := D.T) (b := D.T) (c := D.T) (d := D.T) D.vertexBar _ _
        (sheetRatio D).hom)).trans ?_
    refine (turnRight_precomp_turned (rightTurn θ D.T D.vertexBar) _ _
      (capPair_signedEnd θ (sheetRatio D).hom true)).trans ?_
    rw [tensorHom_id]
    rfl
  refine l.trans (Eq.trans ?_
    (halfTurn_legs θ D.vertexBar (outerWeight D).hom (sheetRatio D).hom).symm)
  refine congrArg (halfTurn θ D.T) ?_
  rw [vertexBar_sheetRatio, whisker_exchange_assoc]

/-- The square at the flip of a line and a dual line. -/
theorem crossWeights_dualStrandBar :
    ((outerWeight D).hom ⊗ₘ (outerWeight D).homᘁ) ≫
        dualStrandBar D (D.sheetBimodule 1) D.vertex =
      leftTurn θ D.T (sideVertex D) ≫ (𝟙 (D.Tᘁ : C) ⊗ₘ (outerWeight D).hom) := by
  rw [dualStrandBar_eq_leftTurn]
  let a := (outerWeight D).hom
  let a' := (outerWeight D).inv
  have l : (a ⊗ₘ aᘁ) ≫ leftTurn θ D.T ((a ≫ a) ▷ D.T ≫ D.vertex ≫ D.T ◁ (a' ≫ a')) =
      leftTurn θ D.T (D.T ◁ a ≫ a ▷ D.T ≫ sideVertex D) := by
    have e : D.T ◁ a ≫ a ▷ D.T ≫ sideVertex D =
        D.T ◁ a ≫ ((a ≫ a) ▷ D.T ≫ D.vertex ≫ D.T ◁ (a' ≫ a') ≫ D.T ◁ a) ≫ 𝟙 D.T ▷ D.T := by
      simp [sideVertex_eq, a, a']
    rw [e]
    symm
    refine (turnLeft_inner (a := D.T) (b := D.T) (c := D.T) (d := D.T) a _ (𝟙 D.T) _ _).trans ?_
    have h := turnLeft_precomp (a := D.T) (b := D.T) (c := D.T) (d := D.T)
      ((a ≫ a) ▷ D.T ≫ D.vertex ≫ D.T ◁ (a' ≫ a')) (cupPair θ D.T false) _
      (capPair_signedEnd θ a false)
    simp only [Category.assoc] at h
    erw [h, MonoidalCategory.whiskerLeft_id, Category.comp_id]
    rw [MonoidalCategory.tensorHom_def]
    exact (Category.assoc _ _ _).symm
  have r := leftTurn_legs θ (sideVertex D) (𝟙 D.T) a
  simp only [signedEnd_id] at r
  refine l.trans (Eq.trans ?_ r.symm)
  refine congrArg (leftTurn θ D.T) ?_
  simp only [id_whiskerRight, Category.id_comp, sideVertex_eq, a, Category.assoc]
  rw [whisker_exchange_assoc]
  refine congrArg (_ ≫ ·) ?_
  have h := outerWeightInv_vertex D
  rw [← cancel_mono ((outerWeight D).hom ▷ D.T)] at h
  simp only [Category.assoc, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight,
    Category.comp_id] at h
  rw [← reassoc_of% h, ← whisker_exchange (f := (outerWeight D).hom),
    ← MonoidalCategory.whiskerLeft_comp_assoc]
  simp

end FieldTheoryResults.Orbifold

end
