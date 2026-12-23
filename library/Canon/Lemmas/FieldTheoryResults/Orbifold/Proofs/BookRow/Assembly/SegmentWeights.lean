/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.FlipCoupon
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Vertices

/-!
# The weights of a segment

The flips of a letter and the flips of crossing pipes differ by powers of `ψ` on regions that
persist at the slots.  On a segment these are two quotients of weights of its outer lines, the
left region against the second sheet and the second sheet against the first.

## Main definitions

* `FieldTheoryResults.Orbifold.outerWeight`, `FieldTheoryResults.Orbifold.sheetRatio`: the two quotients.

## Main results

* `FieldTheoryResults.Orbifold.turnWeight_eq`: their product is the weight of a turned flip.
* `FieldTheoryResults.Orbifold.outerWeight_vertexBar`, `outerWeightInv_vertex`,
  `vertexBar_sheetRatio`, `sheetRatioInv_vertex`: how they pass the vertices.
-/

open CategoryTheory MonoidalCategory BraidedCategory DefectTQFT DefectTQFT.SpecialOrbifoldDatum

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

/-- The weight of the left region against that of the second sheet. -/
def outerWeight : D.T ≅ D.T :=
  D.leftWeight ≪≫ (D.sheetWeight 1).symm

/-- The weight of the second sheet against that of the first. -/
def sheetRatio : D.T ≅ D.T :=
  D.sheetWeight 1 ≪≫ (D.sheetWeight 0).symm

/-- The weight of a turned flip is the product of the two. -/
theorem turnWeight_eq : turnWeight D = outerWeight D ≪≫ sheetRatio D := by
  ext; simp [turnWeight, outerWeight, sheetRatio]

/-- The weights of the left region and of a sheet commute, inverted. -/
theorem leftWeight_sheetWeight_inv (i : Fin 2) :
    D.leftWeight.hom ≫ (D.sheetWeight i).inv = (D.sheetWeight i).inv ≫ D.leftWeight.hom := by
  rw [Iso.eq_inv_comp, ← reassoc_of% D.leftWeight_sheetWeight i, Iso.hom_inv_id, Category.comp_id]

/-- The third weight law at `ᾱ`. -/
theorem sheetSecond_vertexBar_fst :
    (D.sheetWeight 1).hom ▷ D.T ≫ D.vertexBar = D.vertexBar ≫ D.T ◁ (D.sheetWeight 1).hom := by
  have e : (D.sheetWeight 1).hom ▷ D.T ≫ D.alphaBar =
      D.alphaBar ≫ D.T ◁ (D.sheetWeight 1).hom := alphaBar_edge_cd D D.psi.hom
  simp only [SpecialOrbifoldDatum.vertexBar, Category.assoc]
  rw [← comp_whiskerRight_assoc, sheetWeight_comm D 1 0, comp_whiskerRight_assoc, reassoc_of% e,
    whisker_exchange]

/-- The third weight law at `α`. -/
theorem sheetSecond_vertex_snd :
    D.T ◁ (D.sheetWeight 1).hom ≫ D.vertex = D.vertex ≫ (D.sheetWeight 1).hom ▷ D.T := by
  simp only [SpecialOrbifoldDatum.vertex, Category.assoc]
  rw [whisker_exchange_assoc, reassoc_of% D.alpha_sheetWeight_third, ← comp_whiskerRight,
    sheetWeight_comm D 1 0, comp_whiskerRight]

/-- The left weight of the second line above `α` is that of the first sheet of the first. -/
theorem vertex_sheetFirst :
    D.vertex ≫ D.T ◁ D.leftWeight.hom = D.vertex ≫ (D.sheetWeight 0).hom ▷ D.T := by
  have hc : contraction (D.actAt 0) D.bimodule.actLeft ≫
      contraction (D.actAt 0) D.bimodule.actLeft = contraction (D.actAt 0) D.bimodule.actLeft :=
    contraction_comp D.comul_mul (D.actAt_one 0) (D.actAt_mul 0)
      (D.contraction_actAt_balanced 0 D.bimodule.mul_actLeft)
  have e : contraction (D.actAt 0) D.bimodule.actLeft ≫ D.T ◁ D.leftWeight.hom =
      contraction (D.actAt 0) D.bimodule.actLeft ≫ (D.sheetWeight 0).hom ▷ D.T := by
    rw [← whiskerLeft_comp_contraction D D.actLeft_leftWeight, ← D.sheetWeight_comp 0 hc,
      whiskerRight_comp_contraction D (D.actAt_sheetWeight 0 0)]
  rw [← D.vertex_contraction, Category.assoc, Category.assoc, e]

/-- An outer weight on the first line below `ᾱ` is one on both lines above. -/
theorem outerWeight_vertexBar :
    (outerWeight D).hom ▷ D.T ≫ D.vertexBar =
      D.vertexBar ≫ (outerWeight D).hom ▷ D.T ≫ D.T ◁ (outerWeight D).hom := by
  have e₁ : (D.sheetWeight 1).inv ▷ D.T ≫ D.vertexBar =
      D.vertexBar ≫ D.T ◁ (D.sheetWeight 1).inv := by
    rw [← cancel_epi ((D.sheetWeight 1).hom ▷ D.T), ← comp_whiskerRight_assoc, Iso.hom_inv_id,
      id_whiskerRight, Category.id_comp, reassoc_of% sheetSecond_vertexBar_fst D,
      ← MonoidalCategory.whiskerLeft_comp]
    simp
  have e₂ : D.vertexBar ≫ (outerWeight D).hom ▷ D.T ≫ D.T ◁ (outerWeight D).hom =
      D.vertexBar ≫ D.T ◁ (D.sheetWeight 1).inv ≫ D.leftWeight.hom ▷ D.T := by
    simp only [outerWeight, Iso.trans_hom, Iso.symm_hom, MonoidalCategory.whiskerLeft_comp,
      comp_whiskerRight, Category.assoc]
    rw [← whisker_exchange_assoc (f := (D.sheetWeight 1).inv), ← whisker_exchange_assoc,
      reassoc_of% vertexBar_sheetSecond D, ← whisker_exchange (f := (D.sheetWeight 1).inv),
      ← whisker_exchange_assoc (f := D.leftWeight.hom), ← comp_whiskerRight,
      ← whisker_exchange_assoc (f := (D.sheetWeight 1).hom), leftWeight_sheetWeight_inv,
      ← comp_whiskerRight, Iso.hom_inv_id_assoc]
  rw [e₂, ← reassoc_of% e₁, ← leftWeight_vertexBar, ← comp_whiskerRight_assoc]
  simp [outerWeight, leftWeight_sheetWeight_inv]

/-- An inverse outer weight on the second line below `α` is one on each of the first lines. -/
theorem outerWeightInv_vertex :
    D.T ◁ (outerWeight D).inv ≫ D.vertex =
      (outerWeight D).hom ▷ D.T ≫ D.vertex ≫ (outerWeight D).inv ▷ D.T := by
  have el : D.vertex ≫ D.leftWeight.inv ▷ D.T = D.leftWeight.inv ▷ D.T ≫ D.vertex := by
    rw [← cancel_epi (D.leftWeight.hom ▷ D.T), reassoc_of% leftWeight_vertex D,
      ← comp_whiskerRight, ← comp_whiskerRight_assoc]
    simp
  have es : (D.sheetWeight 1).inv ▷ D.T ≫ D.vertex = D.T ◁ D.leftWeight.inv ≫ D.vertex := by
    rw [← cancel_epi ((D.sheetWeight 1).hom ▷ D.T), ← comp_whiskerRight_assoc, Iso.hom_inv_id,
      id_whiskerRight, Category.id_comp, ← whisker_exchange_assoc, sheetSecond_vertex,
      ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
      Category.id_comp]
  have ec : D.leftWeight.hom ≫ (D.sheetWeight 1).inv ≫ D.leftWeight.inv =
      (D.sheetWeight 1).inv := by
    rw [← Category.assoc, leftWeight_sheetWeight_inv, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  simp only [outerWeight, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom,
    MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [← reassoc_of% sheetSecond_vertex_snd D, el, ← whisker_exchange_assoc,
    ← whisker_exchange_assoc, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, Category.assoc,
    ec, es]

/-- The ratio of the sheets on the second line above `ᾱ`. -/
theorem vertexBar_sheetRatio :
    D.vertexBar ≫ D.T ◁ (sheetRatio D).hom =
      (sheetRatio D).hom ▷ D.T ≫ D.T ◁ (outerWeight D).hom ≫ D.vertexBar := by
  have e₀ : D.vertexBar ≫ D.T ◁ (D.sheetWeight 0).inv =
      D.T ◁ (D.sheetWeight 1).inv ≫ D.vertexBar := by
    rw [← cancel_epi (D.T ◁ (D.sheetWeight 1).hom), reassoc_of% sheetSecond_vertexBar D,
      ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp_assoc]
    simp
  have e₂ : (D.sheetWeight 0).inv ▷ D.T ≫ D.T ◁ D.leftWeight.hom ≫ D.vertexBar = D.vertexBar := by
    rw [← sheetFirst_vertexBar_below, ← comp_whiskerRight_assoc]; simp
  simp only [sheetRatio, outerWeight, Iso.trans_hom, Iso.symm_hom, leftWeight_sheetWeight_inv,
    MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [← reassoc_of% sheetSecond_vertexBar_fst D, e₀, ← whisker_exchange_assoc
    (f := (D.sheetWeight 0).inv), e₂, ← whisker_exchange_assoc]

/-- The inverse ratio on the second line below `α` passes as the ratio and an outer weight. -/
theorem sheetRatioInv_vertex :
    D.T ◁ (sheetRatio D).inv ≫ D.vertex ≫ (sheetRatio D).hom ▷ D.T ≫
      D.T ◁ (outerWeight D).hom = D.vertex := by
  have e₁ : D.vertex ≫ (D.sheetWeight 0).inv ▷ D.T ≫ D.T ◁ D.leftWeight.hom = D.vertex := by
    rw [← whisker_exchange, reassoc_of% vertex_sheetFirst D, ← comp_whiskerRight]; simp
  simp only [sheetRatio, outerWeight, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [← reassoc_of% sheetSecond_vertex_snd D]
  simp only [← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [reassoc_of% e₁, reassoc_of% sheetFirst_vertex D, ← MonoidalCategory.whiskerLeft_comp]
  simp

end FieldTheoryResults.Orbifold

end
