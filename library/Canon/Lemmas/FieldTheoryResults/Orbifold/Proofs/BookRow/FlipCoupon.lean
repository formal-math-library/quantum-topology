/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Pipe.VertexSlides
import Canon.Lemmas.DefectTQFT.Orbifold.Average.BubbleLaws

/-!
# The coupon of a flip whose pair is turned

A weighted vertex has its powers of `ψ` at the diagonals `02`, `13` of a plain flip.  When the pair
of a flip is turned to one side its diagonals are `03`, `12`: the coupon takes the quotient of the
weights of the left and the first region along on the legs that are not turned.  The weights of
the regions move through the vertices by the laws of the multimodules.

## Main definitions

* `FieldTheoryResults.Orbifold.turnWeight`: the quotient of the two weights.
* `FieldTheoryResults.Orbifold.sideVertex`, `sideVertexBar`: the coupons of turned flips.

## Main results

* `FieldTheoryResults.Orbifold.leftWeight_vertex`, `sheetFirst_vertex`, `sheetSecond_vertex`, and the five
  laws at `ᾱ`: the moves of the weights.
-/

open CategoryTheory MonoidalCategory BraidedCategory DefectTQFT DefectTQFT.SpecialOrbifoldDatum

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

/-- The weight of the left region against that of the first sheet. -/
def turnWeight : D.T ≅ D.T :=
  D.leftWeight ≪≫ (D.sheetWeight 0).symm

/-- **The coupon of a turned flip of negative sign**: `α` with `ψ` on `03` and `12`. -/
def sideVertex : D.T ⊗ D.T ⟶ D.T ⊗ D.T :=
  D.T ◁ (turnWeight D).inv ≫ D.vertex ≫ (turnWeight D).hom ▷ D.T

/-- **The coupon of a turned flip of positive sign**: `ᾱ` with `ψ` on `03` and `12`. -/
def sideVertexBar : D.T ⊗ D.T ⟶ D.T ⊗ D.T :=
  (turnWeight D).hom ▷ D.T ≫ D.vertexBar ≫ D.T ◁ (turnWeight D).inv

/-- The left weight passes `α` on the first line. -/
theorem leftWeight_vertex :
    D.leftWeight.hom ▷ D.T ≫ D.vertex = D.vertex ≫ D.leftWeight.hom ▷ D.T := by
  simp only [SpecialOrbifoldDatum.vertex, Category.assoc]
  rw [← comp_whiskerRight_assoc, D.leftWeight_sheetWeight, comp_whiskerRight_assoc,
    reassoc_of% D.alpha_leftWeight, ← comp_whiskerRight, D.leftWeight_sheetWeight,
    comp_whiskerRight]

/-- The weight of the first sheet of the second line passes `α` to the second sheet. -/
theorem sheetFirst_vertex :
    D.T ◁ (D.sheetWeight 0).hom ≫ D.vertex = D.vertex ≫ D.T ◁ (D.sheetWeight 1).hom := by
  simp only [SpecialOrbifoldDatum.vertex, Category.assoc]
  rw [whisker_exchange_assoc, reassoc_of% D.alpha_sheetWeight_second, whisker_exchange]

/-- The weight of the second sheet of the first line is that of the left of the second. -/
theorem sheetSecond_vertex :
    (D.sheetWeight 1).hom ▷ D.T ≫ D.vertex = D.T ◁ D.leftWeight.hom ≫ D.vertex :=
  D.sheetWeight_comp 1 D.contraction_vertex

/-- The left weight passes `ᾱ` on the first line. -/
theorem leftWeight_vertexBar :
    D.leftWeight.hom ▷ D.T ≫ D.vertexBar = D.vertexBar ≫ D.leftWeight.hom ▷ D.T := by
  have e : D.leftWeight.hom ▷ D.T ≫ D.alphaBar = D.alphaBar ≫ D.leftWeight.hom ▷ D.T := by
    have h := actLeftBy_naturality D.alphaBar_left.symm D.psi.hom
    rwa [actLeftBy_actFirstLeft] at h
  simp only [SpecialOrbifoldDatum.vertexBar, Category.assoc]
  rw [← comp_whiskerRight_assoc, D.leftWeight_sheetWeight, comp_whiskerRight_assoc,
    reassoc_of% e, ← comp_whiskerRight, D.leftWeight_sheetWeight, comp_whiskerRight]

/-- The weight of the first sheet of the second line passes `ᾱ` to the first line. -/
theorem sheetFirst_vertexBar :
    D.T ◁ (D.sheetWeight 0).hom ≫ D.vertexBar = D.vertexBar ≫ (D.sheetWeight 0).hom ▷ D.T := by
  have e : D.T ◁ (D.sheetWeight 0).hom ≫ D.alphaBar =
      D.alphaBar ≫ (D.sheetWeight 0).hom ▷ D.T := by
    have h := actRightBy_naturality D.alphaBar_right_first.symm D.psi.hom
    rwa [actRightBy_actSecondRight, actRightBy_actFirstRight] at h
  simp only [SpecialOrbifoldDatum.vertexBar, Category.assoc]
  rw [whisker_exchange_assoc, reassoc_of% e, ← comp_whiskerRight, sheetWeight_comm D 0 1,
    comp_whiskerRight]

/-- The weight of the second sheet of the second line passes `ᾱ` to the first sheet. -/
theorem sheetSecond_vertexBar :
    D.T ◁ (D.sheetWeight 1).hom ≫ D.vertexBar = D.vertexBar ≫ D.T ◁ (D.sheetWeight 0).hom := by
  have e : D.T ◁ (D.sheetWeight 1).hom ≫ D.alphaBar =
      D.alphaBar ≫ D.T ◁ (D.sheetWeight 0).hom := by
    have h := actRightBy_naturality D.alphaBar_right_second.symm D.psi.hom
    rwa [actRightBy_actSecondRight, actRightBy_actSecondRight] at h
  simp only [SpecialOrbifoldDatum.vertexBar, Category.assoc]
  rw [whisker_exchange_assoc, reassoc_of% e, whisker_exchange]

/-- The weight of the first sheet of the first line below `ᾱ` is that of the left of the second. -/
theorem sheetFirst_vertexBar_below :
    (D.sheetWeight 0).hom ▷ D.T ≫ D.vertexBar = D.T ◁ D.leftWeight.hom ≫ D.vertexBar :=
  D.sheetWeight_comp 0 D.contraction_vertexBar

/-- The left weight of the second line above `ᾱ` is that of the second sheet of the first. -/
theorem vertexBar_sheetSecond :
    D.vertexBar ≫ D.T ◁ D.leftWeight.hom = D.vertexBar ≫ (D.sheetWeight 1).hom ▷ D.T := by
  have hc : contraction (D.actAt 1) D.bimodule.actLeft ≫
      contraction (D.actAt 1) D.bimodule.actLeft = contraction (D.actAt 1) D.bimodule.actLeft :=
    contraction_comp D.comul_mul (D.actAt_one 1) (D.actAt_mul 1)
      (D.contraction_actAt_balanced 1 D.bimodule.mul_actLeft)
  have e : contraction (D.actAt 1) D.bimodule.actLeft ≫ D.T ◁ D.leftWeight.hom =
      contraction (D.actAt 1) D.bimodule.actLeft ≫ (D.sheetWeight 1).hom ▷ D.T := by
    rw [← whiskerLeft_comp_contraction D D.actLeft_leftWeight, ← D.sheetWeight_comp 1 hc,
      whiskerRight_comp_contraction D (D.actAt_sheetWeight 1 1)]
  rw [← D.vertexBar_contraction, Category.assoc, Category.assoc, e]

end FieldTheoryResults.Orbifold

end
