/-
Elements of the algebra that slide along the six regions at a vertex.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Average.BubbleLaws

/-!
# The six regions at a vertex

A tetrahedron `a < b < c < d` has six edges and each is a region bounded by two of the four legs
of its vertex `α` or `ᾱ`: the lines `abd`, `bcd` on one side and `acd`, `abc` on the other.  An
element of `A` acting on one of the two legs of an edge acts on the other leg instead; so a
weight may sit at either place.

## Main results

* `FieldTheoryResults.Orbifold.alpha_edge_ab` and its five partners: the regions at `α`.
* `FieldTheoryResults.Orbifold.alphaBar_edge_ab` and its five partners: the regions at `ᾱ`.
-/

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

open CategoryTheory MonoidalCategory DefectTQFT DefectTQFT.SpecialOrbifoldDatum

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)
  (g : D.A ⟶ D.A)

/-- At `α` the edge `ad`, left of both first legs. -/
@[reassoc]
theorem alpha_edge_ad :
    actLeftBy D.bimodule.actLeft g ▷ D.T ≫ D.alpha =
      D.alpha ≫ actLeftBy D.bimodule.actLeft g ▷ D.T := by
  have h := actLeftBy_naturality D.alpha_left.symm g
  rwa [actLeftBy_actFirstLeft] at h

/-- At `α` the edge `ab`, from the first incoming to the second outgoing leg. -/
@[reassoc]
theorem alpha_edge_ab :
    actRightBy (D.actAt 0) g ▷ D.T ≫ D.alpha =
      D.alpha ≫ D.T ◁ actRightBy (D.actAt 0) g := by
  have h := actRightBy_naturality D.alpha_right_first.symm g
  rwa [actRightBy_actFirstRight, actRightBy_actSecondRight] at h

/-- At `α` the edge `bc`, between the second legs. -/
@[reassoc]
theorem alpha_edge_bc :
    D.T ◁ actRightBy (D.actAt 0) g ≫ D.alpha =
      D.alpha ≫ D.T ◁ actRightBy (D.actAt 1) g := by
  have h := actRightBy_naturality D.alpha_right_second.symm g
  rwa [actRightBy_actSecondRight, actRightBy_actSecondRight] at h

/-- At `α` the edge `cd`, from the second incoming to the first outgoing leg. -/
@[reassoc]
theorem alpha_edge_cd :
    D.T ◁ actRightBy (D.actAt 1) g ≫ D.alpha =
      D.alpha ≫ actRightBy (D.actAt 1) g ▷ D.T := by
  have h := actRightBy_naturality D.alpha_right_third.symm g
  rwa [actRightBy_actFirstRight, actRightBy_actSecondRight] at h

/-- At `α` the edge `bd`, between the incoming legs. -/
@[reassoc]
theorem alpha_edge_bd :
    actRightBy (D.actAt 1) g ▷ D.T ≫ D.alpha =
      D.T ◁ actLeftBy D.bimodule.actLeft g ≫ D.alpha :=
  D.alpha_isBalanced.actRightBy_eq g

/-- At `α` the edge `ac`, between the outgoing legs, for a central element. -/
@[reassoc]
theorem alpha_edge_ac {g : D.A ⟶ D.A} (hg : IsCentralEnd g) :
    D.alpha ≫ actRightBy (D.actAt 0) g ▷ D.T =
      D.alpha ≫ D.T ◁ actLeftBy D.bimodule.actLeft g := by
  have e : D.alpha ≫ contraction (D.actAt 0) D.bimodule.actLeft = D.alpha := D.alpha_contraction
  rw [← e, Category.assoc, Category.assoc,
    contraction_actRightBy (D.actAt_mul 0) D.bimodule.mul_actLeft hg]

/-- At `ᾱ` the edge `ad`, left of both first legs. -/
@[reassoc]
theorem alphaBar_edge_ad :
    actLeftBy D.bimodule.actLeft g ▷ D.T ≫ D.alphaBar =
      D.alphaBar ≫ actLeftBy D.bimodule.actLeft g ▷ D.T := by
  have h := actLeftBy_naturality D.alphaBar_left.symm g
  rwa [actLeftBy_actFirstLeft] at h

/-- At `ᾱ` the edge `ab`, from the second incoming to the first outgoing leg. -/
@[reassoc]
theorem alphaBar_edge_ab :
    D.T ◁ actRightBy (D.actAt 0) g ≫ D.alphaBar =
      D.alphaBar ≫ actRightBy (D.actAt 0) g ▷ D.T := by
  have h := actRightBy_naturality D.alphaBar_right_first.symm g
  rwa [actRightBy_actSecondRight, actRightBy_actFirstRight] at h

/-- At `ᾱ` the edge `bc`, between the second legs. -/
@[reassoc]
theorem alphaBar_edge_bc :
    D.T ◁ actRightBy (D.actAt 1) g ≫ D.alphaBar =
      D.alphaBar ≫ D.T ◁ actRightBy (D.actAt 0) g := by
  have h := actRightBy_naturality D.alphaBar_right_second.symm g
  rwa [actRightBy_actSecondRight, actRightBy_actSecondRight] at h

/-- At `ᾱ` the edge `cd`, from the first incoming to the second outgoing leg. -/
@[reassoc]
theorem alphaBar_edge_cd :
    actRightBy (D.actAt 1) g ▷ D.T ≫ D.alphaBar =
      D.alphaBar ≫ D.T ◁ actRightBy (D.actAt 1) g := by
  have h := actRightBy_naturality D.alphaBar_right_third.symm g
  rwa [actRightBy_actFirstRight, actRightBy_actSecondRight] at h

/-- At `ᾱ` the edge `ac`, between the incoming legs. -/
@[reassoc]
theorem alphaBar_edge_ac :
    actRightBy (D.actAt 0) g ▷ D.T ≫ D.alphaBar =
      D.T ◁ actLeftBy D.bimodule.actLeft g ≫ D.alphaBar :=
  D.alphaBar_isBalanced.actRightBy_eq g

/-- At `ᾱ` the edge `bd`, between the outgoing legs, for a central element. -/
@[reassoc]
theorem alphaBar_edge_bd {g : D.A ⟶ D.A} (hg : IsCentralEnd g) :
    D.alphaBar ≫ actRightBy (D.actAt 1) g ▷ D.T =
      D.alphaBar ≫ D.T ◁ actLeftBy D.bimodule.actLeft g := by
  have e : D.alphaBar ≫ contraction (D.actAt 1) D.bimodule.actLeft = D.alphaBar :=
    D.alphaBar_contraction
  rw [← e, Category.assoc, Category.assoc,
    contraction_actRightBy (D.actAt_mul 1) D.bimodule.mul_actLeft hg]

end FieldTheoryResults.Orbifold

end
