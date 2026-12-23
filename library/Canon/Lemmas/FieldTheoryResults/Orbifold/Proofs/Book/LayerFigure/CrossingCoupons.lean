/-
The coupons of the crossings of a layer.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.GapFlip
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Weights.PageCoupons

/-!
# The coupons at the crossings of a layer

The line round a region crosses the outer line of a triangle by the coupon of the tetrahedron
under its corner.  The unit of `ψ` at each edge from the pole and the two at the edge to the new
vertex make this coupon a weighted vertex, the coupon of a turned flip, or one of them with a
weight of the crossing line.  So each is a crossing of the rest row up to weights of the line
and of the crossed strand.

## Main results

* `FieldTheoryResults.Orbifold.vertexBar_outerWeight`, `sideVertexBar_eq`: a vertex back and outer weights.
* `FieldTheoryResults.Orbifold.leftTurn_vertex_eq`: a weighted vertex turned to the left.
* `FieldTheoryResults.Orbifold.datumCoupon_farRimBelow`, `datumCoupon_nearRimBelow`,
  `datumCoupon_nearRimAbove`, `datumCoupon_farRimAbove`: the coupons at the rims.
-/

open CategoryTheory MonoidalCategory BraidedCategory DefectTQFT DefectTQFT.SpecialOrbifoldDatum
open DefectTQFT.SurgeryHQFT (cupPair capPair)

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

/-- The two quotients of weights of a line commute. -/
theorem outerWeight_sheetRatio :
    (sheetRatio D).hom ≫ (outerWeight D).hom = (outerWeight D).hom ≫ (sheetRatio D).hom := by
  have e : (D.sheetWeight 0).inv ≫ (D.sheetWeight 1).inv =
      (D.sheetWeight 1).inv ≫ (D.sheetWeight 0).inv := by
    rw [← cancel_epi (D.sheetWeight 0).hom, Iso.hom_inv_id_assoc,
      ← cancel_epi (D.sheetWeight 1).hom, ← reassoc_of% sheetWeight_comm D 0 1]
    simp
  simp only [sheetRatio, outerWeight, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id_assoc]
  rw [← reassoc_of% leftWeight_sheetWeight_inv D 0, ← reassoc_of% D.leftWeight_sheetWeight 1, e,
    Iso.hom_inv_id_assoc]

/-- An outer weight on the second line below `ᾱ` against one on the first above. -/
theorem vertexBar_outerWeight :
    D.T ◁ (outerWeight D).hom ≫ D.vertexBar ≫ (outerWeight D).inv ▷ D.T =
      (turnWeight D).inv ▷ D.T ≫ D.vertexBar ≫ D.T ◁ (turnWeight D).hom := by
  let a := outerWeight D
  let r := sheetRatio D
  have ea : a.inv ▷ D.T ≫ D.vertexBar = D.vertexBar ≫ a.inv ▷ D.T ≫ D.T ◁ a.inv := by
    rw [← cancel_epi (a.hom ▷ D.T), ← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight,
      Category.id_comp, reassoc_of% outerWeight_vertexBar D, whisker_exchange_assoc]
    simp [a]
  have ht : (turnWeight D).hom = a.hom ≫ r.hom ∧ (turnWeight D).inv = r.inv ≫ a.inv := by
    simp [turnWeight_eq, a, r]
  symm
  calc
    _ = r.inv ▷ D.T ≫ (a.inv ▷ D.T ≫ D.vertexBar) ≫ D.T ◁ a.hom ≫ D.T ◁ r.hom := by
      simp [ht.1, ht.2]
    _ = r.inv ▷ D.T ≫ D.vertexBar ≫ D.T ◁ r.hom ≫ a.inv ▷ D.T := by
      rw [ea]
      simp only [Category.assoc]
      rw [← MonoidalCategory.whiskerLeft_comp_assoc D.T a.inv, a.inv_hom_id,
        MonoidalCategory.whiskerLeft_id, Category.id_comp, ← whisker_exchange]
    _ = _ := by
      rw [reassoc_of% vertexBar_sheetRatio D, ← comp_whiskerRight_assoc]
      simp [a, r]

/-- **The coupon of a turned flip of positive sign** by outer weights. -/
theorem sideVertexBar_eq :
    sideVertexBar D =
      D.T ◁ (outerWeight D).inv ≫ D.vertexBar ≫ (outerWeight D).hom ▷ D.T := by
  have e : D.vertexBar = D.T ◁ (outerWeight D).hom ≫ sideVertexBar D ≫
      (outerWeight D).inv ▷ D.T := by
    simp only [sideVertexBar, Category.assoc]
    rw [whisker_exchange, whisker_exchange_assoc, reassoc_of% vertexBar_outerWeight D,
      ← comp_whiskerRight_assoc, ← MonoidalCategory.whiskerLeft_comp]
    simp
  conv_rhs => rw [e]
  simp

attribute [local instance] linePairing

/-- **A weighted vertex turned to the left** is the crossing back of a dual line, between weights
of the crossing line. -/
theorem leftTurn_vertex_eq :
    leftTurn θ D.T D.vertex =
      ((turnWeight D).hom ≫ (turnWeight D).hom) ▷ (D.Tᘁ : C) ≫
        dualStrandBar D (D.sheetBimodule 1) D.vertex ≫
          (D.Tᘁ : C) ◁ ((turnWeight D).inv ≫ (turnWeight D).inv) := by
  have h := leftTurn_sideVertex_eq D
  have e : leftTurn θ D.T (sideVertex D) = (turnWeight D).inv ▷ (D.Tᘁ : C) ≫
      leftTurn θ D.T D.vertex ≫ (D.Tᘁ : C) ◁ (turnWeight D).hom :=
    turnLeft_inner (a := D.T) (b := D.T) (c := D.T) (d := D.T) _ D.vertex _ _ _
  have key : ∀ M : D.T ⊗ (D.Tᘁ : C) ⟶ (D.Tᘁ : C) ⊗ D.T,
      M = (turnWeight D).hom ▷ (D.Tᘁ : C) ≫
        ((turnWeight D).inv ▷ (D.Tᘁ : C) ≫ M ≫ (D.Tᘁ : C) ◁ (turnWeight D).hom) ≫
          (D.Tᘁ : C) ◁ (turnWeight D).inv := fun M => by simp
  refine (key (leftTurn θ D.T D.vertex)).trans ?_
  exact (congrArg (fun M : D.T ⊗ (D.Tᘁ : C) ⟶ (D.Tᘁ : C) ⊗ D.T =>
    (turnWeight D).hom ▷ (D.Tᘁ : C) ≫ M ≫ (D.Tᘁ : C) ◁ (turnWeight D).inv)
      (e.symm.trans h)).trans (by simp)

/-! ### The rims -/

/-- The coupon below at the rim next to the closing segment. -/
theorem datumCoupon_farRimBelow :
    datumCoupon D false (edgeExponent 1 2 1 + edgeExponent 1 3 1 + edgeExponent 0 1 2) =
      D.T ◁ ((D.sheetWeight 1).hom ≫ (D.sheetWeight 1).hom ≫ (turnWeight D).inv) ≫
        D.vertex := by
  have hm : edgeExponent 1 2 1 + edgeExponent 1 3 1 + edgeExponent 0 1 2 =
      edgeExponent 1 3 1 + faceEdgeExponent 3 1 1 + faceEdgeExponent 3 2 2 := by
    funext i j; revert i j; decide
  have hp : edgeExponent 0 2 1 + edgeExponent 1 3 1 =
      edgeExponent 1 3 1 + faceEdgeExponent 3 0 1 := by
    funext i j; revert i j; decide
  have hv := datumCoupon_plain D false
  rw [hp, datumCoupon_add_faceEdge] at hv
  rw [hm, datumCoupon_add_faceEdge, datumCoupon_add_faceEdge, ← cond_false D.vertexBar D.vertex,
    ← hv]
  simp [insertOnLeg, legPos, legTop, regionWeight, turnWeight, End.mul_def, pow_two]

/-- The coupon below at the other rim, back. -/
theorem datumCoupon_nearRimBelow :
    datumCoupon D true (edgeExponent 1 2 1 + edgeExponent 1 3 1) =
      D.vertexBar ≫ D.T ◁ (turnWeight D).inv := by
  have hm : edgeExponent 1 2 1 + edgeExponent 1 3 1 =
      edgeExponent 1 3 1 + faceEdgeExponent 3 1 1 := by
    funext i j; revert i j; decide
  have hp : edgeExponent 0 2 1 + edgeExponent 1 3 1 =
      edgeExponent 1 3 1 + faceEdgeExponent 3 0 1 := by
    funext i j; revert i j; decide
  have hv := datumCoupon_plain D true
  rw [hp, datumCoupon_add_faceEdge] at hv
  rw [hm, datumCoupon_add_faceEdge, ← cond_true D.vertexBar D.vertex, ← hv]
  have e : D.leftWeight.hom ≫ (turnWeight D).inv = (D.sheetWeight 0).hom := by
    simp only [turnWeight, Iso.trans_inv, Iso.symm_inv]
    rw [reassoc_of% D.leftWeight_sheetWeight 0, Iso.hom_inv_id, Category.comp_id]
  simp [insertOnLeg, legPos, legTop, regionWeight, ← MonoidalCategory.whiskerLeft_comp, e]

/-- The coupon above at the rim away from the closing segment. -/
theorem datumCoupon_nearRimAbove :
    datumCoupon D false (edgeExponent 0 2 1 + edgeExponent 1 2 1) =
      D.vertex ≫ D.T ◁ (outerWeight D).inv := by
  have hm : edgeExponent 0 2 1 + edgeExponent 1 2 1 =
      edgeExponent 0 2 1 + faceEdgeExponent 0 2 1 := by
    funext i j; revert i j; decide
  have hp : edgeExponent 0 2 1 + edgeExponent 1 3 1 =
      edgeExponent 0 2 1 + faceEdgeExponent 0 0 1 := by
    funext i j; revert i j; decide
  have hv := datumCoupon_plain D false
  rw [hp, datumCoupon_add_faceEdge] at hv
  rw [hm, datumCoupon_add_faceEdge, ← cond_false D.vertexBar D.vertex, ← hv]
  have e : D.leftWeight.hom ≫ (outerWeight D).inv = (D.sheetWeight 1).hom := by
    simp only [outerWeight, Iso.trans_inv, Iso.symm_inv]
    rw [reassoc_of% D.leftWeight_sheetWeight 1, Iso.hom_inv_id, Category.comp_id]
  simp [insertOnLeg, legPos, legTop, regionWeight, ← MonoidalCategory.whiskerLeft_comp, e]

/-- The coupon above at the rim next to the closing segment, back. -/
theorem datumCoupon_farRimAbove :
    datumCoupon D true (edgeExponent 0 2 1 + edgeExponent 1 2 1) =
      D.T ◁ (outerWeight D).inv ≫ D.vertexBar := by
  have hm : edgeExponent 0 2 1 + edgeExponent 1 2 1 =
      edgeExponent 0 2 1 + faceEdgeExponent 0 2 1 := by
    funext i j; revert i j; decide
  have hp : edgeExponent 0 2 1 + edgeExponent 1 3 1 =
      edgeExponent 0 2 1 + faceEdgeExponent 0 0 1 := by
    funext i j; revert i j; decide
  have hv := datumCoupon_plain D true
  rw [hp, datumCoupon_add_faceEdge] at hv
  rw [hm, datumCoupon_add_faceEdge, ← cond_true D.vertexBar D.vertex, ← hv]
  have e : (outerWeight D).inv ≫ D.leftWeight.hom = (D.sheetWeight 1).hom := by
    simp [outerWeight]
  simp [insertOnLeg, legPos, legTop, regionWeight, ← MonoidalCategory.whiskerLeft_comp_assoc, e]

/-- Two units at the edge to the new vertex above are weights of the crossing line. -/
theorem datumCoupon_add_upright (m : Fin 4 → Fin 4 → ℕ) :
    datumCoupon D false (m + edgeExponent 2 3 2) =
      ((D.sheetWeight 0).hom ≫ (D.sheetWeight 0).hom) ▷ D.T ≫ datumCoupon D false m := by
  have hm : edgeExponent 2 3 2 = faceEdgeExponent 1 1 2 := by
    funext i j; revert i j; decide
  rw [hm, datumCoupon_add_faceEdge]
  simp [insertOnLeg, legPos, legTop, regionWeight, pow_two, End.mul_def]

end FieldTheoryResults.Orbifold

end
