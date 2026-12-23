/-
The crossings of the gaps and slots by a layer.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Closed.CornerTurns
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.RowProjection.RestLoop
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.CrossingCoupons
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.WeightedCrossings

/-!
# Gaps and slots crossed by a layer

The tetrahedra of a layer have the coupons of `ψ` once at each edge to the pole and to the new
vertex on an inner spoke, twice at the edge to the new vertex on a rim, and twice at the edge
between the pole and the new vertex.  Crossing a gap or a slot they are the crossings at rest
between weights of the line and a conjugation of the gap.

## Main definitions

* `FieldTheoryResults.Orbifold.layerGapLine`, `layerGapDual`, `layerSlotLine`, `layerSlotObject`,
  `layerSlotDual`: the crossings strand by strand, and the same back.
* `FieldTheoryResults.Orbifold.layerGapCross`, `layerSlotCross`: the crossings, and the same back.
* `FieldTheoryResults.Orbifold.gapWeight`: the weight of a gap.

## Main results

* `FieldTheoryResults.Orbifold.layerGapCross_eq`, `layerGapCrossBar_eq`: the gaps.
* `FieldTheoryResults.Orbifold.layerSlotCross_eq`, `layerSlotCrossBar_eq`: the slots.
-/

open CategoryTheory MonoidalCategory BraidedCategory DefectTQFT DefectTQFT.SpecialOrbifoldDatum

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

/-! ### The weights -/

/-- The transpose of an automorphism of a line. -/
def lineMateIso (f : D.T ≅ D.T) : (D.Tᘁ : C) ≅ (D.Tᘁ : C) where
  hom := f.homᘁ
  inv := f.invᘁ
  hom_inv_id := by rw [← comp_rightAdjointMate, Iso.inv_hom_id, rightAdjointMate_id]
  inv_hom_id := by rw [← comp_rightAdjointMate, Iso.hom_inv_id, rightAdjointMate_id]

/-- **The weight of a gap** under the layer below and the layer above. -/
def gapWeight : Fin 2 → (D.T ⊗ (D.Tᘁ : C) ≅ D.T ⊗ (D.Tᘁ : C)) :=
  ![whiskerRightIso (outerWeight D) (D.Tᘁ : C),
    whiskerLeftIso D.T (lineMateIso D (turnWeight D))]

/-- The weight of the line before a crossing; its inverse is after it. -/
def crossWeight : Fin 2 → (D.T ≅ D.T) :=
  ![turnWeight D, (outerWeight D).symm]

/-- The weight of the line before a crossing back; its inverse is after it. -/
def barWeight : Fin 2 → (D.T ≅ D.T) :=
  ![turnWeight D ≪≫ turnWeight D, Iso.refl D.T]

/-- The weight before the crossing next to the closing segment. -/
def closeWeight : Fin 2 → (D.T ⟶ D.T) :=
  ![(D.sheetWeight 1).hom ≫ (D.sheetWeight 1).hom,
    ((D.sheetWeight 0).hom ≫ (D.sheetWeight 0).hom) ≫ (outerWeight D).inv]

/-- The weight before the crossing of a gap. -/
def gapIn (i : Fin 2) (last : Bool) : D.T ⟶ D.T :=
  bif last then closeWeight D i else (crossWeight D i).hom

/-- The weight after the crossing of a gap. -/
def gapOut (i : Fin 2) (first : Bool) : D.T ⟶ D.T :=
  bif first then ![(turnWeight D).inv, 𝟙 D.T] i else (crossWeight D i).inv

/-- The weight before the crossing back of a gap. -/
def gapInBar (i : Fin 2) (first : Bool) : D.T ⟶ D.T :=
  bif first then ![(turnWeight D).hom, 𝟙 D.T] i else (barWeight D i).hom

/-- The weight after the crossing back of a gap. -/
def gapOutBar (i : Fin 2) (last : Bool) : D.T ⟶ D.T :=
  bif last then ![(turnWeight D).inv ≫ (turnWeight D).inv, (outerWeight D).inv] i
  else (barWeight D i).inv

/-! ### The crossings -/

/-- The crossing of the line of a gap by a layer, `last` saying whether the gap is at the rim next
to the closing segment. -/
def layerGapLine (i : Fin 2) (last : Bool) : D.T ⊗ D.T ⟶ D.T ⊗ D.T :=
  ![datumCoupon D false
      (bif last then edgeExponent 1 2 1 + edgeExponent 1 3 1 + edgeExponent 0 1 2
      else edgeExponent 0 2 1 + edgeExponent 1 3 1), (β_ D.T D.T).hom] i

/-- The crossing back of the line of a gap by a layer, `first` saying whether the gap is at the
other rim. -/
def layerGapLineBar (i : Fin 2) (first : Bool) : D.T ⊗ D.T ⟶ D.T ⊗ D.T :=
  ![datumCoupon D true
      (bif first then edgeExponent 1 2 1 + edgeExponent 1 3 1
      else edgeExponent 0 3 1 + edgeExponent 1 2 1), (β_ D.T D.T).inv] i

/-- The crossing of the dual line of a gap by a layer. -/
def layerGapDual (i : Fin 2) (first last : Bool) : (D.Tᘁ : C) ⊗ D.T ⟶ D.T ⊗ (D.Tᘁ : C) :=
  ![(β_ D.T (D.Tᘁ : C)).inv, rightTurn θ D.T (datumCoupon D false
      ((bif first then edgeExponent 0 2 1 + edgeExponent 1 2 1
        else edgeExponent 0 2 1 + edgeExponent 1 3 1) +
        bif last then edgeExponent 2 3 2 else 0))] i

/-- The crossing back of the dual line of a gap by a layer. -/
def layerGapDualBar (i : Fin 2) (last : Bool) : D.T ⊗ (D.Tᘁ : C) ⟶ (D.Tᘁ : C) ⊗ D.T :=
  ![(β_ D.T (D.Tᘁ : C)).hom, leftTurn θ D.T (datumCoupon D true
      (bif last then edgeExponent 0 2 1 + edgeExponent 1 2 1
      else edgeExponent 0 3 1 + edgeExponent 1 2 1))] i

/-- The crossing of the line of a slot by a layer. -/
def layerSlotLine : Fin 2 → (D.T ⊗ D.T ⟶ D.T ⊗ D.T) :=
  ![(β_ D.T D.T).inv, datumCoupon D true (edgeExponent 0 3 1 + edgeExponent 1 2 1)]

/-- The crossing back of the line of a slot by a layer. -/
def layerSlotLineBar : Fin 2 → (D.T ⊗ D.T ⟶ D.T ⊗ D.T) :=
  ![(β_ D.T D.T).hom, datumCoupon D false (edgeExponent 0 2 1 + edgeExponent 1 3 1)]

/-- The crossing of the object of a slot by a layer. -/
def layerSlotObject (S : C) : Fin 2 → (S ⊗ D.T ⟶ D.T ⊗ S) :=
  ![(β_ D.T S).inv, (β_ S D.T).hom]

/-- The crossing back of the object of a slot by a layer. -/
def layerSlotObjectBar (S : C) : Fin 2 → (D.T ⊗ S ⟶ S ⊗ D.T) :=
  ![(β_ D.T S).hom, (β_ S D.T).inv]

/-- The crossing of the dual line of a slot by a layer. -/
def layerSlotDual : Fin 2 → ((D.Tᘁ : C) ⊗ D.T ⟶ D.T ⊗ (D.Tᘁ : C)) :=
  ![rightTurn θ D.T (datumCoupon D true (edgeExponent 0 3 1 + edgeExponent 1 2 1)),
    (β_ (D.Tᘁ : C) D.T).hom]

/-- The crossing back of the dual line of a slot by a layer. -/
def layerSlotDualBar : Fin 2 → (D.T ⊗ (D.Tᘁ : C) ⟶ (D.Tᘁ : C) ⊗ D.T) :=
  ![leftTurn θ D.T (datumCoupon D false (edgeExponent 0 2 1 + edgeExponent 1 3 1)),
    (β_ (D.Tᘁ : C) D.T).inv]

/-- **The crossings of a gap by a layer**, `first` and `last` saying whether it is at a rim. -/
def layerGapCross (i : Fin 2) (first last : Bool) :
    (D.T ⊗ (D.Tᘁ : C)) ⊗ D.T ⟶ D.T ⊗ (D.T ⊗ (D.Tᘁ : C)) :=
  crossPair (layerGapLine D i last) (layerGapDual D i first last)

/-- **The crossings back of a gap by a layer.** -/
def layerGapCrossBar (i : Fin 2) (first last : Bool) :
    D.T ⊗ (D.T ⊗ (D.Tᘁ : C)) ⟶ (D.T ⊗ (D.Tᘁ : C)) ⊗ D.T :=
  crossPairBar (layerGapLineBar D i first) (layerGapDualBar D i last)

/-- **The crossings of a slot by a layer.** -/
def layerSlotCross (S : C) (i : Fin 2) : innerPipe D S ⊗ D.T ⟶ D.T ⊗ innerPipe D S :=
  crossPair (crossPair (layerSlotLine D i) (layerSlotObject D S i)) (layerSlotDual D i)

/-- **The crossings back of a slot by a layer.** -/
def layerSlotCrossBar (S : C) (i : Fin 2) : D.T ⊗ innerPipe D S ⟶ innerPipe D S ⊗ D.T :=
  crossPairBar (crossPairBar (layerSlotLineBar D i) (layerSlotObjectBar D S i))
    (layerSlotDualBar D i)

/-! ### The coupons of the gaps -/

attribute [local instance] linePairing

/-- The coupon of a turned flip below between weights of the line and turned to the right. -/
theorem rightTurn_between (x y : D.T ⟶ D.T) :
    rightTurn θ D.T (x ▷ D.T ≫ sideVertex D ≫ D.T ◁ y) =
      (D.Tᘁ : C) ◁ x ≫
        ((lineMateIso D (turnWeight D)).hom ▷ D.T ≫ transpose D.T (D.Tᘁ : C) D.vertex ≫
          D.T ◁ (lineMateIso D (turnWeight D)).inv) ≫ y ▷ (D.Tᘁ : C) := by
  have h₁ : rightTurn θ D.T (x ▷ D.T ≫ sideVertex D ≫ D.T ◁ y) =
      rightTurn θ D.T (x ▷ D.T ≫ sideVertex D) ≫ y ▷ (D.Tᘁ : C) := by
    rw [← Category.assoc]
    exact turnRight_comp_whiskerRight (a := D.T) (b := D.T) (c := D.T) (d := D.T) _ _ _ y
  have h₂ : rightTurn θ D.T (x ▷ D.T ≫ sideVertex D) =
      (D.Tᘁ : C) ◁ x ≫ rightTurn θ D.T (sideVertex D) :=
    turnRight_precomp (a := D.T) (b := D.T) (c := D.T) (d := D.T) _ _ _ x
  rw [h₁, h₂, rightTurn_sideVertex_eq]
  exact (Category.assoc _ _ _).trans rfl

/-- The coupon below at a gap. -/
theorem gapCoupon_below (last : Bool) :
    datumCoupon D false (bif last then edgeExponent 1 2 1 + edgeExponent 1 3 1 + edgeExponent 0 1 2
        else edgeExponent 0 2 1 + edgeExponent 1 3 1) =
      D.T ◁ gapIn D 0 last ≫
        ((outerWeight D).hom ▷ D.T ≫ D.vertex ≫ D.T ◁ (outerWeight D).inv) ≫
          (crossWeight D 0).inv ▷ D.T := by
  rw [← sideVertex_eq, sideVertex]
  cases last
  · simp [gapIn, crossWeight, datumCoupon_plain]
  · simp [gapIn, crossWeight, closeWeight, datumCoupon_farRimBelow]

/-- The coupon below at a gap, back. -/
theorem gapCouponBar_below (first : Bool) :
    datumCoupon D true (bif first then edgeExponent 1 2 1 + edgeExponent 1 3 1
        else edgeExponent 0 3 1 + edgeExponent 1 2 1) =
      gapInBar D 0 first ▷ D.T ≫
        (D.T ◁ (outerWeight D).hom ≫ D.vertexBar ≫ (outerWeight D).inv ▷ D.T) ≫
          D.T ◁ (barWeight D 0).inv := by
  rw [vertexBar_outerWeight]
  cases first
  · simp [gapInBar, barWeight, datumCoupon_side, sideVertexBar]
  · simp [gapInBar, barWeight, datumCoupon_nearRimBelow]

/-- The coupon above at a gap. -/
theorem gapCoupon_above (first last : Bool) :
    datumCoupon D false ((bif first then edgeExponent 0 2 1 + edgeExponent 1 2 1
        else edgeExponent 0 2 1 + edgeExponent 1 3 1) +
        bif last then edgeExponent 2 3 2 else 0) =
      gapIn D 1 last ▷ D.T ≫ sideVertex D ≫ D.T ◁ gapOut D 1 first := by
  cases first <;> cases last <;>
    simp [gapIn, gapOut, crossWeight, closeWeight, sideVertex_eq, datumCoupon_plain,
      datumCoupon_nearRimAbove, datumCoupon_add_upright, ← MonoidalCategory.whiskerLeft_comp]

/-- The coupon above at a gap, back. -/
theorem gapCouponBar_above (last : Bool) :
    datumCoupon D true (bif last then edgeExponent 0 2 1 + edgeExponent 1 2 1
        else edgeExponent 0 3 1 + edgeExponent 1 2 1) =
      sideVertexBar D ≫ gapOutBar D 1 last ▷ D.T := by
  cases last
  · simp [gapOutBar, barWeight, datumCoupon_side]
  · simp [gapOutBar, datumCoupon_farRimAbove, sideVertexBar_eq, ← comp_whiskerRight]

/-! ### Gaps and slots -/

/-- **A gap crossed by a layer** is the gap at rest between weights. -/
theorem layerGapCross_eq (i : Fin 2) (first last : Bool) :
    layerGapCross D i first last = (D.T ⊗ (D.Tᘁ : C)) ◁ gapIn D i last ≫
      ((gapWeight D i).hom ▷ D.T ≫ gapRestCross D i ≫ D.T ◁ (gapWeight D i).inv) ≫
        gapOut D i first ▷ (D.T ⊗ (D.Tᘁ : C)) := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · have e : gapOut D 0 first = (crossWeight D 0).inv := by
      cases first <;> simp [gapOut, crossWeight]
    simp only [layerGapCross, layerGapLine, layerGapDual, Matrix.cons_val_zero, gapCoupon_below]
    rw [crossPair_pass_right (braiding_inv_naturality_right _ _),
      crossPair_conj_left, e]
    simp [gapWeight, gapRestCross]
  · simp only [layerGapCross, layerGapLine, layerGapDual, Matrix.cons_val_one,
      Matrix.cons_val_zero, gapCoupon_above]
    erw [rightTurn_between]
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [crossPair_pass_left (braiding_naturality_right _ _), crossPair_conj_right]
    simp [gapWeight, gapRestCross]

/-- **A gap crossed back by a layer** is the gap at rest between weights. -/
theorem layerGapCrossBar_eq (i : Fin 2) (first last : Bool) :
    layerGapCrossBar D i first last = gapInBar D i first ▷ (D.T ⊗ (D.Tᘁ : C)) ≫
      (D.T ◁ (gapWeight D i).hom ≫ gapRestCrossBar D i ≫ (gapWeight D i).inv ▷ D.T) ≫
        (D.T ⊗ (D.Tᘁ : C)) ◁ gapOutBar D i last := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · have e : gapOutBar D 0 last = (barWeight D 0).inv := by
      cases last <;> simp [gapOutBar, barWeight]
    simp only [layerGapCrossBar, layerGapLineBar, layerGapDualBar, Matrix.cons_val_zero,
      gapCouponBar_below]
    rw [crossPairBar_pass_right (braiding_naturality_left _ _), crossPairBar_conj_left, e]
    simp [gapWeight, gapRestCrossBar]
  · have e : gapInBar D 1 first = 𝟙 D.T := by
      cases first <;> simp [gapInBar, barWeight]
    have h : leftTurn θ D.T (sideVertexBar D ≫ gapOutBar D 1 last ▷ D.T) =
        𝟙 D.T ▷ (D.Tᘁ : C) ≫
          (D.T ◁ (lineMateIso D (turnWeight D)).hom ≫
            dualStrandBar D (D.sheetBimodule 0) D.vertexBar ≫
              (lineMateIso D (turnWeight D)).inv ▷ D.T) ≫
            (D.Tᘁ : C) ◁ gapOutBar D 1 last := by
      rw [id_whiskerRight, Category.id_comp]
      refine (turnLeft_comp_whiskerLeft (a := D.T) (b := D.T) (c := D.T) (d := D.T)
        (sideVertexBar D) _ _ (gapOutBar D 1 last)).trans ?_
      exact congrArg (· ≫ (D.Tᘁ : C) ◁ gapOutBar D 1 last) (leftTurn_sideVertexBar_eq D)
    simp only [layerGapCrossBar, layerGapLineBar, layerGapDualBar, Matrix.cons_val_one,
      Matrix.cons_val_zero, gapCouponBar_above]
    erw [h]
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [crossPairBar_pass_left (by simp), crossPairBar_conj_right, e]
    simp [gapWeight, gapRestCrossBar]

/-- **A slot crossed by a layer** is the slot at rest between weights. -/
theorem layerSlotCross_eq (S : C) (i : Fin 2) :
    layerSlotCross D S i = innerPipe D S ◁ (crossWeight D i).hom ≫ slotRestCross D S i ≫
      (crossWeight D i).inv ▷ innerPipe D S := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · simp only [layerSlotCross, layerSlotLine, layerSlotObject, layerSlotDual,
      Matrix.cons_val_zero, datumCoupon_side, cond_true]
    erw [rightTurn_sideVertexBar_eq]
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [crossPair_pass_left (crossPair_pass (braiding_inv_naturality_right _ _)
      (braiding_inv_naturality_right _ _))]
    simp [slotRestCross, crossWeight]
  · simp only [layerSlotCross, layerSlotLine, layerSlotObject, layerSlotDual,
      Matrix.cons_val_one, Matrix.cons_val_zero, datumCoupon_side,
      cond_true, sideVertexBar_eq]
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [crossPair_pass_right (braiding_naturality_right _ _),
      crossPair_pass_right (braiding_naturality_right _ _)]
    simp [slotRestCross, crossWeight]

/-- **A slot crossed back by a layer** is the slot at rest between weights. -/
theorem layerSlotCrossBar_eq (S : C) (i : Fin 2) :
    layerSlotCrossBar D S i = (barWeight D i).hom ▷ innerPipe D S ≫ slotRestCrossBar D S i ≫
      innerPipe D S ◁ (barWeight D i).inv := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · simp only [layerSlotCrossBar, layerSlotLineBar, layerSlotObjectBar, layerSlotDualBar,
      Matrix.cons_val_zero, datumCoupon_plain, cond_false]
    erw [leftTurn_vertex_eq]
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [crossPairBar_pass_left (crossPairBar_pass (braiding_naturality_left _ _)
      (braiding_naturality_left _ _))]
    simp [slotRestCrossBar, barWeight]
  · simp only [layerSlotCrossBar, layerSlotLineBar, layerSlotObjectBar, layerSlotDualBar,
      Matrix.cons_val_one, Matrix.cons_val_zero, datumCoupon_plain,
      cond_false]
    simp [slotRestCrossBar, barWeight]

end FieldTheoryResults.Orbifold

end
