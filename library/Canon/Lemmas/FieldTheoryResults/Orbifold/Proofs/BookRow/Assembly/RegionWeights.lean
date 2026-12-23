/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.RowProjection.RegionAny
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.GapLines
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Pipe.WeightLinear
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.LayerLoop

/-!
# The weights of a region

Up to the weights of the two layers and one weight of a first sheet at each gap, the turned flips
of a block with the weights of the segments of its window are the flips of a block.  So an
operator between the weights of the layers that consists of two loops at rest, behind the
contractions of the gaps, goes to an operator of the region that the segments of its window
carry to a morphism of `C_A`.

## Main definitions

* `FieldTheoryResults.Orbifold.restContraction`: the contractions at the gaps of a block at rest.
* `FieldTheoryResults.Orbifold.regionCoupon`: the coupon of a region of a coupon at rest.
* `FieldTheoryResults.Orbifold.layeredOp`, `layeredRegionOp`, `layeredWindowOp`: two loops round a coupon
  between the weights of the layers, on a block, on its region and on the pipes of its window.

## Main results

* `FieldTheoryResults.Orbifold.turnedFlip_regionSides`: the turned flips with the weights of the segments.
* `FieldTheoryResults.Orbifold.layeredOp_turnedFlip`: the operator on the block goes to that on the region.
* `FieldTheoryResults.Orbifold.layeredRegionOp_segmentsMap`: which goes to that on the pipes.
-/

open CategoryTheory MonoidalCategory BraidedCategory Autonomous
open DefectTQFT DefectTQFT.SpecialOrbifoldDatum
open DefectTQFT.SpecialOrbifoldDatum.CrossingObject (comp_fst)

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

attribute [local instance] linePairing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

/-! ### Maps at the gaps of a block -/

/-- One map at each gap of a block at rest. -/
def gapsEndo : ∀ {n : ℕ} (S : Fin n → C),
    (D.T ⊗ (D.Tᘁ : C) ⟶ D.T ⊗ (D.Tᘁ : C)) → (restBlock D S ⟶ restBlock D S)
  | 0, _, f => f
  | _ + 1, S, f => f ⊗ₘ (innerPipe D (S 0) ◁ gapsEndo (fun s => S s.succ) f)

/-- Maps at the gaps compose gap by gap. -/
theorem gapsEndo_comp : ∀ {n : ℕ} (S : Fin n → C)
    (f g : D.T ⊗ (D.Tᘁ : C) ⟶ D.T ⊗ (D.Tᘁ : C)),
    gapsEndo D S f ≫ gapsEndo D S g = gapsEndo D S (f ≫ g)
  | 0, _, _, _ => rfl
  | _ + 1, S, f, g => by
    change (_ ⊗ₘ _) ≫ (_ ⊗ₘ _) = _ ⊗ₘ _
    rw [tensorHom_comp_tensorHom, ← MonoidalCategory.whiskerLeft_comp,
      gapsEndo_comp (fun s => S s.succ)]

/-- Nothing at the gaps. -/
theorem gapsEndo_id : ∀ {n : ℕ} (S : Fin n → C), gapsEndo D S (𝟙 _) = 𝟙 _
  | 0, _ => rfl
  | _ + 1, S => by
    change _ ⊗ₘ _ = _
    rw [gapsEndo_id (fun s => S s.succ), MonoidalCategory.whiskerLeft_id]
    exact id_tensorHom_id _ _

/-- Maps at the gaps pass a line when they pass it at each gap. -/
theorem gapsEndo_cross : ∀ {n : ℕ} (S : Fin n → C) {f : D.T ⊗ (D.Tᘁ : C) ⟶ D.T ⊗ (D.Tᘁ : C)}
    {i : Fin 2}, f ▷ D.T ≫ gapRestCross D i = gapRestCross D i ≫ D.T ◁ f →
      gapsEndo D S f ▷ D.T ≫ restCross D S i = restCross D S i ≫ D.T ◁ gapsEndo D S f
  | 0, _, _, _, h => h
  | _ + 1, S, f, i, h => by
    have n := crossPair_natural (f := 𝟙 (innerPipe D (S 0))) (a := slotRestCross D (S 0) i)
      (a' := slotRestCross D (S 0) i) (by simp) (gapsEndo_cross (fun s => S s.succ) h)
    rw [id_tensorHom] at n
    exact crossPair_natural h n

/-- Maps at the gaps pass a line back when they pass it at each gap. -/
theorem gapsEndo_crossBar : ∀ {n : ℕ} (S : Fin n → C)
    {f : D.T ⊗ (D.Tᘁ : C) ⟶ D.T ⊗ (D.Tᘁ : C)} {i : Fin 2},
    D.T ◁ f ≫ gapRestCrossBar D i = gapRestCrossBar D i ≫ f ▷ D.T →
      D.T ◁ gapsEndo D S f ≫ restCrossBar D S i = restCrossBar D S i ≫ gapsEndo D S f ▷ D.T
  | 0, _, _, _, h => h
  | _ + 1, S, f, i, h => by
    have n := crossPairBar_natural (f := 𝟙 (innerPipe D (S 0)))
      (a := slotRestCrossBar D (S 0) i) (a' := slotRestCrossBar D (S 0) i) (by simp)
      (gapsEndo_crossBar (fun s => S s.succ) h)
    rw [id_tensorHom] at n
    exact crossPairBar_natural h n

/-- The weights of a block under one layer are at its gaps. -/
theorem blockWeight_hom_eq : ∀ {n : ℕ} (S : Fin n → C) (i : Fin 2),
    (blockWeight D S i).hom = gapsEndo D S (gapWeight D i).hom
  | 0, _, _ => rfl
  | _ + 1, S, i => by
    change _ ⊗ₘ _ = _ ⊗ₘ _
    rw [whiskerLeftIso_hom, blockWeight_hom_eq (fun s => S s.succ)]

/-- A loop at rest behind a map that passes the line. -/
theorem restLoop_comp_left {n : ℕ} {S : Fin n → C} {i : Fin 2}
    {W : restBlock D S ⟶ restBlock D S}
    (h : W ▷ D.T ≫ restCross D S i = restCross D S i ≫ D.T ◁ W)
    (E : restBlock D S ⟶ restBlock D S) :
    restLoop D S i (W ≫ E) = W ≫ restLoop D S i E := by
  rw [restLoop, restLoop, ← loop_whiskerRight_comp]
  refine congrArg (loop θ) ?_
  rw [← whisker_exchange_assoc, reassoc_of% h, MonoidalCategory.whiskerLeft_comp_assoc]

/-- A loop at rest before a map that passes the line back. -/
theorem restLoop_comp_right {n : ℕ} {S : Fin n → C} {i : Fin 2}
    {W : restBlock D S ⟶ restBlock D S}
    (h : D.T ◁ W ≫ restCrossBar D S i = restCrossBar D S i ≫ W ▷ D.T)
    (E : restBlock D S ⟶ restBlock D S) :
    restLoop D S i (E ≫ W) = restLoop D S i E ≫ W := by
  rw [restLoop, restLoop, ← loop_comp_whiskerRight]
  refine congrArg (loop θ) ?_
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [h]

/-! ### The weight of the first sheet and the contraction at a gap -/

/-- The inverse of a linear automorphism of a line is linear. -/
theorem actAt_inv {w : D.T ≅ D.T} {j : Fin 2}
    (h : w.hom ▷ D.A ≫ D.actAt j = D.actAt j ≫ w.hom) :
    w.inv ▷ D.A ≫ D.actAt j = D.actAt j ≫ w.inv := by
  rw [Iso.eq_comp_inv, Category.assoc, ← h, ← comp_whiskerRight_assoc, Iso.inv_hom_id]
  simp

/-- The inverse weight of the first sheet of a line passes a line of either sheet at a gap. -/
theorem sheetFirstInv_gapRestCross (i : Fin 2) :
    (D.sheetWeight 0).inv ▷ (D.Tᘁ : C) ▷ D.T ≫ gapRestCross D i =
      gapRestCross D i ≫ D.T ◁ ((D.sheetWeight 0).inv ▷ (D.Tᘁ : C)) := by
  let e := D.sheetWeight 0
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · have h : e.inv ▷ D.T ≫ D.vertex = D.vertex ≫ D.T ◁ e.inv := by
      rw [← cancel_epi (e.hom ▷ D.T), ← comp_whiskerRight_assoc, Iso.hom_inv_id,
        id_whiskerRight, Category.id_comp, reassoc_of% sheetFirst_vertex_outer D,
        ← MonoidalCategory.whiskerLeft_comp]
      simp [e]
    simpa [gapRestCross] using
      crossPair_natural (f := e.inv) (g := 𝟙 (D.Tᘁ : C)) (b := (β_ D.T (D.Tᘁ : C)).inv)
        (b' := (β_ D.T (D.Tᘁ : C)).inv) h (by simp)
  · simpa [gapRestCross] using
      crossPair_natural (f := e.inv) (g := 𝟙 (D.Tᘁ : C))
        (b := transpose D.T (D.Tᘁ : C) D.vertex) (b' := transpose D.T (D.Tᘁ : C) D.vertex)
        (braiding_naturality_left e.inv D.T) (by simp)

/-- The inverse weight of the first sheet of a line passes a line back at a gap. -/
theorem sheetFirstInv_gapRestCrossBar (i : Fin 2) :
    D.T ◁ ((D.sheetWeight 0).inv ▷ (D.Tᘁ : C)) ≫ gapRestCrossBar D i =
      gapRestCrossBar D i ≫ (D.sheetWeight 0).inv ▷ (D.Tᘁ : C) ▷ D.T := by
  let e := D.sheetWeight 0
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · have h : D.T ◁ e.inv ≫ D.vertexBar = D.vertexBar ≫ e.inv ▷ D.T := by
      rw [← cancel_epi (D.T ◁ e.hom), ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id,
        MonoidalCategory.whiskerLeft_id, Category.id_comp, reassoc_of% sheetFirst_vertexBar D,
        ← comp_whiskerRight]
      simp [e]
    simpa [gapRestCrossBar] using
      crossPairBar_natural (f := e.inv) (g := 𝟙 (D.Tᘁ : C)) (b := (β_ D.T (D.Tᘁ : C)).hom)
        (b' := (β_ D.T (D.Tᘁ : C)).hom) h (by simp)
  · simpa [gapRestCrossBar] using
      crossPairBar_natural (f := e.inv) (g := 𝟙 (D.Tᘁ : C))
        (b := dualStrandBar D (D.sheetBimodule 0) D.vertexBar)
        (b' := dualStrandBar D (D.sheetBimodule 0) D.vertexBar)
        (braiding_inv_naturality_right D.T e.inv) (by simp)

/-- The contraction of a gap at rest. -/
abbrev gapContraction : D.T ⊗ (D.Tᘁ : C) ⟶ D.T ⊗ (D.Tᘁ : C) :=
  contraction (D.actAt 0) (dualBimodule D (D.sheetBimodule 1)).actLeft

/-- **The contractions at the gaps of a block at rest.** -/
def restContraction {n : ℕ} (S : Fin n → C) : restBlock D S ⟶ restBlock D S :=
  gapsEndo D S (gapContraction D)

/-- The weights of a gap under both layers. -/
abbrev layersGapWeight : D.T ⊗ (D.Tᘁ : C) ⟶ D.T ⊗ (D.Tᘁ : C) :=
  (gapWeight D 0).hom ≫ (gapWeight D 1).hom

/-- The contraction of a gap commutes with its weights. -/
theorem gapContraction_comm :
    gapContraction D ≫ layersGapWeight D = layersGapWeight D ≫ gapContraction D ∧
      gapContraction D ≫ (D.sheetWeight 0).inv ▷ (D.Tᘁ : C) =
        (D.sheetWeight 0).inv ▷ (D.Tᘁ : C) ≫ gapContraction D := by
  have ha : (outerWeight D).hom ▷ D.A ≫ D.actAt 0 = D.actAt 0 ≫ (outerWeight D).hom := by
    simp only [outerWeight, Iso.trans_hom, Iso.symm_hom, comp_whiskerRight, Category.assoc]
    rw [actAt_inv D (D.actAt_sheetWeight 1 0), reassoc_of% D.actAt_leftWeight 0]
  have hz : D.A ◁ (turnWeight D).homᘁ ≫ (dualBimodule D (D.sheetBimodule 1)).actLeft =
      (dualBimodule D (D.sheetBimodule 1)).actLeft ≫ (turnWeight D).homᘁ :=
    dualActRight_mate D.isRibbon ((turnWeight_linear D).1.2 1)
  refine ⟨?_, (whiskerRight_comp_contraction D (actAt_inv D (D.actAt_sheetWeight 0 0))).symm⟩
  simp only [layersGapWeight, gapWeight, Matrix.cons_val_zero, Matrix.cons_val_one,
    whiskerRightIso_hom, whiskerLeftIso_hom, lineMateIso, Category.assoc]
  rw [← reassoc_of% whiskerRight_comp_contraction D ha, ← whiskerLeft_comp_contraction D hz]

/-! ### The flips with the weights of the segments -/

/-- The weights of a segment before it goes to its pipe. -/
def segmentSides (S : C) : pipeStrands D S ≅ pipeStrands D S :=
  whiskerRightIso (outerWeight D) (innerPipe D S) ⊗ᵢ lineMateIso D (D.sheetWeight 0).symm

/-- An automorphism at each slot. -/
def slotsSides {n : ℕ} (S : Fin n → C) :
    slotsObj (fun s => pipeStrands D (S s)) ≅ slotsObj fun s => pipeStrands D (S s) where
  hom := slotsMap fun s => (segmentSides D (S s)).hom
  inv := slotsMap fun s => (segmentSides D (S s)).inv
  hom_inv_id := by rw [slotsMap_comp]; simp only [Iso.hom_inv_id, slotsMap_id]
  inv_hom_id := by rw [slotsMap_comp]; simp only [Iso.inv_hom_id, slotsMap_id]

/-- The weights of the segments on the strands of a region. -/
def regionSides {n : ℕ} (S : Fin n → C) :
    regionStrands D (slotsObj fun s => pipeStrands D (S s)) ≅
      regionStrands D (slotsObj fun s => pipeStrands D (S s)) :=
  lineMateIso D (D.sheetWeight 0).symm ⊗ᵢ (slotsSides D S ⊗ᵢ outerWeight D)

/-- The first sheet of a line passes the turned flip at a gap on the dual line. -/
theorem sheetFirstInv_leftTurn :
    D.T ◁ (D.sheetWeight 0).invᘁ ≫ leftTurn θ D.T (sideVertex D) =
      leftTurn θ D.T (sideVertex D) ≫ (D.sheetWeight 0).invᘁ ▷ D.T := by
  let e := D.sheetWeight 0
  have h : e.inv ▷ D.T ≫ sideVertex D = sideVertex D ≫ D.T ◁ e.inv := by
    have h₀ : e.hom ▷ D.T ≫ sideVertex D = sideVertex D ≫ D.T ◁ e.hom := by
      simp only [sideVertex, Category.assoc]
      rw [← whisker_exchange_assoc, reassoc_of% sheetFirst_vertex_outer D, whisker_exchange]
    rw [← cancel_epi (e.hom ▷ D.T), ← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight,
      Category.id_comp, reassoc_of% h₀, ← MonoidalCategory.whiskerLeft_comp]
    simp
  have h₁ := turnLeft_precomp (a := D.T) (b := D.T) (c := D.T) (d := D.T) (sideVertex D)
    (SurgeryHQFT.cupPair θ D.T false) (SurgeryHQFT.capPair θ D.T false)
    (capPair_signedEnd θ e.inv false)
  have h₂ := turnLeft_comp_whiskerRight (a := D.T) (b := D.T) (c := D.T) (d := D.T)
    (sideVertex D) (SurgeryHQFT.cupPair θ D.T false) (SurgeryHQFT.capPair θ D.T false)
    (g' := (e.inv)ᘁ) (cupPair_signedEnd θ e.inv false).symm
  exact h₁.symm.trans ((congrArg (fun t => BookPicture.turnLeft t _ _) h.symm).trans h₂)

/-- **A turned flip with the weights of the segments beside its gap** is the flip behind the
weights of the two layers and of the first sheet. -/
theorem leftTurn_sides :
    leftTurn θ D.T (sideVertex D) ≫ ((D.sheetWeight 0).invᘁ ⊗ₘ (outerWeight D).hom) =
      layersGapWeight D ≫ (D.sheetWeight 0).inv ▷ (D.Tᘁ : C) ≫
        dualStrandBar D (D.sheetBimodule 1) D.vertex := by
  let z := turnWeight D
  let d := dualStrandBar D (D.sheetBimodule 1) D.vertex
  have bar : D.IsCrossingBar (dualBimodule D (D.sheetBimodule 1)) 0 d :=
    isCrossingBar_dualLine D 1
  have left : D.T ◁ (D.leftWeight.hom)ᘁ ≫ d = d ≫ (D.Tᘁ : C) ◁ (D.sheetWeight 0).hom := by
    have h := actRightBy_naturality bar.right.symm D.psi.hom
    rw [actRightBy_actSecondRight, actRightBy_actSecondRight] at h
    refine Eq.trans (congrArg (fun x => D.T ◁ x ≫ d) ?_) h
    exact rightAdjointMate_actLeftBy _ _
  have other : (D.sheetWeight 1).inv ▷ (D.Tᘁ : C) ≫ d =
      d ≫ (D.Tᘁ : C) ◁ (D.sheetWeight 1).inv := by
    have h := actRightBy_naturality bar.rightOther.symm D.psi.inv
    rw [actRightBy_actSecondRight, actRightBy_actFirstRight] at h
    exact h
  have ratio : z.inv ≫ (outerWeight D).hom = (D.sheetWeight 0).hom ≫ (D.sheetWeight 1).inv := by
    simp [z, turnWeight, outerWeight]
  have comm : ∀ i j, (D.sheetWeight i).inv ≫ (D.sheetWeight j).inv =
      (D.sheetWeight j).inv ≫ (D.sheetWeight i).inv := fun i j => by
    simpa using congrArg Iso.inv (Iso.ext (sheetWeight_comm D j i) :
      D.sheetWeight j ≪≫ D.sheetWeight i = D.sheetWeight i ≪≫ D.sheetWeight j)
  have line : z.hom ≫ (D.sheetWeight 1).inv = (outerWeight D).hom ≫ (D.sheetWeight 0).inv := by
    simp [z, turnWeight, outerWeight, comm 0 1]
  have mate : (D.sheetWeight 0).invᘁ ≫ (D.leftWeight.hom)ᘁ = z.homᘁ := by
    rw [← comp_rightAdjointMate]; rfl
  have key : ∀ lt : D.T ⊗ (D.Tᘁ : C) ⟶ (D.Tᘁ : C) ⊗ D.T,
      D.T ◁ (D.sheetWeight 0).invᘁ ≫ lt = lt ≫ (D.sheetWeight 0).invᘁ ▷ D.T →
      lt = z.hom ▷ (D.Tᘁ : C) ≫ d ≫ (D.Tᘁ : C) ◁ z.inv →
      lt ≫ ((D.sheetWeight 0).invᘁ ⊗ₘ (outerWeight D).hom) =
        layersGapWeight D ≫ (D.sheetWeight 0).inv ▷ (D.Tᘁ : C) ≫ d := by
    intro lt pass flip
    rw [MonoidalCategory.tensorHom_def, ← reassoc_of% pass, flip]
    simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, ratio]
    rw [MonoidalCategory.whiskerLeft_comp (D.Tᘁ : C), ← reassoc_of% left, ← other]
    have slide : ∀ (f f' : D.T ⟶ D.T) (h : (D.Tᘁ : C) ⟶ (D.Tᘁ : C)),
        f ▷ (D.Tᘁ : C) ≫ D.T ◁ h ≫ f' ▷ (D.Tᘁ : C) ≫ d =
          (f ≫ f') ▷ (D.Tᘁ : C) ≫ D.T ◁ h ≫ d := fun f f' h => by
      rw [whisker_exchange_assoc, comp_whiskerRight_assoc]
    simp only [gapWeight, Matrix.cons_val_zero, Matrix.cons_val_one,
      whiskerRightIso_hom, whiskerLeftIso_hom, lineMateIso]
    rw [slide, slide, line, whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      mate]
  exact key _ (sheetFirstInv_leftTurn D) (leftTurn_sideVertex_eq D)

omit [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [MonoidalPreadditive C] in
/-- The brackets after a flip pass maps of the lines, the slot and what follows. -/
theorem flipShift_natural {T Q I N : C} (q : Q ⟶ Q) (a : T ⟶ T) (n : N ⟶ N) :
    (flipShift T Q I N).hom ≫ (q ⊗ₘ (((a ▷ I ⊗ₘ q) ⊗ₘ n) ⊗ₘ a)) =
      ((q ⊗ₘ a) ⊗ₘ I ◁ (q ⊗ₘ (n ⊗ₘ a))) ≫ (flipShift T Q I N).hom := by
  simp only [flipShift, MonoidalCategory.tensorHom_def]
  monoidal

/-- **The turned flips with the weights of the segments** are the flips behind the weights at
the gaps. -/
theorem turnedFlip_regionSides : ∀ {n : ℕ} (S : Fin n → C),
    turnedFlip D S ≫ (regionSides D S).hom =
      gapsEndo D S (layersGapWeight D ≫ (D.sheetWeight 0).inv ▷ (D.Tᘁ : C)) ≫ blockFlip D S
  | 0, S => by
    have key : ∀ {T Q : C} (lt : T ⊗ Q ⟶ Q ⊗ T) (q : Q ⟶ Q) (o : T ⟶ T) (w : T ⊗ Q ⟶ T ⊗ Q)
        (d : T ⊗ Q ⟶ Q ⊗ T), lt ≫ (q ⊗ₘ o) = w ≫ d →
        (lt ≫ Q ◁ (λ_ T).inv) ≫ (q ⊗ₘ (𝟙 (𝟙_ C) ⊗ₘ o)) = w ≫ d ≫ Q ◁ (λ_ T).inv := by
      intro T Q lt q o w d h
      rw [← reassoc_of% h, ← id_tensorHom, Category.assoc, tensorHom_comp_tensorHom,
        tensorHom_comp_tensorHom, id_tensorHom, ← leftUnitor_inv_naturality, Category.id_comp,
        Category.comp_id]
    exact key _ _ _ _ _ ((leftTurn_sides D).trans (Category.assoc _ _ _).symm)
  | _ + 1, S => by
    let I := innerPipe D (S 0)
    have ih := turnedFlip_regionSides fun s => S s.succ
    have nat : (flipShift D.T (D.Tᘁ : C) I _).hom ≫ (regionSides D S).hom =
        (((D.sheetWeight 0).invᘁ ⊗ₘ (outerWeight D).hom) ⊗ₘ
          I ◁ (regionSides D fun s => S s.succ).hom) ≫ (flipShift D.T (D.Tᘁ : C) I _).hom :=
      flipShift_natural _ _ _
    change ((leftTurn θ D.T (sideVertex D) ⊗ₘ I ◁ turnedFlip D fun s => S s.succ) ≫ _) ≫ _ =
      (_ ⊗ₘ I ◁ gapsEndo D (fun s => S s.succ) _) ≫
        (dualStrandBar D (D.sheetBimodule 1) D.vertex ⊗ₘ I ◁ blockFlip D fun s => S s.succ) ≫ _
    have key : ∀ {A A' B B' V : C} (lt : A ⟶ A') (w : A ⟶ A) (d : A ⟶ A') (q : A' ⟶ A')
        (t : B ⟶ B') (z : B ⟶ B) (f : B ⟶ B') (r : B' ⟶ B') (σ : A' ⊗ (I ⊗ B') ⟶ V),
        lt ≫ q = w ≫ d → t ≫ r = z ≫ f →
        (lt ⊗ₘ I ◁ t) ≫ (q ⊗ₘ I ◁ r) ≫ σ = (w ⊗ₘ I ◁ z) ≫ (d ⊗ₘ I ◁ f) ≫ σ := by
      intro A A' B B' V lt w d q t z f r σ h₁ h₂
      rw [tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
        ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp, h₁, h₂]
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) nat).trans
      (key _ _ _ _ _ _ _ _ _ ((leftTurn_sides D).trans (Category.assoc _ _ _).symm) ih))

/-- The flips of a block undone. -/
def blockFlipBack : ∀ {n : ℕ} (S : Fin n → C),
    regionStrands D (slotsObj fun s => pipeStrands D (S s)) ⟶ restBlock D S
  | 0, _ => (D.Tᘁ : C) ◁ (λ_ D.T).hom ≫ transpose D.T (D.Tᘁ : C) D.vertexBar
  | _ + 1, S => (flipShift D.T (D.Tᘁ : C) (innerPipe D (S 0)) _).inv ≫
      (transpose D.T (D.Tᘁ : C) D.vertexBar ⊗ₘ innerPipe D (S 0) ◁
        blockFlipBack fun s => S s.succ)

/-- The flips and back are the contractions at the gaps. -/
theorem blockFlip_back : ∀ {n : ℕ} (S : Fin n → C),
    blockFlip D S ≫ blockFlipBack D S = restContraction D S
  | 0, _ => by
    change (dualStrandBar D (D.sheetBimodule 1) D.vertex ≫ (D.Tᘁ : C) ◁ (λ_ D.T).inv) ≫
      (D.Tᘁ : C) ◁ (λ_ D.T).hom ≫ transpose D.T (D.Tᘁ : C) D.vertexBar = gapContraction D
    simp [(gapFlip_dualLine D).1]
  | _ + 1, S => by
    change ((_ ⊗ₘ _) ≫ _) ≫ _ ≫ (_ ⊗ₘ _) = _ ⊗ₘ _
    rw [Category.assoc, Iso.hom_inv_id_assoc, tensorHom_comp_tensorHom, (gapFlip_dualLine D).1,
      ← MonoidalCategory.whiskerLeft_comp, blockFlip_back fun s => S s.succ]
    rfl

/-! ### The operator of two layers -/

variable {n : ℕ} (S : Fin n → C) (E : restBlock D S ⟶ restBlock D S)

/-- **Two loops round a coupon at rest, between the weights of the two layers, behind the
contractions at the gaps.** -/
def layeredOp : restBlock D S ⟶ restBlock D S :=
  restContraction D S ≫ (blockWeight D S 0 ≪≫ blockWeight D S 1).hom ≫
    restLoop D S 0 (restLoop D S 1 E) ≫ (blockWeight D S 0 ≪≫ blockWeight D S 1).inv

/-- The coupon of a region of a coupon at rest: its weights of first sheets and the flips. -/
def regionCoupon : regionStrands D (slotsObj fun s => pipeStrands D (S s)) ⟶
    regionStrands D (slotsObj fun s => pipeStrands D (S s)) :=
  blockFlipBack D S ≫ gapsEndo D S ((D.sheetWeight 0).hom ▷ (D.Tᘁ : C)) ≫ E ≫
    gapsEndo D S ((D.sheetWeight 0).inv ▷ (D.Tᘁ : C)) ≫ blockFlip D S

/-- **The operator of two layers on the strands of a region.** -/
def layeredRegionOp : regionStrands D (slotsObj fun s => pipeStrands D (S s)) ⟶
    regionStrands D (slotsObj fun s => pipeStrands D (S s)) :=
  (regionSides D S).hom ≫ regionLoop D (segmentsCross D S) (segmentsCrossBar D S) 0
    (regionLoop D (segmentsCross D S) (segmentsCrossBar D S) 1 (regionCoupon D S E)) ≫
    (regionSides D S).inv

/-- **The turned flips carry the operator of two layers to that of the region.** -/
theorem layeredOp_turnedFlip :
    layeredOp D S E ≫ turnedFlip D S = turnedFlip D S ≫ layeredRegionOp D S E := by
  let U := blockWeight D S 0 ≪≫ blockWeight D S 1
  let Zh := gapsEndo D S ((D.sheetWeight 0).inv ▷ (D.Tᘁ : C))
  let Zi := gapsEndo D S ((D.sheetWeight 0).hom ▷ (D.Tᘁ : C))
  let c := restContraction D S
  let L : Fin 2 → (restBlock D S ⟶ restBlock D S) → (restBlock D S ⟶ restBlock D S) :=
    fun i F => restLoop D S i F
  have hU : U.hom = gapsEndo D S (layersGapWeight D) := by
    simp only [U, Iso.trans_hom, blockWeight_hom_eq, gapsEndo_comp]
  have flips : turnedFlip D S ≫ (regionSides D S).hom = U.hom ≫ Zh ≫ blockFlip D S := by
    rw [turnedFlip_regionSides, ← gapsEndo_comp, ← hU, Category.assoc]
  have hZ : Zh ≫ Zi = 𝟙 _ := by
    simp [Zh, Zi, gapsEndo_comp, ← comp_whiskerRight, gapsEndo_id]
  have hcU : c ≫ U.hom = U.hom ≫ c := by
    simp only [c, hU, restContraction, gapsEndo_comp, (gapContraction_comm D).1]
  have hcZ : c ≫ Zh = Zh ≫ c := by
    simp only [c, Zh, restContraction, gapsEndo_comp, (gapContraction_comm D).2]
  have passL : ∀ {W : restBlock D S ⟶ restBlock D S},
      (∀ i, W ▷ D.T ≫ restCross D S i = restCross D S i ≫ D.T ◁ W) →
      ∀ F, L 0 (L 1 (W ≫ F)) = W ≫ L 0 (L 1 F) := fun h F => by
    simp only [L, restLoop_comp_left D (h 1), restLoop_comp_left D (h 0)]
  have passR : ∀ {W : restBlock D S ⟶ restBlock D S},
      (∀ i, D.T ◁ W ≫ restCrossBar D S i = restCrossBar D S i ≫ W ▷ D.T) →
      ∀ F, L 0 (L 1 (F ≫ W)) = L 0 (L 1 F) ≫ W := fun h F => by
    simp only [L, restLoop_comp_right D (h 1), restLoop_comp_right D (h 0)]
  have hc : ∀ i, c ▷ D.T ≫ restCross D S i = restCross D S i ≫ D.T ◁ c := fun i =>
    gapsEndo_cross D S (gapContraction_cross D i)
  have hzl : ∀ i, Zh ▷ D.T ≫ restCross D S i = restCross D S i ≫ D.T ◁ Zh := fun i =>
    gapsEndo_cross D S (sheetFirstInv_gapRestCross D i)
  have hzr : ∀ i, D.T ◁ Zh ≫ restCrossBar D S i = restCrossBar D S i ≫ Zh ▷ D.T := fun i =>
    gapsEndo_crossBar D S (sheetFirstInv_gapRestCrossBar D i)
  let K := regionCoupon D S E
  let R := regionLoop D (segmentsCross D S) (segmentsCrossBar D S)
  have flip : blockFlip D S ≫ K = (c ≫ Zi ≫ E ≫ Zh) ≫ blockFlip D S := by
    simp only [K, regionCoupon, c, Zi, Zh, ← blockFlip_back, Category.assoc]
  have loops : blockFlip D S ≫ R 0 (R 1 K) = L 0 (L 1 (c ≫ Zi ≫ E ≫ Zh)) ≫ blockFlip D S :=
    blockFlip_regionLoop D S 0 (blockFlip_regionLoop D S 1 flip)
  have sides : U.inv ≫ turnedFlip D S ≫ (regionSides D S).hom = Zh ≫ blockFlip D S := by
    rw [flips, Iso.inv_hom_id_assoc]
  have core : c ≫ L 0 (L 1 E) ≫ Zh = Zh ≫ L 0 (L 1 (c ≫ Zi ≫ E ≫ Zh)) := by
    rw [← passL hzl, ← passR hzr, ← passL hc]
    refine congrArg (fun F => L 0 (L 1 F)) ?_
    rw [← reassoc_of% hcZ, reassoc_of% hZ]
  rw [← cancel_mono (regionSides D S).hom, layeredOp, layeredRegionOp]
  change ((c ≫ U.hom ≫ L 0 (L 1 E) ≫ U.inv) ≫ turnedFlip D S) ≫ (regionSides D S).hom =
    (turnedFlip D S ≫ (regionSides D S).hom ≫ R 0 (R 1 K) ≫ (regionSides D S).inv) ≫
      (regionSides D S).hom
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [sides, reassoc_of% hcU, reassoc_of% core, reassoc_of% flips, loops]

/-! ### The window of the region -/

section Window

attribute [local instance] CrossingObject.monoidalCategory

variable [IsIdempotentComplete C] {g : ℕ} (W : Fin (g + 2) → C)

/-- The strands of a block outside its region carry the other weights of its two end segments. -/
def blockSides (S₀ S₁ N : C) : blockStrands D S₀ S₁ N ⟶ blockStrands D S₀ S₁ N :=
  (outerWeight D).hom ▷ D.T ▷ S₀ ▷ (D.Tᘁ : C) ⊗ₘ
    (((regionStrands D N ⊗ D.T) ⊗ S₁) ⊗ (D.Tᘁ : C)) ◁ (D.sheetWeight 0).invᘁ

omit [IsIdempotentComplete C] in
/-- A coupon of the region passes the weights outside it. -/
theorem regionEmbed_blockSides (S₀ S₁ : C) {N : C}
    (F : regionStrands D N ⟶ regionStrands D N) :
    regionEmbed D S₀ S₁ F ≫ blockSides D S₀ S₁ N =
      blockSides D S₀ S₁ N ≫ regionEmbed D S₀ S₁ F := by
  simp only [regionEmbed, blockSides, ← id_tensorHom, tensorHom_comp_tensorHom,
    Category.id_comp, Category.comp_id]
  simp only [id_tensorHom, whisker_exchange]

omit [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [MonoidalPreadditive C]
  [IsIdempotentComplete C] in
/-- The brackets of a block pass the weights of its segments. -/
theorem blockShift_sides {T Q S₀ S₁ N : C} (a : T ⟶ T) (q : Q ⟶ Q) (n : N ⟶ N) :
    ((a ▷ ((T ⊗ S₀) ⊗ Q) ⊗ₘ q) ⊗ₘ (n ⊗ₘ (a ▷ ((T ⊗ S₁) ⊗ Q) ⊗ₘ q))) ≫
        (blockShift T Q S₀ S₁ N).inv =
      (blockShift T Q S₀ S₁ N).inv ≫
        (((T ⊗ T) ⊗ S₀) ⊗ Q) ◁ ((((((q ⊗ₘ (n ⊗ₘ a)) ▷ T) ▷ S₁) ▷ Q) ▷ Q)) ≫
          (a ▷ T ▷ S₀ ▷ Q ⊗ₘ ((((Q ⊗ (N ⊗ T)) ⊗ T) ⊗ S₁) ⊗ Q) ◁ q) := by
  simp only [blockShift, MonoidalCategory.tensorHom_def]
  rw [whisker_exchange_assoc]
  monoidal

omit [IsIdempotentComplete C] in
/-- **The weights of the segments of a window** are those of its region and those outside. -/
theorem slotsSides_rowBlockStrands :
    (slotsSides D W).hom ≫ (rowBlockStrands (D := D) W).hom =
      (rowBlockStrands W).hom ≫
        regionEmbed D (W 0) (W ⟨0 + g + 1, by omega⟩)
          (regionSides D fun s : Fin g => W ⟨s + 1, by omega⟩).hom ≫
        blockSides D _ _ _ := by
  let u : ∀ T, pipeStrands D T ⟶ pipeStrands D T := fun T => (segmentSides D T).hom
  have step : ∀ {A B N P X : C} (a : A ⟶ A) (b : B ⟶ B) (n : N ⟶ N) (p : P ⟶ P)
      (e : B ≅ N ⊗ P) (r : X ≅ A ⊗ (N ⊗ P)) (z : X ⟶ X),
      b ≫ e.hom = e.hom ≫ (n ⊗ₘ p) → (a ⊗ₘ (n ⊗ₘ p)) ≫ r.inv = r.inv ≫ z →
      (a ⊗ₘ b) ≫ A ◁ e.hom ≫ r.inv = (A ◁ e.hom ≫ r.inv) ≫ z := by
    intro A B N P X a b n p e r z hb hz
    rw [Category.assoc, ← hz, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom_assoc, Category.comp_id, Category.id_comp, hb]
  refine step (u (W 0)) (slotsMap fun s : Fin (g + 1) => u (W s.succ))
    (slotsMap fun s : Fin g => u (W ⟨s + 1, by omega⟩)) (u (W ⟨0 + g + 1, by omega⟩))
    (slotsSplit g 1 (Nat.add_comm 1 g) (fun s : Fin (g + 1) => pipeStrands D (W s.succ)) ≪≫
      whiskerLeftIso _ (ρ_ _))
    (blockShift D.T (D.Tᘁ : C) (W 0) (W ⟨0 + g + 1, by omega⟩) _) _ ?_ ?_
  · have h := slotsSplit_natural g 1 (Nat.add_comm 1 g) fun s : Fin (g + 1) => u (W s.succ)
    simp only [Iso.trans_hom, whiskerLeftIso_hom]
    rw [reassoc_of% h, Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom,
      tensorHom_comp_tensorHom]
    refine congrArg (_ ≫ ·) ?_
    rw [Category.comp_id, Category.id_comp]
    refine congrArg (_ ⊗ₘ ·) ?_
    change (_ ⊗ₘ 𝟙 (𝟙_ C)) ≫ _ = _
    rw [tensorHom_id]
    exact rightUnitor_naturality _
  · exact blockShift_sides _ _ _

variable [IsAlgClosed k] [TensorCat.IsFusion k C]
  (F : restBlock D (fun s : Fin g => W ⟨s + 1, by omega⟩) ⟶
    restBlock D fun s : Fin g => W ⟨s + 1, by omega⟩)

/-- **The operator of two layers on the product of the pipes of the window.** -/
def layeredWindowOp : slotsObj (fun s => pipeObject D (W s)) ⟶
    slotsObj fun s => pipeObject D (W s) :=
  (((D.phi ^ 4)⁻¹ : kˣ) : k) • windowAverage W (regionCoupon D _ F)

/-- **The segments of the window with their weights carry the operator of the region to it.** -/
theorem layeredRegionOp_segmentsMap :
    regionSegmentsOp D W (layeredRegionOp D _ F) ≫ segmentsMap D W =
      segmentsMap D W ≫ (layeredWindowOp D W F).1 := by
  let mid : Fin g → C := fun s => W ⟨s + 1, by omega⟩
  let R := (regionSides D mid).hom
  let Y := regionLoop D (segmentsCross D mid) (segmentsCrossBar D mid) 0
    (regionLoop D (segmentsCross D mid) (segmentsCrossBar D mid) 1 (regionCoupon D mid F))
  let e := regionEmbed D (W 0) (W ⟨0 + g + 1, by omega⟩)
    (N := slotsObj fun s => pipeStrands D (mid s)) (N' := slotsObj fun s => pipeStrands D (mid s))
  let b := rowBlockStrands (D := D) W
  have split : segmentsMap D W = (slotsSides D W).hom ≫ rowProj W := by
    rw [rowProj, slotsSides, ← Category.assoc, slotsMap_comp]
    rfl
  have pass : regionSegmentsOp D W (layeredRegionOp D mid F) ≫ (slotsSides D W).hom =
      (slotsSides D W).hom ≫ regionSegmentsOp D W Y := by
    rw [← cancel_mono b.hom]
    simp only [regionSegmentsOp, layeredRegionOp, regionEmbed_comp, Category.assoc, b,
      slotsSides_rowBlockStrands D W, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
    rw [reassoc_of% slotsSides_rowBlockStrands D W, ← regionEmbed_blockSides]
    have one : regionEmbed D (W 0) (W ⟨0 + g + 1, by omega⟩) (regionSides D mid).inv ≫ e R =
        𝟙 _ := by
      rw [← regionEmbed_comp, Iso.inv_hom_id]
      simp [regionEmbed]
    rw [reassoc_of% one]
  have h := smul_loop_loop_rowProj W (regionCoupon D mid F)
  have inv : (((D.phi ^ 4)⁻¹ : kˣ) : k) * ((D.phi ^ 4 : kˣ) : k) = 1 := Units.inv_mul _
  change _ = segmentsMap D W ≫ ((((D.phi ^ 4)⁻¹ : kˣ) : k) • (windowAverage W _).1)
  rw [split]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) pass).trans ?_)
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg ((slotsSides D W).hom ≫ ·)
    ((Linear.comp_smul ..).trans (congrArg ((((D.phi ^ 4)⁻¹ : kˣ) : k) • ·) h.symm)))).symm
  rw [smul_smul, inv, one_smul]
  exact Category.assoc _ _ _

end Window

end FieldTheoryResults.Orbifold

end
