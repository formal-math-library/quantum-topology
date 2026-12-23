/-
The loops of the two layers round a block at rest.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.LayerStrands

/-!
# The loop of a layer round a block at rest

With the coupons of its tetrahedra a layer is the loop of a line round a coupon on the block at
rest.  The weights of the line cancel between neighbours and make the weight of a bubble on the
closing segment, and what is left is a conjugation of the block by the weights of its gaps.

## Main definitions

* `FieldTheoryResults.Orbifold.blockWeight`: the weights of the gaps of a block.
* `FieldTheoryResults.Orbifold.layerCross`, `layerCrossBar`, `layerLoop`: a block crossed by a layer.

## Main results

* `FieldTheoryResults.Orbifold.layerLoop_eq`: the loop of a layer is the loop at rest, conjugated.
* `FieldTheoryResults.Orbifold.layerLoop_layerLoop`: the two layers are the two loops, conjugated once.
-/

open CategoryTheory MonoidalCategory BraidedCategory DefectTQFT DefectTQFT.SpecialOrbifoldDatum

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

/-- **The weights of the gaps of a block** under one of the layers. -/
def blockWeight : ∀ {n : ℕ} (S : Fin n → C), Fin 2 → (restBlock D S ≅ restBlock D S)
  | 0, _, i => gapWeight D i
  | _ + 1, S, i =>
    gapWeight D i ⊗ᵢ whiskerLeftIso (innerPipe D (S 0)) (blockWeight (fun s => S s.succ) i)

/-- **A block crossed by a layer**, `first` saying whether it begins at a rim. -/
def layerCross : ∀ {n : ℕ} (S : Fin n → C), Fin 2 → Bool →
    (restBlock D S ⊗ D.T ⟶ D.T ⊗ restBlock D S)
  | 0, _, i, first => layerGapCross D i first true
  | _ + 1, S, i, first => crossPair (layerGapCross D i first false)
      (crossPair (layerSlotCross D (S 0) i) (layerCross (fun s => S s.succ) i false))

/-- **A block crossed back by a layer.** -/
def layerCrossBar : ∀ {n : ℕ} (S : Fin n → C), Fin 2 → Bool →
    (D.T ⊗ restBlock D S ⟶ restBlock D S ⊗ D.T)
  | 0, _, i, first => layerGapCrossBar D i first true
  | _ + 1, S, i, first => crossPairBar (layerGapCrossBar D i first false)
      (crossPairBar (layerSlotCrossBar D (S 0) i) (layerCrossBar (fun s => S s.succ) i false))

/-- **A block crossed by a layer** is the block at rest between weights. -/
theorem layerCross_eq : ∀ {n : ℕ} (S : Fin n → C) (i : Fin 2) (first : Bool),
    layerCross D S i first = restBlock D S ◁ closeWeight D i ≫
      ((blockWeight D S i).hom ▷ D.T ≫ restCross D S i ≫ D.T ◁ (blockWeight D S i).inv) ≫
        gapOut D i first ▷ restBlock D S
  | 0, _, i, first => layerGapCross_eq D i first true
  | _ + 1, S, i, first => by
    change crossPair _ (crossPair _ _) = _
    rw [layerGapCross_eq, layerSlotCross_eq, layerCross_eq (fun s => S s.succ) i false,
      show gapOut D i false = (crossWeight D i).inv from rfl,
      show gapIn D i false = (crossWeight D i).hom from rfl,
      crossPair_weighted (crossWeight D i).inv_hom_id,
      crossPair_weighted (crossWeight D i).inv_hom_id, crossPair_conj_right]
    refine congrArg (fun t => _ ≫ t ≫ _) ?_
    exact crossPair_conj (gapWeight D i)
      (whiskerLeftIso (innerPipe D (S 0)) (blockWeight D (fun s => S s.succ) i)) _ _

/-- **A block crossed back by a layer** is the block at rest between weights. -/
theorem layerCrossBar_eq : ∀ {n : ℕ} (S : Fin n → C) (i : Fin 2) (first : Bool),
    layerCrossBar D S i first = gapInBar D i first ▷ restBlock D S ≫
      (D.T ◁ (blockWeight D S i).hom ≫ restCrossBar D S i ≫ (blockWeight D S i).inv ▷ D.T) ≫
        restBlock D S ◁ gapOutBar D i true
  | 0, _, i, first => layerGapCrossBar_eq D i first true
  | _ + 1, S, i, first => by
    change crossPairBar _ (crossPairBar _ _) = _
    rw [layerGapCrossBar_eq, layerSlotCrossBar_eq, layerCrossBar_eq (fun s => S s.succ) i false,
      show gapInBar D i false = (barWeight D i).hom from rfl,
      show gapOutBar D i false = (barWeight D i).inv from rfl,
      crossPairBar_weighted (barWeight D i).inv_hom_id,
      crossPairBar_weighted (barWeight D i).inv_hom_id, crossPairBar_conj_right]
    refine congrArg (fun t => _ ≫ t ≫ _) ?_
    exact crossPairBar_conj (gapWeight D i)
      (whiskerLeftIso (innerPipe D (S 0)) (blockWeight D (fun s => S s.succ) i)) _ _

/-- The weights of the line at the ends make the weight of a bubble. -/
theorem gapOutBar_closeWeight (i : Fin 2) :
    gapOutBar D i true ≫ closeWeight D i = D.bubbleWeight := by
  have hs : D.sheetsWeight = ((D.sheetWeight 0).hom ≫ (D.sheetWeight 0).hom) ≫
      (D.sheetWeight 1).hom ≫ (D.sheetWeight 1).hom := by
    simp only [sheetsWeight, Category.assoc]
    rw [reassoc_of% sheetWeight_comm D 1 0, reassoc_of% sheetWeight_comm D 1 0,
      sheetWeight_comm D 1 0, reassoc_of% sheetWeight_comm D 1 0]
  have c : ∀ j, D.leftWeight.inv ≫ (D.sheetWeight j).hom =
      (D.sheetWeight j).hom ≫ D.leftWeight.inv := fun j => by
    rw [Iso.inv_comp_eq, reassoc_of% D.leftWeight_sheetWeight j, Iso.hom_inv_id, Category.comp_id]
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · simp only [gapOutBar, closeWeight, cond_true, Matrix.cons_val_zero, turnWeight, Iso.trans_inv,
      Iso.symm_inv, bubbleWeight, hs, Category.assoc]
    simp only [reassoc_of% c 0]
  · simp only [gapOutBar, closeWeight, cond_true, Matrix.cons_val_one, Matrix.cons_val_zero,
      outerWeight, Iso.trans_inv, Iso.symm_inv, bubbleWeight, sheetsWeight, Category.assoc]
    simp only [reassoc_of% c 0, reassoc_of% c 1, c 0]
    rw [reassoc_of% sheetWeight_comm D 0 1, reassoc_of% sheetWeight_comm D 0 1]

/-- **The loop of a layer round a coupon on a block at rest.** -/
def layerLoop {n : ℕ} (S : Fin n → C) (i : Fin 2) (E : restBlock D S ⟶ restBlock D S) :
    restBlock D S ⟶ restBlock D S :=
  loop θ (layerCross D S i true ≫ D.T ◁ E ≫ layerCrossBar D S i true)

/-- **The loop of a layer is the loop at rest** between the weights of the gaps. -/
theorem layerLoop_eq {n : ℕ} (S : Fin n → C) (i : Fin 2) (E : restBlock D S ⟶ restBlock D S) :
    layerLoop D S i E = (blockWeight D S i).hom ≫
      restLoop D S i ((blockWeight D S i).inv ≫ E ≫ (blockWeight D S i).hom) ≫
        (blockWeight D S i).inv := by
  let B := restBlock D S
  let W := blockWeight D S i
  have h : gapOut D i true ≫ gapInBar D i true = 𝟙 D.T := by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals simp [gapOut, gapInBar]
  have m : gapOut D i true ▷ B ≫ D.T ◁ E ≫ gapInBar D i true ▷ B = D.T ◁ E := by
    rw [whisker_exchange, ← comp_whiskerRight_assoc, h]
    simp
  rw [layerLoop, layerCross_eq, layerCrossBar_eq, restLoop, ← loop_comp_whiskerRight,
    ← loop_whiskerRight_comp]
  calc
    _ = loop θ ((B ◁ closeWeight D i ≫ W.hom ▷ D.T ≫ restCross D S i ≫
        D.T ◁ (W.inv ≫ E ≫ W.hom) ≫ restCrossBar D S i ≫ W.inv ▷ D.T) ≫
          B ◁ gapOutBar D i true) := by
      simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
      rw [reassoc_of% m]
    _ = loop θ (B ◁ (gapOutBar D i true ≫ closeWeight D i) ≫ W.hom ▷ D.T ≫ restCross D S i ≫
        D.T ◁ (W.inv ≫ E ≫ W.hom) ≫ restCrossBar D S i ≫ W.inv ▷ D.T) := by
      rw [← loop_whiskerLeft_comm]
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = _ := by
      rw [gapOutBar_closeWeight, whisker_exchange_assoc]
      simp [B, W]

/-- The weight of a gap under one layer passes the other's line. -/
theorem gapWeight_cross {i j : Fin 2} (h : i ≠ j) :
    (gapWeight D j).hom ▷ D.T ≫ gapRestCross D i =
      gapRestCross D i ≫ D.T ◁ (gapWeight D j).hom := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · obtain rfl : j = 1 := by omega
    have n : (lineMateIso D (turnWeight D)).hom ▷ D.T ≫ (β_ D.T (D.Tᘁ : C)).inv =
        (β_ D.T (D.Tᘁ : C)).inv ≫ D.T ◁ (lineMateIso D (turnWeight D)).hom :=
      braiding_inv_naturality_left _ _
    simpa [gapWeight, gapRestCross] using
      crossPair_natural (f := 𝟙 D.T) (g := (lineMateIso D (turnWeight D)).hom) (a := D.vertex)
        (a' := D.vertex) (by simp) n
  · obtain rfl : j = 0 := by omega
    simpa [gapWeight, gapRestCross] using
      crossPair_natural (f := (outerWeight D).hom) (g := 𝟙 (D.Tᘁ : C))
        (b := transpose D.T (D.Tᘁ : C) D.vertex) (b' := transpose D.T (D.Tᘁ : C) D.vertex)
        (braiding_naturality_left (outerWeight D).hom D.T) (by simp)

/-- The weight of a gap under one layer passes the other's line back. -/
theorem gapWeight_crossBar {i j : Fin 2} (h : i ≠ j) :
    D.T ◁ (gapWeight D j).hom ≫ gapRestCrossBar D i =
      gapRestCrossBar D i ≫ (gapWeight D j).hom ▷ D.T := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · obtain rfl : j = 1 := by omega
    have n : D.T ◁ (lineMateIso D (turnWeight D)).hom ≫ (β_ D.T (D.Tᘁ : C)).hom =
        (β_ D.T (D.Tᘁ : C)).hom ≫ (lineMateIso D (turnWeight D)).hom ▷ D.T :=
      braiding_naturality_right _ _
    simpa [gapWeight, gapRestCrossBar] using
      crossPairBar_natural (f := 𝟙 D.T) (g := (lineMateIso D (turnWeight D)).hom)
        (a := D.vertexBar) (a' := D.vertexBar) (by simp) n
  · obtain rfl : j = 0 := by omega
    simpa [gapWeight, gapRestCrossBar] using
      crossPairBar_natural (f := (outerWeight D).hom) (g := 𝟙 (D.Tᘁ : C))
        (b := dualStrandBar D (D.sheetBimodule 0) D.vertexBar)
        (b' := dualStrandBar D (D.sheetBimodule 0) D.vertexBar)
        (braiding_inv_naturality_right D.T (outerWeight D).hom) (by simp)

/-- **The weights of the gaps under one layer pass the other's line.** -/
theorem blockWeight_cross : ∀ {n : ℕ} (S : Fin n → C) {i j : Fin 2}, i ≠ j →
    (blockWeight D S j).hom ▷ D.T ≫ restCross D S i =
        restCross D S i ≫ D.T ◁ (blockWeight D S j).hom ∧
      D.T ◁ (blockWeight D S j).hom ≫ restCrossBar D S i =
        restCrossBar D S i ≫ (blockWeight D S j).hom ▷ D.T
  | 0, _, _, _, h => ⟨gapWeight_cross D h, gapWeight_crossBar D h⟩
  | _ + 1, S, i, j, h => by
    obtain ⟨hc, hb⟩ := blockWeight_cross (fun s => S s.succ) h
    have nc := crossPair_natural (f := 𝟙 (innerPipe D (S 0))) (a := slotRestCross D (S 0) i)
      (a' := slotRestCross D (S 0) i) (by simp) hc
    have nb := crossPairBar_natural (f := 𝟙 (innerPipe D (S 0))) (a := slotRestCrossBar D (S 0) i)
      (a' := slotRestCrossBar D (S 0) i) (by simp) hb
    rw [id_tensorHom] at nc nb
    exact ⟨crossPair_natural (gapWeight_cross D h) nc,
      crossPairBar_natural (gapWeight_crossBar D h) nb⟩

/-- A conjugation by the weights of one layer is outside the loop of the other. -/
theorem restLoop_blockWeight {n : ℕ} (S : Fin n → C) {i j : Fin 2} (h : i ≠ j)
    (E : restBlock D S ⟶ restBlock D S) :
    restLoop D S i ((blockWeight D S j).hom ≫ E ≫ (blockWeight D S j).inv) =
      (blockWeight D S j).hom ≫ restLoop D S i E ≫ (blockWeight D S j).inv := by
  obtain ⟨hc, hb⟩ := blockWeight_cross D S h
  have hb' : D.T ◁ (blockWeight D S j).inv ≫ restCrossBar D S i =
      restCrossBar D S i ≫ (blockWeight D S j).inv ▷ D.T := by
    rw [← cancel_mono ((blockWeight D S j).hom ▷ D.T), Category.assoc, Category.assoc, ← hb,
      ← comp_whiskerRight, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id]
    simp
  rw [restLoop, restLoop, ← loop_comp_whiskerRight, ← loop_whiskerRight_comp]
  refine congrArg (loop θ) ?_
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [hb', ← reassoc_of% hc, whisker_exchange_assoc]

/-- The weights of the two layers at a gap commute. -/
theorem gapWeight_comm :
    (gapWeight D 1).hom ≫ (gapWeight D 0).hom = (gapWeight D 0).hom ≫ (gapWeight D 1).hom := by
  simp [gapWeight, whisker_exchange]

/-- The weights of the two layers on a block commute. -/
theorem blockWeight_comm : ∀ {n : ℕ} (S : Fin n → C),
    (blockWeight D S 1).hom ≫ (blockWeight D S 0).hom =
      (blockWeight D S 0).hom ≫ (blockWeight D S 1).hom
  | 0, _ => gapWeight_comm D
  | _ + 1, S => by
    change (_ ⊗ₘ _) ≫ (_ ⊗ₘ _) = (_ ⊗ₘ _) ≫ (_ ⊗ₘ _)
    simp only [MonoidalCategory.tensorHom_comp_tensorHom, whiskerLeftIso_hom,
      ← MonoidalCategory.whiskerLeft_comp, gapWeight_comm, blockWeight_comm (fun s => S s.succ)]

/-- **The two layers are the two loops at rest**, either outside the other, between the weights
of the gaps under both. -/
theorem layerLoop_layerLoop {n : ℕ} (S : Fin n → C) {i j : Fin 2} (h : i ≠ j)
    (E : restBlock D S ⟶ restBlock D S) :
    layerLoop D S i (layerLoop D S j E) =
      (blockWeight D S i ≪≫ blockWeight D S j).hom ≫
        restLoop D S i (restLoop D S j ((blockWeight D S i ≪≫ blockWeight D S j).inv ≫ E ≫
          (blockWeight D S i ≪≫ blockWeight D S j).hom)) ≫
          (blockWeight D S i ≪≫ blockWeight D S j).inv := by
  let U := blockWeight D S i
  let V := blockWeight D S j
  have c : U.hom ≫ V.hom = V.hom ≫ U.hom := by
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 := by omega
    · exact (blockWeight_comm D S).symm
    · exact blockWeight_comm D S
  have c' : U.inv ≫ V.hom = V.hom ≫ U.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, c, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have c'' : V.inv ≫ U.inv = U.inv ≫ V.inv := by
    simpa using congrArg Iso.inv (Iso.ext c : U ≪≫ V = V ≪≫ U)
  have c₃ : V.inv ≫ U.hom = U.hom ≫ V.inv := by
    rw [Iso.inv_comp_eq, ← reassoc_of% c, Iso.hom_inv_id, Category.comp_id]
  let X := restLoop D S j (V.inv ≫ E ≫ V.hom)
  have e : U.inv ≫ (V.hom ≫ X ≫ V.inv) ≫ U.hom =
      V.hom ≫ restLoop D S j (U.inv ≫ (V.inv ≫ E ≫ V.hom) ≫ U.hom) ≫ V.inv := by
    have s := restLoop_blockWeight D S h.symm (U.inv ≫ (V.inv ≫ E ≫ V.hom) ≫ U.hom)
    simp only [Category.assoc, U, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id] at s
    simp only [Category.assoc, reassoc_of% c', c₃, X]
    rw [s]
    simp [U]
  rw [layerLoop_eq D S i, layerLoop_eq D S j]
  change U.hom ≫ restLoop D S i (U.inv ≫ (V.hom ≫ X ≫ V.inv) ≫ U.hom) ≫ U.inv = _
  rw [e, restLoop_blockWeight D S h]
  simp only [Iso.trans_hom, Iso.trans_inv, Category.assoc, U, V]
  simp only [U, V] at c c''
  rw [c'', reassoc_of% c'', c]

end FieldTheoryResults.Orbifold

end
