/-
The crossing in the sketch of a cap.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapSketch.Windows
import Canon.Lemmas.DefectTQFT.FRS.Sketch.LanedExpression
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.Fragment.ModelValue

/-!
# The crossing of a cap

Between the pair and the field the left leg of the pair crosses the line of `V` in front of it.
This window reads as the inverse braiding between `U` and the right leg.

## Main results

* `DefectTQFT.FRS.readsAs_capCrossing`: the value of the window.
-/

open CategoryTheory MonoidalCategory RibbonGraphB
open TangleB.RibbonCat (signedObj)

noncomputable section

universe v u

namespace DefectTQFT.FRS

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (A : C) [FrobeniusObj A] {U V : C}

/-- The comparison of the two products of four letters. -/
theorem tensorListIso_four (X Y Z W : C) :
    (tensorListIso signedObj [(X, true), (Y, true), (Z, true), (W, true)]).hom =
        (X ◁ Y ◁ Z ◁ (ρ_ W).inv : X ⊗ (Y ⊗ (Z ⊗ W)) ⟶ X ⊗ (Y ⊗ (Z ⊗ (W ⊗ 𝟙_ C)))) ∧
      (tensorListIso signedObj [(X, true), (Y, true), (Z, true), (W, true)]).inv =
        (X ◁ Y ◁ Z ◁ (ρ_ W).hom : X ⊗ (Y ⊗ (Z ⊗ (W ⊗ 𝟙_ C))) ⟶ X ⊗ (Y ⊗ (Z ⊗ W))) := by
  have h : (tensorListIso signedObj [(X, true), (Y, true), (Z, true), (W, true)]).hom =
      (X ◁ Y ◁ Z ◁ (ρ_ W).inv : X ⊗ (Y ⊗ (Z ⊗ W)) ⟶ X ⊗ (Y ⊗ (Z ⊗ (W ⊗ 𝟙_ C)))) := by
    show 𝟙 _ ≫ X ◁ (𝟙 _ ≫ Y ◁ (𝟙 _ ≫ Z ◁ ((ρ_ W).inv ≫ W ◁ 𝟙 (𝟙_ C)))) = _
    simp
  refine ⟨h, Iso.inv_ext ?_⟩
  rw [h]
  show X ◁ Y ◁ Z ◁ (ρ_ W).inv ≫ X ◁ Y ◁ Z ◁ (ρ_ W).hom = 𝟙 (X ⊗ (Y ⊗ (Z ⊗ W)))
  simp only [← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id,
    MonoidalCategory.whiskerLeft_id]

/-- The lanes of the crossing of a cap. -/
def capLanes : Lanes (1 + (2 + 1)) :=
  centreLane.juxtapose (Lanes.crossLanes.mirror.juxtapose centreLane)

/-- The ribbons in the lanes of the crossing of a cap. -/
def capTrack : Fin (1 + (2 + 1)) → CapRibbon :=
  ![.left, .right, .pairLeft, .pairRight]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The places of the lanes at the two ends, in the orders of the ribbons. -/
theorem capLanes_ends :
    ((capLanes.pos 0 0).2 < (capLanes.pos 1 0).2 ∧ (capLanes.pos 1 0).2 < (capLanes.pos 2 0).2 ∧
      (capLanes.pos 2 0).2 < (capLanes.pos 3 0).2) ∧
    ((capLanes.pos 0 1).2 < (capLanes.pos 2 1).2 ∧ (capLanes.pos 2 1).2 < (capLanes.pos 1 1).2 ∧
      (capLanes.pos 1 1).2 < (capLanes.pos 3 1).2) := by
  obtain ⟨a0, a1, b0, b1⟩ := IsLaned.crossLanes_ends
  rw [show (0 : Fin (1 + (2 + 1))) = Fin.castAdd (2 + 1) 0 from rfl,
    show (1 : Fin (1 + (2 + 1))) = Fin.natAdd 1 (Fin.castAdd 1 0) from rfl,
    show (2 : Fin (1 + (2 + 1))) = Fin.natAdd 1 (Fin.castAdd 1 1) from rfl,
    show (3 : Fin (1 + (2 + 1))) = Fin.natAdd 1 (Fin.natAdd 2 0) from rfl]
  simp only [capLanes, Lanes.juxtapose, Lanes.mirror, Fin.addCases_left, Fin.addCases_right,
    centreLane_pos, a0, a1, b0, b1, Block.lHalf, Block.rHalf, Block.app_rect]
  norm_num

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  (hθ : TensorCat.IsRibbon θ)

/-- **The crossing of a cap reads as the inverse braiding.** -/
theorem readsAs_capCrossing (f : (U ⊗ A) ⊗ V ⟶ A) :
    (capSketch A f).ReadsAs hθ (7 / 4) (11 / 4)
      (w := [(U, true), (V, true), (A, true), (A, true)])
      (w' := [(U, true), (A, true), (V, true), (A, true)])
      (U ◁ ((α_ V A _).inv ≫ (β_ A V).inv ▷ (A ⊗ 𝟙_ C) ≫ (α_ A V _).hom) :
        U ⊗ (V ⊗ (A ⊗ (A ⊗ 𝟙_ C))) ⟶ U ⊗ (A ⊗ (V ⊗ (A ⊗ 𝟙_ C)))) := by
  set S := capSketch A f
  have h : S.IsWindow (7 / 4) (11 / 4) :=
    isWindow_capSketch A f (by simp [capLevels]) (by simp [capLevels]) (by norm_num)
  have key := GraphSketch.readsAs_of_laned (S := S) hθ h (T :=
      (RibbonDiagramB.id (.of (U, true))).tensor
        ((RibbonDiagramB.crossingInv (.of (A, true)) (.of (V, true))).tensor
          (RibbonDiagramB.id (.of (A, true)))))
    (by
      intro c ⟨h1, h2⟩
      change _ < (c : CapCoupon).rect.2.1 at h1
      change (c : CapCoupon).rect.2.2 < _ at h2
      cases c <;> simp only [CapCoupon.rect] at h1 h2 <;> linarith)
    capTrack (by decide : Function.Injective capTrack)
    (fun r h1 h2 => by
      change (r : CapRibbon).levels.1 < _ at h1
      change _ < (r : CapRibbon).levels.2 at h2
      cases r <;> simp only [CapRibbon.levels] at h1 h2 <;>
        first
          | (exfalso; linarith)
          | exact ⟨0, rfl⟩
          | exact ⟨1, rfl⟩
          | exact ⟨2, rfl⟩
          | exact ⟨3, rfl⟩)
    (fun i => by
      show (capTrack i).levels.1 < 7 / 4 ∧ 11 / 4 < (capTrack i).levels.2
      fin_cases i <;> norm_num [capTrack, CapRibbon.levels])
    (M := capLanes)
    (col := Fin.addCases (motive := fun _ : Fin (1 + (2 + 1)) => C) (fun _ => U)
      (Fin.addCases (motive := fun _ : Fin (2 + 1) => C) ![V, A] fun _ => A))
    ((IsLaned.id_of U).tensor ((IsLaned.crossingInv A V).tensor (IsLaned.id_of A)))
    (fun i => by fin_cases i <;> rfl) (rank := ![0, 1, 2, 3])
    (fun i j e => by fin_cases i <;> fin_cases j <;> simp at e ⊢)
    (Lanes.layered_juxtapose (Lanes.layered_one _ _)
      (Lanes.layered_juxtapose
        (Lanes.layered_mirror (Lanes.layered_crossLanes (by norm_num [Fin.natAdd, Fin.castAdd,
          Fin.castLE]))) (Lanes.layered_one _ _)))
    (fun y hy i j hp hr => by
      change capPlace ((capTrack i).place y) = capPlace ((capTrack j).place y) at hp
      change (capTrack i).depth y < (capTrack j).depth y
      replace hp := capPlace_inj.1 hp
      have h0 := RibbonGraphB.smoothStep_nonneg 2 (5 / 2) y
      have h1 := RibbonGraphB.smoothStep_le_one 2 (5 / 2) y
      fin_cases i <;> fin_cases j <;> simp [capTrack] at hp hr ⊢
      all_goals first
        | exact CapRibbon.pairLeft_over_right hp.symm
        | (exfalso; simp only [CapRibbon.place, CapRibbon.ends] at hp; linarith))
    (fun i j hp => by
      change capPlace ((capTrack i).place (7 / 4)) < capPlace ((capTrack j).place (7 / 4)) at hp
      rw [capPlace_lt, CapRibbon.place_of_le _ (by norm_num),
        CapRibbon.place_of_le _ (by norm_num)] at hp
      obtain ⟨⟨m1, m2, m3⟩, -⟩ := capLanes_ends
      fin_cases i <;> fin_cases j <;> first
        | exact m1
        | exact m2
        | exact m3
        | exact m1.trans m2
        | exact m2.trans m3
        | exact (m1.trans m2).trans m3
        | (exfalso; norm_num [capTrack, CapRibbon.ends] at hp))
    (fun i j hp => by
      change capPlace ((capTrack i).place (11 / 4)) < capPlace ((capTrack j).place (11 / 4)) at hp
      rw [capPlace_lt, CapRibbon.place_of_ge _ (by norm_num),
        CapRibbon.place_of_ge _ (by norm_num)] at hp
      obtain ⟨-, m1, m2, m3⟩ := capLanes_ends
      fin_cases i <;> fin_cases j <;> first
        | exact m1
        | exact m2
        | exact m3
        | exact m1.trans m2
        | exact m2.trans m3
        | exact (m1.trans m2).trans m3
        | (exfalso; norm_num [capTrack, CapRibbon.ends] at hp))
    [0, 1, 2, 3] [0, 2, 1, 3]
    (by
      show List.Pairwise (fun i j => capPlace ((capTrack i).place (7 / 4)) <
        capPlace ((capTrack j).place (7 / 4))) _
      simp (discharger := norm_num) [capTrack, CapRibbon.place_of_le, CapRibbon.ends, capPlace_lt]
      norm_num)
    (by
      show List.Pairwise (fun i j => capPlace ((capTrack i).place (11 / 4)) <
        capPlace ((capTrack j).place (11 / 4))) _
      simp (discharger := norm_num) [capTrack, CapRibbon.place_of_ge, CapRibbon.ends, capPlace_lt]
      norm_num)
    (fun i => by fin_cases i <;> simp) rfl rfl rfl rfl
  refine cast (congrArg (fun φ => S.ReadsAs hθ (7 / 4) (11 / 4) φ) ?_) key
  refine Eq.symm ?_
  show _ = (tensorListIso signedObj [(U, true), (V, true), (A, true), (A, true)]).inv ≫ 𝟙 _ ≫
    (RibbonDiagramB.rowIso
      ((FreeMonoidalCategory.of (U, true)).tensor
        (((FreeMonoidalCategory.of (V, true)).tensor (.of (A, true))).tensor (.of (A, true))) :
          FreeMonoidalCategory (C × Bool))).hom ≫
      (𝟙 U ⊗ₘ ((β_ A V).inv ⊗ₘ 𝟙 A) : U ⊗ ((V ⊗ A) ⊗ A) ⟶ U ⊗ ((A ⊗ V) ⊗ A)) ≫
      (RibbonDiagramB.rowIso
        ((FreeMonoidalCategory.of (U, true)).tensor
          (((FreeMonoidalCategory.of (A, true)).tensor (.of (V, true))).tensor (.of (A, true))) :
            FreeMonoidalCategory (C × Bool))).inv ≫ 𝟙 _ ≫
        (tensorListIso signedObj [(U, true), (A, true), (V, true), (A, true)]).hom
  obtain ⟨-, hi⟩ := tensorListIso_four U V A A
  obtain ⟨hh, -⟩ := tensorListIso_four U A V A
  rw [hi, hh]
  show _ = _ ≫ 𝟙 _ ≫ (𝟙 _ ≫ (𝟙 U ⊗ₘ
      ((V ◁ 𝟙 (A ⊗ A) ≫ (α_ V A A).inv) ≫ ((𝟙 _ ≫ (𝟙 V ⊗ₘ 𝟙 A)) ⊗ₘ 𝟙 A)))) ≫ _ ≫
    ((𝟙 U ⊗ₘ (((𝟙 A ⊗ₘ 𝟙 V) ≫ 𝟙 _) ⊗ₘ 𝟙 A) ≫ ((α_ A V A).hom ≫ A ◁ 𝟙 (V ⊗ A))) ≫ 𝟙 _) ≫
      𝟙 _ ≫ _
  monoidal

end DefectTQFT.FRS

end
