/-
The crossings in the sketch of the ring.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.RingSketch.Cuts
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapSketch.Crossing

/-!
# The crossings in the sketch of the ring

Four windows of the sketch hold a crossing each: the right leg passes over the line of `V'`, the
middle leg over the left leg, the line of `V'` over the left leg, and the middle leg over the line
of `V`.  They read as braidings between the identities of the other ribbons.

## Main results

* `DefectTQFT.FRS.readsAs_rightOverCore`, `DefectTQFT.FRS.readsAs_middleOverLeft`,
  `DefectTQFT.FRS.readsAs_coreOverLeft`, `DefectTQFT.FRS.readsAs_middleOverLine`: the values.

This file is a lemma library.
-/

open CategoryTheory MonoidalCategory RibbonGraphB
open TangleB.RibbonCat (signedObj)

noncomputable section

universe v u

namespace DefectTQFT.FRS

/-- Two orders which agree along a list agree on its members. -/
theorem lt_of_pairwise_lt {α : Type*} {f g : α → ℝ} {l : List α}
    (hf : l.Pairwise fun i j => f i < f j) (hg : l.Pairwise fun i j => g i < g j) {i j : α}
    (hi : i ∈ l) (hj : j ∈ l) (h : f i < f j) : g i < g j := by
  let R : α → α → Prop := fun i j => (f i < f j → g i < g j) ∧ (f j < f i → g j < g i)
  have hR : l.Pairwise R :=
    (hf.and hg).imp fun h => ⟨fun _ => h.2, fun h' => absurd h' h.1.not_gt⟩
  have : Std.Symm R := ⟨fun _ _ h => ⟨h.2, h.1⟩⟩
  exact (hR.forall_of_forall (fun x _ => ⟨fun h => absurd h (lt_irrefl _),
    fun h => absurd h (lt_irrefl _)⟩) hi hj).1 h

/-- The comparison of the two products of five letters. -/
theorem tensorListIso_five {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] (X Y Z W U : C) :
    (tensorListIso signedObj [(X, true), (Y, true), (Z, true), (W, true), (U, true)]).hom =
        (X ◁ Y ◁ Z ◁ W ◁ (ρ_ U).inv :
          X ⊗ (Y ⊗ (Z ⊗ (W ⊗ U))) ⟶ X ⊗ (Y ⊗ (Z ⊗ (W ⊗ (U ⊗ 𝟙_ C))))) ∧
      (tensorListIso signedObj [(X, true), (Y, true), (Z, true), (W, true), (U, true)]).inv =
        (X ◁ Y ◁ Z ◁ W ◁ (ρ_ U).hom :
          X ⊗ (Y ⊗ (Z ⊗ (W ⊗ (U ⊗ 𝟙_ C)))) ⟶ X ⊗ (Y ⊗ (Z ⊗ (W ⊗ U)))) := by
  have h : (tensorListIso signedObj [(X, true), (Y, true), (Z, true), (W, true), (U, true)]).hom =
      (X ◁ Y ◁ Z ◁ W ◁ (ρ_ U).inv :
        X ⊗ (Y ⊗ (Z ⊗ (W ⊗ U))) ⟶ X ⊗ (Y ⊗ (Z ⊗ (W ⊗ (U ⊗ 𝟙_ C))))) := by
    show 𝟙 _ ≫ X ◁ (𝟙 _ ≫ Y ◁ (𝟙 _ ≫ Z ◁ (𝟙 _ ≫ W ◁ ((ρ_ U).inv ≫ U ◁ 𝟙 (𝟙_ C))))) = _
    simp
  refine ⟨h, Iso.inv_ext ?_⟩
  rw [h]
  show X ◁ Y ◁ Z ◁ W ◁ (ρ_ U).inv ≫ X ◁ Y ◁ Z ◁ W ◁ (ρ_ U).hom = 𝟙 (X ⊗ (Y ⊗ (Z ⊗ (W ⊗ U))))
  simp only [← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id,
    MonoidalCategory.whiskerLeft_id]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (A : C) [FrobeniusObj A] (V V' : C) [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ)

open RibbonDiagramB (endObjs rowIso) in
/-- A window of crossings in the sketch, drawn by lanes in the order of the ranks. -/
theorem readsAs_ringCrossing {a b : ℝ} (ha : a ∈ ringLevels) (hb : b ∈ ringLevels) (hab : a < b)
    (hc : ∀ c : RingCoupon, ¬(a < c.rect.2.1 ∧ c.rect.2.2 < b)) {n : ℕ}
    (track : Fin n → RingRibbon) (hinj : Function.Injective track)
    (hall : ∀ r : RingRibbon, r.levels.1 < b → a < r.levels.2 → ∃ i, track i = r)
    (hspan : ∀ i, (track i).levels.1 < a ∧ b < (track i).levels.2)
    {P Q : FreeMonoidalCategory (C × Bool)} {T : RibbonDiagramB C P Q} {M : Lanes n}
    {col : Fin n → C} (hT : IsLaned T M col)
    (hcol : ∀ i, (ringSketch A V V').colour (track i) = col i)
    (hM : M.Layered fun i => (track i).rank) (l l' : List (Fin n))
    (hl : l.Pairwise fun i j => (track i).place a < (track j).place a)
    (hm : l.Pairwise fun i j => (M.pos i 0).2 < (M.pos j 0).2)
    (hl' : l'.Pairwise fun i j => (track i).place b < (track j).place b)
    (hm' : l'.Pairwise fun i j => (M.pos i 1).2 < (M.pos j 1).2)
    (hmem : ∀ i, i ∈ l ∧ i ∈ l') {w w' : List (C × Bool)}
    (hw : l.map (fun i => (col i, true)) = w) (hw' : l'.map (fun i => (col i, true)) = w')
    (p : w.map signedObj = endObjs P) (q : endObjs Q = w'.map signedObj) :
    (ringSketch A V V').ReadsAs hθ a b ((tensorListIso signedObj w).inv ≫
      eqToHom (congrArg tensorList p) ≫ (rowIso P).hom ≫ RibbonDiagramB.eval θ T ≫
        (rowIso Q).inv ≫ eqToHom (congrArg tensorList q) ≫ (tensorListIso signedObj w').hom) := by
  refine GraphSketch.readsAs_of_laned (S := ringSketch A V V') hθ
    (isWindow_ringSketch A V V' ha hb hab) hc track hinj hall hspan hT hcol
    (rank := fun i => (track i).rank) (RingRibbon.rank_injective.comp hinj) hM
    (fun y hy i j hp hr => RingRibbon.cross
      ⟨(hspan i).1.le.trans hy.1, hy.2.trans (hspan i).2.le⟩
      ⟨(hspan j).1.le.trans hy.1, hy.2.trans (hspan j).2.le⟩ (ringPlace_inj.1 hp) hr)
    (fun i j h => lt_of_pairwise_lt hl hm (hmem i).1 (hmem j).1 (ringPlace_lt.1 h))
    (fun i j h => lt_of_pairwise_lt hl' hm' (hmem i).2 (hmem j).2 (ringPlace_lt.1 h))
    l l' (hl.imp ringPlace_lt.2) (hl'.imp ringPlace_lt.2) hmem hw hw' p q

/-- **The right leg over the line of `V'`.** -/
theorem readsAs_rightOverCore :
    (ringSketch A V V').ReadsAs hθ 3 5
      (w := [(V, true), (A, true), (A, true), (A, true), (V', true)])
      (w' := [(V, true), (A, true), (A, true), (V', true), (A, true)])
      (V ◁ A ◁ A ◁ ((α_ A V' _).inv ≫ (β_ A V').hom ▷ 𝟙_ C ≫ (α_ V' A _).hom) :
        V ⊗ (A ⊗ (A ⊗ (A ⊗ (V' ⊗ 𝟙_ C)))) ⟶ V ⊗ (A ⊗ (A ⊗ (V' ⊗ (A ⊗ 𝟙_ C))))) := by
  have key := readsAs_ringCrossing A V V' hθ (a := 3) (b := 5) (by simp [ringLevels])
    (by simp [ringLevels]) (by norm_num)
    (fun c => by cases c <;> simp only [RingCoupon.rect] <;> norm_num)
    (![.line, .left, .middle, .right, .core] : Fin (1 + (1 + (1 + 2))) → RingRibbon) (by decide)
    (fun r h1 h2 => by
      cases r <;> simp only [RingRibbon.levels] at h1 h2 <;>
        first
          | (exfalso; linarith)
          | exact ⟨0, rfl⟩
          | exact ⟨1, rfl⟩
          | exact ⟨2, rfl⟩
          | exact ⟨3, rfl⟩
          | exact ⟨4, rfl⟩)
    (fun i => by fin_cases i <;> norm_num [RingRibbon.levels])
    ((IsLaned.id_of V).tensor ((IsLaned.id_of A).tensor ((IsLaned.id_of A).tensor
      (IsLaned.crossing A V'))))
    (fun i => by fin_cases i <;> rfl)
    (Lanes.layered_juxtapose (Lanes.layered_one _ _) (Lanes.layered_juxtapose
      (Lanes.layered_one _ _) (Lanes.layered_juxtapose (Lanes.layered_one _ _)
        (Lanes.layered_crossLanes (by norm_num [Fin.natAdd, RingRibbon.rank])))))
    [0, 1, 2, 3, 4] [0, 1, 2, 4, 3]
    (by simp (discharger := norm_num) [RingRibbon.place, smoothStep_of_le, smoothStep_of_ge]
        norm_num)
    (by
      obtain ⟨a0, a1, b0, b1⟩ := IsLaned.crossLanes_ends
      rw [show (0 : Fin (1 + (1 + (1 + 2)))) = Fin.castAdd _ 0 from rfl,
        show (1 : Fin (1 + (1 + (1 + 2)))) = Fin.natAdd 1 (Fin.castAdd _ 0) from rfl,
        show (2 : Fin (1 + (1 + (1 + 2)))) = Fin.natAdd 1 (Fin.natAdd 1 (Fin.castAdd _ 0)) from rfl,
        show (3 : Fin (1 + (1 + (1 + 2)))) = Fin.natAdd 1 (Fin.natAdd 1 (Fin.natAdd 1 0)) from rfl,
        show (4 : Fin (1 + (1 + (1 + 2)))) = Fin.natAdd 1 (Fin.natAdd 1 (Fin.natAdd 1 1)) from rfl]
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, List.Pairwise.nil,
        forall_eq_or_imp, forall_eq, Lanes.juxtapose, Fin.addCases_left, Fin.addCases_right,
        centreLane_pos, a0, a1, Block.lHalf, Block.rHalf, Block.app_rect]
      norm_num)
    (by simp (discharger := norm_num) [RingRibbon.place, smoothStep_of_le, smoothStep_of_ge]
        norm_num)
    (by
      obtain ⟨a0, a1, b0, b1⟩ := IsLaned.crossLanes_ends
      rw [show (0 : Fin (1 + (1 + (1 + 2)))) = Fin.castAdd _ 0 from rfl,
        show (1 : Fin (1 + (1 + (1 + 2)))) = Fin.natAdd 1 (Fin.castAdd _ 0) from rfl,
        show (2 : Fin (1 + (1 + (1 + 2)))) = Fin.natAdd 1 (Fin.natAdd 1 (Fin.castAdd _ 0)) from rfl,
        show (3 : Fin (1 + (1 + (1 + 2)))) = Fin.natAdd 1 (Fin.natAdd 1 (Fin.natAdd 1 0)) from rfl,
        show (4 : Fin (1 + (1 + (1 + 2)))) = Fin.natAdd 1 (Fin.natAdd 1 (Fin.natAdd 1 1)) from rfl]
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, List.Pairwise.nil,
        forall_eq_or_imp, forall_eq, Lanes.juxtapose, Fin.addCases_left, Fin.addCases_right,
        centreLane_pos, b0, b1, Block.lHalf, Block.rHalf, Block.app_rect]
      norm_num)
    (fun i => by fin_cases i <;> simp) rfl rfl rfl rfl
  refine cast (congrArg (fun φ => (ringSketch A V V').ReadsAs hθ 3 5 φ) ?_) key
  refine Eq.symm ?_
  show _ = (tensorListIso signedObj
      [(V, true), (A, true), (A, true), (A, true), (V', true)]).inv ≫ 𝟙 _ ≫
    (𝟙 _ ≫ (𝟙 V ⊗ₘ (𝟙 _ ≫ (𝟙 A ⊗ₘ (𝟙 _ ≫ (𝟙 A ⊗ₘ (𝟙 _ ≫ (𝟙 A ⊗ₘ 𝟙 V'))))))) :
      V ⊗ (A ⊗ (A ⊗ (A ⊗ V'))) ⟶ V ⊗ (A ⊗ (A ⊗ (A ⊗ V')))) ≫
    (𝟙 V ⊗ₘ (𝟙 A ⊗ₘ (𝟙 A ⊗ₘ (β_ A V').hom)) :
      V ⊗ (A ⊗ (A ⊗ (A ⊗ V'))) ⟶ V ⊗ (A ⊗ (A ⊗ (V' ⊗ A)))) ≫
    ((𝟙 V ⊗ₘ ((𝟙 A ⊗ₘ ((𝟙 A ⊗ₘ ((𝟙 V' ⊗ₘ 𝟙 A) ≫ 𝟙 _)) ≫ 𝟙 _)) ≫ 𝟙 _)) ≫ 𝟙 _ :
      V ⊗ (A ⊗ (A ⊗ (V' ⊗ A))) ⟶ V ⊗ (A ⊗ (A ⊗ (V' ⊗ A)))) ≫ 𝟙 _ ≫
    (tensorListIso signedObj [(V, true), (A, true), (A, true), (V', true), (A, true)]).hom
  rw [(tensorListIso_five V A A A V').2, (tensorListIso_five V A A V' A).1]
  monoidal

/-- **The middle leg over the left leg.** -/
theorem readsAs_middleOverLeft :
    (ringSketch A V V').ReadsAs hθ (5) (7)
      (w := [(V, true), (A, true), (A, true), (V', true), (A, true)])
      (w' := [(V, true), (A, true), (A, true), (V', true), (A, true)])
      (V ◁ ((α_ A A _).inv ≫ (β_ A A).inv ▷ (V' ⊗ (A ⊗ 𝟙_ C)) ≫ (α_ A A _).hom) :
        V ⊗ (A ⊗ (A ⊗ (V' ⊗ (A ⊗ 𝟙_ C)))) ⟶ V ⊗ (A ⊗ (A ⊗ (V' ⊗ (A ⊗ 𝟙_ C))))) := by
  have key := readsAs_ringCrossing A V V' hθ (a := 5) (b := 7) (by simp [ringLevels])
    (by simp [ringLevels]) (by norm_num)
    (fun c => by cases c <;> simp only [RingCoupon.rect] <;> norm_num)
    (![.line, .left, .middle, .core, .right] : Fin (1 + (2 + (1 + 1))) → RingRibbon) (by decide)
    (fun r h1 h2 => by
      cases r <;> simp only [RingRibbon.levels] at h1 h2 <;>
        first
          | (exfalso; linarith)
          | exact ⟨0, rfl⟩
          | exact ⟨1, rfl⟩
          | exact ⟨2, rfl⟩
          | exact ⟨3, rfl⟩
          | exact ⟨4, rfl⟩)
    (fun i => by fin_cases i <;> norm_num [RingRibbon.levels])
    ((IsLaned.id_of V).tensor ((IsLaned.crossingInv A A).tensor
      ((IsLaned.id_of V').tensor (IsLaned.id_of A))))
    (fun i => by fin_cases i <;> rfl)
    (Lanes.layered_juxtapose (Lanes.layered_one _ _) (Lanes.layered_juxtapose
      (Lanes.layered_mirror
        (Lanes.layered_crossLanes (by norm_num [Fin.natAdd, Fin.castAdd, Fin.castLE,
          RingRibbon.rank])))
      (Lanes.layered_juxtapose (Lanes.layered_one _ _) (Lanes.layered_one _ _))))
    [0, 1, 2, 3, 4] [0, 2, 1, 3, 4]
    (by simp (discharger := norm_num) [RingRibbon.place, smoothStep_of_le, smoothStep_of_ge]
        norm_num)
    (by
      obtain ⟨a0, a1, b0, b1⟩ := IsLaned.crossLanes_ends
      rw [show (0 : Fin (1 + (2 + (1 + 1)))) =
          Fin.castAdd _ 0 from rfl,
        show (1 : Fin (1 + (2 + (1 + 1)))) =
          Fin.natAdd 1 (Fin.castAdd _ 0) from rfl,
        show (2 : Fin (1 + (2 + (1 + 1)))) =
          Fin.natAdd 1 (Fin.castAdd _ 1) from rfl,
        show (3 : Fin (1 + (2 + (1 + 1)))) =
          Fin.natAdd 1 (Fin.natAdd 2 (Fin.castAdd _ 0)) from rfl,
        show (4 : Fin (1 + (2 + (1 + 1)))) =
          Fin.natAdd 1 (Fin.natAdd 2 (Fin.natAdd 1 0)) from rfl]
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, List.Pairwise.nil,
        forall_eq_or_imp, forall_eq, Lanes.juxtapose, Lanes.mirror, Fin.addCases_left,
        Fin.addCases_right, centreLane_pos, a0, a1, Block.lHalf, Block.rHalf, Block.app_rect]
      norm_num)
    (by simp (discharger := norm_num) [RingRibbon.place, smoothStep_of_le, smoothStep_of_ge]
        norm_num)
    (by
      obtain ⟨a0, a1, b0, b1⟩ := IsLaned.crossLanes_ends
      rw [show (0 : Fin (1 + (2 + (1 + 1)))) =
          Fin.castAdd _ 0 from rfl,
        show (1 : Fin (1 + (2 + (1 + 1)))) =
          Fin.natAdd 1 (Fin.castAdd _ 0) from rfl,
        show (2 : Fin (1 + (2 + (1 + 1)))) =
          Fin.natAdd 1 (Fin.castAdd _ 1) from rfl,
        show (3 : Fin (1 + (2 + (1 + 1)))) =
          Fin.natAdd 1 (Fin.natAdd 2 (Fin.castAdd _ 0)) from rfl,
        show (4 : Fin (1 + (2 + (1 + 1)))) =
          Fin.natAdd 1 (Fin.natAdd 2 (Fin.natAdd 1 0)) from rfl]
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, List.Pairwise.nil,
        forall_eq_or_imp, forall_eq, Lanes.juxtapose, Lanes.mirror, Fin.addCases_left,
        Fin.addCases_right, centreLane_pos, b0, b1, Block.lHalf, Block.rHalf, Block.app_rect]
      norm_num)
    (fun i => by fin_cases i <;> simp) rfl rfl rfl rfl
  refine cast (congrArg (fun φ => (ringSketch A V V').ReadsAs hθ (5) (7) φ) ?_) key
  refine Eq.symm ?_
  show _ = (tensorListIso signedObj
      [(V, true), (A, true), (A, true), (V', true), (A, true)]).inv ≫ 𝟙 _ ≫
    (𝟙 _ ≫ (𝟙 V ⊗ₘ ((A ◁ 𝟙 (A ⊗ (V' ⊗ A)) ≫ (α_ A A (V' ⊗ A)).inv) ≫
        ((𝟙 _ ≫ (𝟙 A ⊗ₘ 𝟙 A)) ⊗ₘ (𝟙 _ ≫ (𝟙 V' ⊗ₘ 𝟙 A))))) :
      V ⊗ (A ⊗ (A ⊗ (V' ⊗ A))) ⟶ V ⊗ ((A ⊗ A) ⊗ (V' ⊗ A))) ≫
    (𝟙 V ⊗ₘ ((β_ A A).inv ⊗ₘ (𝟙 V' ⊗ₘ 𝟙 A)) :
      V ⊗ ((A ⊗ A) ⊗ (V' ⊗ A)) ⟶ V ⊗ ((A ⊗ A) ⊗ (V' ⊗ A))) ≫
    ((𝟙 V ⊗ₘ ((((𝟙 A ⊗ₘ 𝟙 A) ≫ 𝟙 _) ⊗ₘ ((𝟙 V' ⊗ₘ 𝟙 A) ≫ 𝟙 _)) ≫
        ((α_ A A (V' ⊗ A)).hom ≫ A ◁ 𝟙 (A ⊗ (V' ⊗ A))))) ≫ 𝟙 _ :
      V ⊗ ((A ⊗ A) ⊗ (V' ⊗ A)) ⟶ V ⊗ (A ⊗ (A ⊗ (V' ⊗ A)))) ≫ 𝟙 _ ≫
    (tensorListIso signedObj [(V, true), (A, true), (A, true), (V', true), (A, true)]).hom
  rw [(tensorListIso_five V A A V' A).1, (tensorListIso_five V A A V' A).2]
  monoidal

/-- **The line of `V'` over the left leg.** -/
theorem readsAs_coreOverLeft :
    (ringSketch A V V').ReadsAs hθ (7) (9)
      (w := [(V, true), (A, true), (A, true), (V', true), (A, true)])
      (w' := [(V, true), (A, true), (V', true), (A, true), (A, true)])
      (V ◁ A ◁ ((α_ A V' _).inv ≫ (β_ V' A).inv ▷ (A ⊗ 𝟙_ C) ≫ (α_ V' A _).hom) :
        V ⊗ (A ⊗ (A ⊗ (V' ⊗ (A ⊗ 𝟙_ C)))) ⟶ V ⊗ (A ⊗ (V' ⊗ (A ⊗ (A ⊗ 𝟙_ C))))) := by
  have key := readsAs_ringCrossing A V V' hθ (a := 7) (b := 9) (by simp [ringLevels])
    (by simp [ringLevels]) (by norm_num)
    (fun c => by cases c <;> simp only [RingCoupon.rect] <;> norm_num)
    (![.line, .middle, .left, .core, .right] : Fin (1 + (1 + (2 + 1))) → RingRibbon) (by decide)
    (fun r h1 h2 => by
      cases r <;> simp only [RingRibbon.levels] at h1 h2 <;>
        first
          | (exfalso; linarith)
          | exact ⟨0, rfl⟩
          | exact ⟨1, rfl⟩
          | exact ⟨2, rfl⟩
          | exact ⟨3, rfl⟩
          | exact ⟨4, rfl⟩)
    (fun i => by fin_cases i <;> norm_num [RingRibbon.levels])
    ((IsLaned.id_of V).tensor ((IsLaned.id_of A).tensor
      ((IsLaned.crossingInv V' A).tensor (IsLaned.id_of A))))
    (fun i => by fin_cases i <;> rfl)
    (Lanes.layered_juxtapose (Lanes.layered_one _ _)
      (Lanes.layered_juxtapose (Lanes.layered_one _ _)
      (Lanes.layered_juxtapose (Lanes.layered_mirror
        (Lanes.layered_crossLanes (by norm_num [Fin.natAdd, Fin.castAdd, Fin.castLE,
          RingRibbon.rank])))
      (Lanes.layered_one _ _))))
    [0, 1, 2, 3, 4] [0, 1, 3, 2, 4]
    (by simp (discharger := norm_num) [RingRibbon.place, smoothStep_of_le, smoothStep_of_ge]
        norm_num)
    (by
      obtain ⟨a0, a1, b0, b1⟩ := IsLaned.crossLanes_ends
      rw [show (0 : Fin (1 + (1 + (2 + 1)))) =
          Fin.castAdd _ 0 from rfl,
        show (1 : Fin (1 + (1 + (2 + 1)))) =
          Fin.natAdd 1 (Fin.castAdd _ 0) from rfl,
        show (2 : Fin (1 + (1 + (2 + 1)))) =
          Fin.natAdd 1 (Fin.natAdd 1 (Fin.castAdd _ 0)) from rfl,
        show (3 : Fin (1 + (1 + (2 + 1)))) =
          Fin.natAdd 1 (Fin.natAdd 1 (Fin.castAdd _ 1)) from rfl,
        show (4 : Fin (1 + (1 + (2 + 1)))) =
          Fin.natAdd 1 (Fin.natAdd 1 (Fin.natAdd 2 0)) from rfl]
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, List.Pairwise.nil,
        forall_eq_or_imp, forall_eq, Lanes.juxtapose, Lanes.mirror, Fin.addCases_left,
        Fin.addCases_right, centreLane_pos, a0, a1, Block.lHalf, Block.rHalf, Block.app_rect]
      norm_num)
    (by simp (discharger := norm_num) [RingRibbon.place, smoothStep_of_le, smoothStep_of_ge]
        norm_num)
    (by
      obtain ⟨a0, a1, b0, b1⟩ := IsLaned.crossLanes_ends
      rw [show (0 : Fin (1 + (1 + (2 + 1)))) =
          Fin.castAdd _ 0 from rfl,
        show (1 : Fin (1 + (1 + (2 + 1)))) =
          Fin.natAdd 1 (Fin.castAdd _ 0) from rfl,
        show (2 : Fin (1 + (1 + (2 + 1)))) =
          Fin.natAdd 1 (Fin.natAdd 1 (Fin.castAdd _ 0)) from rfl,
        show (3 : Fin (1 + (1 + (2 + 1)))) =
          Fin.natAdd 1 (Fin.natAdd 1 (Fin.castAdd _ 1)) from rfl,
        show (4 : Fin (1 + (1 + (2 + 1)))) =
          Fin.natAdd 1 (Fin.natAdd 1 (Fin.natAdd 2 0)) from rfl]
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, List.Pairwise.nil,
        forall_eq_or_imp, forall_eq, Lanes.juxtapose, Lanes.mirror, Fin.addCases_left,
        Fin.addCases_right, centreLane_pos, b0, b1, Block.lHalf, Block.rHalf, Block.app_rect]
      norm_num)
    (fun i => by fin_cases i <;> simp) rfl rfl rfl rfl
  refine cast (congrArg (fun φ => (ringSketch A V V').ReadsAs hθ (7) (9) φ) ?_) key
  refine Eq.symm ?_
  show _ = (tensorListIso signedObj
      [(V, true), (A, true), (A, true), (V', true), (A, true)]).inv ≫ 𝟙 _ ≫
    (𝟙 _ ≫ (𝟙 V ⊗ₘ (𝟙 _ ≫ (𝟙 A ⊗ₘ ((A ◁ 𝟙 (V' ⊗ A) ≫ (α_ A V' A).inv) ≫
        ((𝟙 _ ≫ (𝟙 A ⊗ₘ 𝟙 V')) ⊗ₘ 𝟙 A))))) :
      V ⊗ (A ⊗ (A ⊗ (V' ⊗ A))) ⟶ V ⊗ (A ⊗ ((A ⊗ V') ⊗ A))) ≫
    (𝟙 V ⊗ₘ (𝟙 A ⊗ₘ ((β_ V' A).inv ⊗ₘ 𝟙 A)) :
      V ⊗ (A ⊗ ((A ⊗ V') ⊗ A)) ⟶ V ⊗ (A ⊗ ((V' ⊗ A) ⊗ A))) ≫
    ((𝟙 V ⊗ₘ ((𝟙 A ⊗ₘ ((((𝟙 V' ⊗ₘ 𝟙 A) ≫ 𝟙 _) ⊗ₘ 𝟙 A) ≫
        ((α_ V' A A).hom ≫ V' ◁ 𝟙 (A ⊗ A)))) ≫ 𝟙 _)) ≫ 𝟙 _ :
      V ⊗ (A ⊗ ((V' ⊗ A) ⊗ A)) ⟶ V ⊗ (A ⊗ (V' ⊗ (A ⊗ A)))) ≫ 𝟙 _ ≫
    (tensorListIso signedObj [(V, true), (A, true), (V', true), (A, true), (A, true)]).hom
  rw [(tensorListIso_five V A V' A A).1, (tensorListIso_five V A A V' A).2]
  monoidal

/-- **The middle leg over the line of `V`.** -/
theorem readsAs_middleOverLine :
    (ringSketch A V V').ReadsAs hθ (27 / 2) (259 / 16)
      (w := [(V, true), (A, true), (V', true), (A, true)])
      (w' := [(A, true), (V, true), (V', true), (A, true)])
      ((α_ V A _).inv ≫ (β_ A V).inv ▷ (V' ⊗ (A ⊗ 𝟙_ C)) ≫ (α_ A V _).hom :
        V ⊗ (A ⊗ (V' ⊗ (A ⊗ 𝟙_ C))) ⟶ A ⊗ (V ⊗ (V' ⊗ (A ⊗ 𝟙_ C)))) := by
  have key := readsAs_ringCrossing A V V' hθ (a := 27 / 2) (b := 259 / 16) (by simp [ringLevels])
    (by simp [ringLevels]) (by norm_num)
    (fun c => by cases c <;> simp only [RingCoupon.rect] <;> norm_num)
    (![.line, .middle, .core, .exit] : Fin (2 + (1 + 1)) → RingRibbon) (by decide)
    (fun r h1 h2 => by
      cases r <;> simp only [RingRibbon.levels] at h1 h2 <;>
        first
          | (exfalso; linarith)
          | exact ⟨0, rfl⟩
          | exact ⟨1, rfl⟩
          | exact ⟨2, rfl⟩
          | exact ⟨3, rfl⟩)
    (fun i => by fin_cases i <;> norm_num [RingRibbon.levels])
    ((IsLaned.crossingInv A V).tensor ((IsLaned.id_of V').tensor (IsLaned.id_of A)))
    (fun i => by fin_cases i <;> rfl)
    (Lanes.layered_juxtapose (Lanes.layered_mirror
        (Lanes.layered_crossLanes (by norm_num [Fin.natAdd, Fin.castAdd, Fin.castLE,
          RingRibbon.rank])))
      (Lanes.layered_juxtapose (Lanes.layered_one _ _) (Lanes.layered_one _ _)))
    [0, 1, 2, 3] [1, 0, 2, 3]
    (by simp (discharger := norm_num) [RingRibbon.place, smoothStep_of_le, smoothStep_of_ge]
        norm_num)
    (by
      obtain ⟨a0, a1, b0, b1⟩ := IsLaned.crossLanes_ends
      rw [show (0 : Fin (2 + (1 + 1))) =
          Fin.castAdd _ 0 from rfl,
        show (1 : Fin (2 + (1 + 1))) =
          Fin.castAdd _ 1 from rfl,
        show (2 : Fin (2 + (1 + 1))) =
          Fin.natAdd 2 (Fin.castAdd _ 0) from rfl,
        show (3 : Fin (2 + (1 + 1))) =
          Fin.natAdd 2 (Fin.natAdd 1 0) from rfl]
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, List.Pairwise.nil,
        forall_eq_or_imp, forall_eq, Lanes.juxtapose, Lanes.mirror, Fin.addCases_left,
        Fin.addCases_right, centreLane_pos, a0, a1, Block.lHalf, Block.rHalf, Block.app_rect]
      norm_num)
    (by simp (discharger := norm_num) [RingRibbon.place, smoothStep_of_ge]
        norm_num)
    (by
      obtain ⟨a0, a1, b0, b1⟩ := IsLaned.crossLanes_ends
      rw [show (0 : Fin (2 + (1 + 1))) =
          Fin.castAdd _ 0 from rfl,
        show (1 : Fin (2 + (1 + 1))) =
          Fin.castAdd _ 1 from rfl,
        show (2 : Fin (2 + (1 + 1))) =
          Fin.natAdd 2 (Fin.castAdd _ 0) from rfl,
        show (3 : Fin (2 + (1 + 1))) =
          Fin.natAdd 2 (Fin.natAdd 1 0) from rfl]
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, List.Pairwise.nil,
        forall_eq_or_imp, forall_eq, Lanes.juxtapose, Lanes.mirror, Fin.addCases_left,
        Fin.addCases_right, centreLane_pos, b0, b1, Block.lHalf, Block.rHalf, Block.app_rect]
      norm_num)
    (fun i => by fin_cases i <;> simp) rfl rfl rfl rfl
  refine cast (congrArg (fun φ => (ringSketch A V V').ReadsAs hθ (27 / 2) (259 / 16) φ) ?_) key
  refine Eq.symm ?_
  show _ = (tensorListIso signedObj [(V, true), (A, true), (V', true), (A, true)]).inv ≫ 𝟙 _ ≫
    ((V ◁ 𝟙 (A ⊗ (V' ⊗ A)) ≫ (α_ V A (V' ⊗ A)).inv) ≫
        ((𝟙 _ ≫ (𝟙 V ⊗ₘ 𝟙 A)) ⊗ₘ (𝟙 _ ≫ (𝟙 V' ⊗ₘ 𝟙 A))) :
      V ⊗ (A ⊗ (V' ⊗ A)) ⟶ (V ⊗ A) ⊗ (V' ⊗ A)) ≫
    ((β_ A V).inv ⊗ₘ (𝟙 V' ⊗ₘ 𝟙 A) : (V ⊗ A) ⊗ (V' ⊗ A) ⟶ (A ⊗ V) ⊗ (V' ⊗ A)) ≫
    ((((𝟙 A ⊗ₘ 𝟙 V) ≫ 𝟙 _) ⊗ₘ ((𝟙 V' ⊗ₘ 𝟙 A) ≫ 𝟙 _)) ≫
        ((α_ A V (V' ⊗ A)).hom ≫ A ◁ 𝟙 (V ⊗ (V' ⊗ A))) :
      (A ⊗ V) ⊗ (V' ⊗ A) ⟶ A ⊗ (V ⊗ (V' ⊗ A))) ≫ 𝟙 _ ≫
    (tensorListIso signedObj [(A, true), (V, true), (V', true), (A, true)]).hom
  rw [(tensorListIso_four V A V' A).2, (tensorListIso_four A V V' A).1]
  monoidal

end DefectTQFT.FRS

end
