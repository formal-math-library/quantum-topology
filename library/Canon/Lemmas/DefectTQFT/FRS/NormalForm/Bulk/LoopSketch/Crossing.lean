/-
The crossings of a loop around a fragment.
-/
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.LoopSketch.Cuts
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Standard.CrossingSlab
import Canon.Lemmas.DefectTQFT.FRS.Sketch.LaneSlab

/-!
# The crossings of a loop

Above its pair the loop passes under the ribbon of `U` and over that of `V`.  This window reads as
the two braidings side by side.

## Main results

* `DefectTQFT.FRS.readsAs_loopCrossing`: the value of the window.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB Autonomous
open TangleB.RibbonCat (signedObj)
open DefectTQFT.FrobeniusNetwork.Standard (crossings crossingLanes crossingRank crossingColour)
open scoped ContDiff Topology

noncomputable section

universe v u

namespace DefectTQFT.FRS

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  (hθ : TensorCat.IsRibbon θ) (A : C) [FrobeniusObj A] {U V : C} (f : (U ⊗ A) ⊗ V ⟶ A)

/-- **The window of the crossings reads as `U` over the left leg and the right leg over `V`.** -/
theorem readsAs_loopCrossing (e : ℝ ≃o ℝ) (he : ContDiff ℝ ∞ e) {a b : ℝ}
    (ha : e a = 1 - 57 / 10 * chartEps) (hb : e b = 1 - 51 / 10 * chartEps) :
    ((loopSketch A f).precomp e he).ReadsAs hθ a b
      (w := [(U, true), (A, true), (A, true), (V, true)])
      (w' := [(A, true), (U, true), (V, true), (A, true)])
      ((α_ U A (A ⊗ (V ⊗ 𝟙_ C))).inv ≫ (U ⊗ A) ◁ (A ◁ (ρ_ V).hom) ≫
        ((β_ U A).hom ⊗ₘ (β_ A V).hom) ≫ (A ⊗ U) ◁ (V ◁ (ρ_ A).inv) ≫
        (α_ A U (V ⊗ (A ⊗ 𝟙_ C))).hom :
        U ⊗ (A ⊗ (A ⊗ (V ⊗ 𝟙_ C))) ⟶ A ⊗ (U ⊗ (V ⊗ (A ⊗ 𝟙_ C)))) := by
  have := chartEps_pos
  have := chartEps_le
  set S := (loopSketch A f).precomp e he
  have h : S.IsWindow a b := (loopSketch A f).isWindow_precomp (by
    rw [ha, hb]
    exact isWindow_loopSketch A f (by simp [loopLevels]) (by simp [loopLevels]) (by linarith))
  have hno : ∀ c, ¬(a < S.bot c ∧ S.top c < b) := by
    rintro c ⟨h1, h2⟩
    replace h1 : e a < (loopSketch A f).bot c := e.lt_symm_apply.1 h1
    replace h2 : (loopSketch A f).top c < e b := e.symm_apply_lt.1 h2
    rw [ha] at h1
    rw [hb] at h2
    rcases c with c | _ | _ | _ | _ | _
    all_goals try cases c
    all_goals simp only [loopSketch, LoopCoupon.rect, BaseCoupon.toExit, ExitCoupon.rect] at h1 h2
    all_goals linarith
  let ρ : Fin 4 → S.Ribbon :=
    ![LoopRibbon.base .left, LoopRibbon.armLeft, LoopRibbon.armRight, LoopRibbon.base .right]
  have hρ : Function.Injective ρ :=
    (by decide : Function.Injective
      (![.base .left, .armLeft, .armRight, .base .right] : Fin 4 → LoopRibbon))
  have hall : ∀ r, S.start r < b → a < S.finish r → ∃ i, ρ i = r := by
    intro r h1 h2
    replace h1 : (loopSketch A f).start r < e b := e.symm_apply_lt.1 h1
    rw [hb] at h1
    rcases r with r | _ | _ | _ | _ | _ | _
    all_goals try cases r
    all_goals simp only [loopSketch, LoopRibbon.levels, BaseRibbon.levels, BaseRibbon.toExit,
      ExitRibbon.levels] at h1
    all_goals first
      | exact ⟨0, rfl⟩
      | exact ⟨1, rfl⟩
      | exact ⟨2, rfl⟩
      | exact ⟨3, rfl⟩
      | (exfalso; linarith)
  have hspan : ∀ i, S.start (ρ i) < a ∧ b < S.finish (ρ i) := by
    intro i
    refine ⟨e.symm_apply_lt.2 ?_, e.lt_symm_apply.2 ?_⟩
    · show (ρ i : LoopRibbon).levels.1 < e a
      rw [ha]
      fin_cases i <;> simp [ρ, LoopRibbon.levels, BaseRibbon.levels, BaseRibbon.toExit,
        ExitRibbon.levels] <;> linarith
    · show e b < (ρ i : LoopRibbon).levels.2
      rw [hb]
      fin_cases i <;> simp [ρ, LoopRibbon.levels, BaseRibbon.levels, BaseRibbon.toExit,
        ExitRibbon.levels] <;> linarith
  obtain ⟨L, hLp, hfig, hlow, hhigh⟩ := GraphSketch.exists_lanes_of_through h hno ρ hρ hall hspan
  have hcol : (fun i => S.colour (ρ i)) = crossingColour A U V := funext fun i => by
    fin_cases i <;> rfl
  have hsam : ∀ (top : Bool) (i : Fin 4), L.pos i (level top) =
      (1 / 2, loopPlace ((ρ i : LoopRibbon).place (e (cond top b a)))) := by
    intro top i
    have hp := hLp i (level top)
    have hd : S.depth (ρ i) (cond top b a) = 1 / 2 := by
      cases top
      exacts [(h.low.vertical _ (hspan i).1 (h.lt.trans (hspan i).2)).1,
        (h.high.vertical _ ((hspan i).1.trans h.lt) (hspan i).2).1]
    have ht : a + (b - a) * max 0 (min 1 (level top)) = cond top b a := by
      cases top <;> simp [level]
    rw [hp, ht, hd]
    rfl
  have hs : 29 / 10 ≤ √(861 / 100 : ℝ) := Real.le_sqrt_of_sq_le (by norm_num)
  have p0 : warpedPath true (e a) = 1 ∧ warpedPath false (e a) = 3 ∧
      loopWidth (e a) = 1 / 10 := by
    refine ⟨?_, ?_, loopWidth_of_le (by rw [ha]; linarith)⟩ <;>
      rw [warpedPath_of_band _ (by rw [ha]; linarith) (by rw [ha]; linarith)] <;>
      simp [columnSlot]
  have p1 : warpedPath true (e b) = 1 ∧ warpedPath false (e b) = 3 ∧
      29 / 10 ≤ loopWidth (e b) := by
    refine ⟨?_, ?_, hs.trans_eq
      (loopWidth_of_band (by rw [hb]; linarith) (by rw [hb]; linarith)).symm⟩ <;>
      rw [warpedPath_of_band _ (by rw [hb]; linarith) (by rw [hb]; linarith)] <;>
      simp [columnSlot]
  obtain ⟨m, n⟩ : (∀ i, (crossingLanes.pos i 0).2 = ![1 / 8, 3 / 8, 5 / 8, 7 / 8] i) ∧
      ∀ i, (crossingLanes.pos i 1).2 = ![3 / 8, 1 / 8, 7 / 8, 5 / 8] i := by
    constructor <;> intro i <;> fin_cases i <;>
      simp [crossingLanes, Lanes.juxtapose, Lanes.crossLanes, Block.lHalf, Block.rHalf,
        Block.app_rect, Fin.addCases, braidLine_of_le _ (show (0 : ℝ) ≤ 1 / 9 by norm_num),
        braidLine_of_ge _ (show (8 / 9 : ℝ) ≤ 1 by norm_num)] <;> norm_num
  have hs0 : Lanes.SameOrder L crossingLanes 0 0 := by
    refine ⟨fun i => L.fst_zero i, fun i => crossingLanes.fst_zero i, fun i j hij => ?_⟩
    have q := fun i => hsam false i
    simp only [level, Bool.false_eq_true, if_false, cond] at q
    rw [q i, q j] at hij
    rw [m i, m j]
    fin_cases i <;> fin_cases j <;>
      simp [ρ, LoopRibbon.place, BaseRibbon.toExit, ExitRibbon.place, p0.1, p0.2.1, p0.2.2,
        loopPlace_lt] at hij ⊢ <;>
      linarith
  have hs1 : Lanes.SameOrder L crossingLanes 1 1 := by
    refine ⟨fun i => L.fst_one i, fun i => crossingLanes.fst_one i, fun i j hij => ?_⟩
    have q := fun i => hsam true i
    simp only [level, if_true, cond] at q
    rw [q i, q j] at hij
    rw [n i, n j]
    fin_cases i <;> fin_cases j <;>
      simp [ρ, LoopRibbon.place, BaseRibbon.toExit, ExitRibbon.place, p1.1, p1.2.1,
        loopPlace_lt] at hij ⊢ <;>
      linarith [p1.2.2]
  have hL : L.Layered crossingRank := by
    intro t i j hy hr
    rw [hLp, hLp] at hy ⊢
    set y := e (a + (b - a) * max 0 (min 1 t))
    have hy' : (ρ i : LoopRibbon).place y = (ρ j : LoopRibbon).place y := loopPlace_inj.1 hy
    have hyI : y ∈ Ico (1 - 8 * chartEps) 1 := by
      have m : a + (b - a) * max 0 (min 1 t) ∈ Icc a b :=
        ⟨le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 h.lt.le) (le_max_left _ _)), by
          nlinarith [h.lt, max_le (zero_le_one' ℝ) (min_le_left (1 : ℝ) t)]⟩
      have n1 := e.monotone m.1
      have n2 := e.monotone m.2
      rw [ha] at n1
      rw [hb] at n2
      constructor <;> linarith
    have hU := warpedPath_mem true (Ico_subset_Icc_self hyI)
    have hV := warpedPath_mem false (Ico_subset_Icc_self hyI)
    have hW := loopWidth_mem y
    simp only [columnSlot, Bool.false_eq_true, if_false, if_true, mem_Icc] at hU hV hW
    fin_cases i <;> fin_cases j <;>
      simp [ρ, LoopRibbon.place, BaseRibbon.toExit, ExitRibbon.place, crossingRank] at hy' hr ⊢ <;>
      try (exfalso; linarith)
    · show sliceDepth (2 - loopWidth y) y < 1 / 2
      obtain ⟨e', hpos⟩ := sliceDepth_warpedPath true hyI
      rw [hy', e']
      simp [columnSide]
      linarith
    · show (1 / 2 : ℝ) < sliceDepth (2 + loopWidth y) y
      obtain ⟨e', hpos⟩ := sliceDepth_warpedPath false hyI
      rw [← hy', e']
      simp [columnSide]
      linarith
  have hrank : Function.Injective crossingRank := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [crossingRank] at h ⊢
  have hw : (S.row a h.low).colWord = [(U, true), (A, true), (A, true), (V, true)] := by
    refine (GraphSketch.colWord_row h.low [ρ 0, ρ 1, ρ 2, ρ 3] ?_ fun r => ?_).trans rfl
    · show List.Pairwise (fun r r' : LoopRibbon => loopPlace (r.place (e a)) <
        loopPlace (r'.place (e a))) [.base .left, .armLeft, .armRight, .base .right]
      simp [LoopRibbon.place, BaseRibbon.toExit, ExitRibbon.place, p0.1, p0.2.1, p0.2.2,
        loopPlace_lt]
      norm_num
    · refine ⟨fun hr => ?_, fun hr => ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        exacts [⟨(hspan 0).1, h.lt.trans (hspan 0).2⟩, ⟨(hspan 1).1, h.lt.trans (hspan 1).2⟩,
          ⟨(hspan 2).1, h.lt.trans (hspan 2).2⟩, ⟨(hspan 3).1, h.lt.trans (hspan 3).2⟩]
      · obtain ⟨i, rfl⟩ := hall r (hr.1.trans h.lt) hr.2
        fin_cases i <;> simp
  have hw' : (S.row b h.high).colWord = [(A, true), (U, true), (V, true), (A, true)] := by
    refine (GraphSketch.colWord_row h.high [ρ 1, ρ 0, ρ 3, ρ 2] ?_ fun r => ?_).trans rfl
    · show List.Pairwise (fun r r' : LoopRibbon => loopPlace (r.place (e b)) <
        loopPlace (r'.place (e b))) [.armLeft, .base .left, .base .right, .armRight]
      simp [LoopRibbon.place, BaseRibbon.toExit, ExitRibbon.place, p1.1, p1.2.1,
        loopPlace_lt]
      (repeat' apply And.intro) <;> linarith [p1.2.2]
    · refine ⟨fun hr => ?_, fun hr => ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        exacts [⟨(hspan 1).1.trans h.lt, (hspan 1).2⟩, ⟨(hspan 0).1.trans h.lt, (hspan 0).2⟩,
          ⟨(hspan 3).1.trans h.lt, (hspan 3).2⟩, ⟨(hspan 2).1.trans h.lt, (hspan 2).2⟩]
      · obtain ⟨i, rfl⟩ := hall r hr.1 (h.lt.trans hr.2)
        fin_cases i <;> simp
  have hr := GraphSketch.readsAs_of_eval hθ h ρ L crossingLanes hrank hL
    FrobeniusNetwork.Standard.layered_crossingLanes hs0 hs1 hfig hlow hhigh
    (crossings A U V)
    (hcol ▸ FrobeniusNetwork.Standard.boundary_crossingLanes_zero A U V)
    (hcol ▸ FrobeniusNetwork.Standard.boundary_crossingLanes_one A U V)
    (hcol ▸ FrobeniusNetwork.Standard.figure_crossings A U V) hw hw' rfl rfl
  refine cast (congrArg (fun φ => S.ReadsAs hθ a b φ) ?_) hr
  show (tensorListIso signedObj [(U, true), (A, true), (A, true), (V, true)]).inv ≫ 𝟙 _ ≫
    (RibbonDiagramB.rowIso (FreeMonoidalCategory.tensor
      (.tensor (.of (U, true)) (.of (A, true))) (.tensor (.of (A, true)) (.of (V, true))))).hom ≫
    ((β_ U A).hom ⊗ₘ (β_ A V).hom : (U ⊗ A) ⊗ (A ⊗ V) ⟶ (A ⊗ U) ⊗ (V ⊗ A)) ≫
    (RibbonDiagramB.rowIso (FreeMonoidalCategory.tensor
      (.tensor (.of (A, true)) (.of (U, true))) (.tensor (.of (V, true)) (.of (A, true))))).inv ≫
    𝟙 _ ≫ (tensorListIso signedObj [(A, true), (U, true), (V, true), (A, true)]).hom = _
  have h4 : ∀ X Y Z W : C,
      (tensorListIso signedObj [(X, true), (Y, true), (Z, true), (W, true)]).hom =
        (X ◁ Y ◁ Z ◁ (ρ_ W).inv : X ⊗ (Y ⊗ (Z ⊗ W)) ⟶ X ⊗ (Y ⊗ (Z ⊗ (W ⊗ 𝟙_ C)))) := by
    intro X Y Z W
    show 𝟙 _ ≫ X ◁ (𝟙 _ ≫ Y ◁ (𝟙 _ ≫ Z ◁ ((ρ_ W).inv ≫ W ◁ 𝟙 (𝟙_ C)))) = _
    simp
  have hi : (tensorListIso signedObj [(U, true), (A, true), (A, true), (V, true)]).inv =
      (U ◁ A ◁ A ◁ (ρ_ V).hom :
        U ⊗ (A ⊗ (A ⊗ (V ⊗ 𝟙_ C))) ⟶ U ⊗ (A ⊗ (A ⊗ V))) := by
    refine Iso.inv_ext ?_
    rw [h4]
    show U ◁ A ◁ A ◁ (ρ_ V).inv ≫ U ◁ A ◁ A ◁ (ρ_ V).hom = 𝟙 (U ⊗ (A ⊗ (A ⊗ V)))
    simp only [← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id,
      MonoidalCategory.whiskerLeft_id]
  rw [hi, h4]
  show _ ≫ 𝟙 _ ≫ ((U ◁ 𝟙 (A ⊗ (A ⊗ V)) ≫ (α_ U A (A ⊗ V)).inv) ≫
      ((𝟙 (U ⊗ A) ≫ (𝟙 U ⊗ₘ 𝟙 A)) ⊗ₘ (𝟙 (A ⊗ V) ≫ (𝟙 A ⊗ₘ 𝟙 V)))) ≫ _ ≫
    ((((𝟙 A ⊗ₘ 𝟙 U) ≫ 𝟙 (A ⊗ U)) ⊗ₘ ((𝟙 V ⊗ₘ 𝟙 A) ≫ 𝟙 (V ⊗ A))) ≫
      ((α_ A U (V ⊗ A)).hom ≫ A ◁ 𝟙 (U ⊗ (V ⊗ A)))) ≫ 𝟙 _ ≫ _ = _
  monoidal

end DefectTQFT.FRS

end
