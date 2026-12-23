/-
The crossing of the fragment with one exit.
-/
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.Fragment.ModelCuts
import Canon.Lemmas.DefectTQFT.FRS.Sketch.LaneSlab
import Canon.Lemmas.RibbonGraph.LaneBraid
import Canon.Lemmas.RibbonDiagram.Eval

/-!
# The crossing of the fragment with one exit

Between the bottom of the chart and the level `1 - 26/5 ε` the ribbon which comes from below the
field is bent over the ribbon of `V`.  This window reads as the braiding of `A` with `V` beside
`U`.

## Main results

* `DefectTQFT.FRS.readsAs_crossing`: the value of the window.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open TangleB.RibbonCat (signedObj)
open scoped ContDiff

noncomputable section

universe v u

namespace DefectTQFT.FRS

variable {C : Type u}

/-- A lane which stands at the centre. -/
def centreLane : Lanes 1 :=
  Lanes.slide (fun _ => 1 / 2) (fun _ => 1 / 2) (fun _ => ⟨by norm_num, by norm_num⟩)
    (fun _ => ⟨by norm_num, by norm_num⟩) (fun i j _ => Subsingleton.elim i j)
    (fun _ _ h => h)

theorem centreLane_pos (i : Fin 1) (t : ℝ) : centreLane.pos i t = (1 / 2, 1 / 2) := by
  show ((1 / 2 : ℝ), _) = _
  ring_nf

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The lane at the centre sweeps out the vertical ribbon of a row with one entry. -/
theorem figure_centreLane (a : C) :
    (centreLane.tracks (fun _ => a) fun _ => true).figure =
      (RibbonDiagramB.id (FreeMonoidalCategory.of (a, true)) : RibbonDiagramB C _ _).figure := by
  have hv : ∀ i s, (centreLane.tracks (fun _ => a) fun _ => true).velocity i s = (0, 0, 1) := by
    intro i s
    show ((deriv (centreLane.pos i) s).1, (deriv (centreLane.pos i) s).2, (1 : ℝ)) = _
    rw [funext (centreLane_pos i), deriv_const]
    rfl
  refine Prod.ext (Set.ext fun z => ?_) rfl
  show z ∈ (centreLane.tracks (fun _ => a) fun _ => true).figure.1 ↔
    z ∈ (RibbonDiagramB.point (a, true)).cylinder.1
  simp only [MovingPoints.figure, Boundary.cylinder, RibbonDiagramB.point, mem_ofPred_eq, hv,
    mem_singleton_iff, exists_eq_left]
  constructor
  · rintro ⟨i, s, hs, x, hx, y, hy, w, rfl⟩
    exact ⟨s, hs, x, hx, y, hy, w, by
      simp [MovingPoints.curve, MovingPoints.normal, Lanes.tracks, centreLane_pos, outward]⟩
  · rintro ⟨s, hs, x, hx, y, hy, w, rfl⟩
    exact ⟨0, s, hs, x, hx, y, hy, w, by
      simp [MovingPoints.curve, MovingPoints.normal, Lanes.tracks, centreLane_pos, outward]⟩

section

variable (A U V : C)

/-- The row `U, A, V` of the bottom. -/
abbrev crossBottom : FreeMonoidalCategory (C × Bool) :=
  .tensor (.of (U, true)) (.tensor (.of (A, true)) (.of (V, true)))

/-- The row `U, V, A` after the crossing. -/
abbrev crossTop : FreeMonoidalCategory (C × Bool) :=
  .tensor (.of (U, true)) (.tensor (.of (V, true)) (.of (A, true)))

/-- `A` over `V` beside `U`. -/
def overV : RibbonDiagramB C (crossBottom A U V) (crossTop A U V) :=
  (RibbonDiagramB.id (.of (U, true))).tensor
    (RibbonDiagramB.crossing (.of (A, true)) (.of (V, true)))

/-- The lanes of its drawing. -/
def overLanes : Lanes (1 + 2) :=
  centreLane.juxtapose Lanes.crossLanes

/-- The colours of the lanes. -/
abbrev overColour : Fin (1 + 2) → C :=
  ![U, A, V]

theorem figure_overV :
    (overV A U V).figure = (overLanes.tracks (overColour A U V) fun _ => true).figure := by
  rw [overLanes, Lanes.figure_juxtapose]
  refine Eq.symm (congrArg₂ (fun F G : Figure C => F.map (Block.tube fun _ => Block.lHalf) ⊔
    G.map (Block.tube fun _ => Block.rHalf)) ?_ ?_)
  · rw [show (fun i : Fin 1 => overColour A U V (Fin.castAdd 2 i)) = fun _ => U from
        funext fun i => by fin_cases i; rfl]
    exact figure_centreLane U
  · rw [show (fun i : Fin 2 => overColour A U V (Fin.natAdd 1 i)) = ![A, V] from
        funext fun i => by fin_cases i <;> rfl,
      show (fun _ : Fin 2 => true) = ![true, true] from funext fun i => by fin_cases i <;> rfl]
    exact Lanes.figure_crossLanes rfl rfl

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The places of the lanes at the two ends. -/
theorem overLanes_ends :
    (overLanes.pos 0 0 = (1 / 2, 1 / 4) ∧ overLanes.pos 1 0 = (1 / 2, 5 / 8) ∧
      overLanes.pos 2 0 = (1 / 2, 7 / 8)) ∧
    (overLanes.pos 0 1 = (1 / 2, 1 / 4) ∧ overLanes.pos 1 1 = (1 / 2, 7 / 8) ∧
      overLanes.pos 2 1 = (1 / 2, 5 / 8)) := by
  have e0 : (0 : Fin (1 + 2)) = Fin.castAdd 2 0 := rfl
  have e1 : (1 : Fin (1 + 2)) = Fin.natAdd 1 0 := rfl
  have e2 : (2 : Fin (1 + 2)) = Fin.natAdd 1 1 := rfl
  rw [e0, e1, e2]
  simp only [overLanes, Lanes.juxtapose, Fin.addCases_left, Fin.addCases_right, centreLane_pos,
    Block.lHalf, Block.rHalf, Block.app_rect, Lanes.crossLanes,
    braidLine_of_le _ (show (0 : ℝ) ≤ 1 / 9 by norm_num),
    braidLine_of_ge _ (show (8 / 9 : ℝ) ≤ 1 by norm_num)]
  norm_num

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem boundary_crossBottom :
    (RibbonDiagramB.boundary (crossBottom A U V)).pts =
      ((overLanes.tracks (overColour A U V) fun _ => true).boundary 0).pts := by
  show ((RibbonDiagramB.point (U, true)).tensor
    ((RibbonDiagramB.point (A, true)).tensor (RibbonDiagramB.point (V, true)))).pts = _
  obtain ⟨⟨h0, h1, h2⟩, -⟩ := overLanes_ends
  ext z
  simp [RibbonDiagramB.point, Boundary.tensor, Boundary.movePt, Block.app_rect, Block.lin_rect,
    MovingPoints.boundary, Lanes.tracks, h0, h1, h2, Fin.exists_fin_succ, Block.lHalf, Block.rHalf,
    eq_comm]
  norm_num
  tauto

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem boundary_crossTop :
    (RibbonDiagramB.boundary (crossTop A U V)).pts =
      ((overLanes.tracks (overColour A U V) fun _ => true).boundary 1).pts := by
  show ((RibbonDiagramB.point (U, true)).tensor
    ((RibbonDiagramB.point (V, true)).tensor (RibbonDiagramB.point (A, true)))).pts = _
  obtain ⟨-, h0, h1, h2⟩ := overLanes_ends
  ext z
  simp [RibbonDiagramB.point, Boundary.tensor, Boundary.movePt, Block.app_rect, Block.lin_rect,
    MovingPoints.boundary, Lanes.tracks, h0, h1, h2, Fin.exists_fin_succ, Block.lHalf, Block.rHalf,
    eq_comm]
  norm_num

end

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  (hθ : TensorCat.IsRibbon θ) (A : C) [FrobeniusObj A] {U V : C} (f : (U ⊗ A) ⊗ V ⟶ A)

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
/-- The product of three objects read with the unit at the end. -/
theorem tensorListIso_three (X Y Z : C) :
    (tensorListIso signedObj [(X, true), (Y, true), (Z, true)]).hom =
      (X ◁ Y ◁ (ρ_ Z).inv : X ⊗ (Y ⊗ Z) ⟶ X ⊗ (Y ⊗ (Z ⊗ 𝟙_ C))) := by
  show 𝟙 _ ≫ X ◁ (𝟙 _ ≫ Y ◁ ((ρ_ Z).inv ≫ Z ◁ 𝟙 (𝟙_ C))) = _
  simp

/-- **The bottom window of the fragment reads as `A` crossed over `V`.** -/
theorem readsAs_crossing (e : ℝ ≃o ℝ) (he : ContDiff ℝ ∞ e) {a b : ℝ}
    (ha : e a = 1 - 6 * chartEps) (hb : e b = 1 - 26 / 5 * chartEps) :
    ((exitSketch A f).precomp e he).ReadsAs hθ a b
      (w := [(U, true), (A, true), (V, true)]) (w' := [(U, true), (V, true), (A, true)])
      (U ◁ A ◁ (ρ_ V).hom ≫ U ◁ (β_ A V).hom ≫ U ◁ V ◁ (ρ_ A).inv :
        U ⊗ (A ⊗ (V ⊗ 𝟙_ C)) ⟶ U ⊗ (V ⊗ (A ⊗ 𝟙_ C))) := by
  have := chartEps_pos
  have := chartEps_le
  set S := (exitSketch A f).precomp e he
  have h : S.IsWindow a b := (exitSketch A f).isWindow_precomp (by
    rw [ha, hb]
    exact isWindow_exitSketch A f (by simp [exitLevels]) (by simp [exitLevels]) (by linarith))
  have hno : ∀ c, ¬(a < S.bot c ∧ S.top c < b) := by
    rintro c ⟨h1, h2⟩
    replace h1 : e a < (exitSketch A f).bot c := e.lt_symm_apply.1 h1
    replace h2 : (exitSketch A f).top c < e b := e.symm_apply_lt.1 h2
    rw [ha] at h1
    rw [hb] at h2
    cases c <;> simp only [exitSketch, ExitCoupon.rect] at h1 h2 <;> linarith
  let ρ : Fin (1 + 2) → S.Ribbon := ![ExitRibbon.left, ExitRibbon.into, ExitRibbon.right]
  have hρ : Function.Injective ρ :=
    (by decide : Function.Injective
      (![.left, .into, .right] : Fin 3 → ExitRibbon))
  have hall : ∀ r, S.start r < b → a < S.finish r → ∃ i, ρ i = r := by
    intro r h1 h2
    replace h1 : (exitSketch A f).start r < e b := e.symm_apply_lt.1 h1
    replace h2 : e a < (exitSketch A f).finish r := e.lt_symm_apply.1 h2
    rw [hb] at h1
    cases r <;> simp only [exitSketch, ExitRibbon.levels] at h1 <;>
      first
        | exact ⟨0, rfl⟩
        | exact ⟨1, rfl⟩
        | exact ⟨2, rfl⟩
        | (exfalso; linarith)
  have hspan : ∀ i, S.start (ρ i) < a ∧ b < S.finish (ρ i) := by
    intro i
    refine ⟨e.symm_apply_lt.2 ?_, e.lt_symm_apply.2 ?_⟩
    · show (ρ i : ExitRibbon).levels.1 < e a
      rw [ha]
      fin_cases i <;> simp [ρ, ExitRibbon.levels] <;> linarith
    · show e b < (ρ i : ExitRibbon).levels.2
      rw [hb]
      fin_cases i <;> simp [ρ, ExitRibbon.levels] <;> linarith
  obtain ⟨L, hLp, hfig, hlow, hhigh⟩ := GraphSketch.exists_lanes_of_through h hno ρ hρ hall hspan
  have hcol : (fun i => S.colour (ρ i)) = overColour A U V := funext fun i => by
    fin_cases i <;> rfl
  -- the layers
  have hsam : ∀ (top : Bool) (i : Fin (1 + 2)), L.pos i (level top) =
      (1 / 2, framePlace ((ρ i : ExitRibbon).place (e (cond top b a)))) := by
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
  have p0 : (warpedPath true (e a) = 1 ∧ warpedPath false (e a) = 3 ∧ intoPath (e a) = 2) :=
    margins_eq (by rw [ha]; constructor <;> linarith)
  have p1 : (warpedPath true (e b) = 1 ∧ warpedPath false (e b) = 3 ∧
      intoPath (e b) = 36 / 5) := by
    refine ⟨?_, ?_, intoPath_of_ge (by rw [hb]; linarith)⟩ <;>
      rw [warpedPath_of_band _ (by rw [hb]; linarith) (by rw [hb]; linarith)] <;>
      simp [columnSlot]
  obtain ⟨⟨m0, m1, m2⟩, n0, n1, n2⟩ := overLanes_ends
  have hs0 : Lanes.SameOrder L overLanes 0 0 := by
    refine ⟨fun i => L.fst_zero i, fun i => overLanes.fst_zero i, fun i j hij => ?_⟩
    have q := fun i => hsam false i
    simp only [level, Bool.false_eq_true, if_false, cond] at q
    rw [q i, q j] at hij
    fin_cases i <;> fin_cases j <;>
      simp [ρ, ExitRibbon.place, p0.1, p0.2.1, p0.2.2, framePlace_lt, m0, m1, m2] at hij ⊢ <;>
      linarith
  have hs1 : Lanes.SameOrder L overLanes 1 1 := by
    refine ⟨fun i => L.fst_one i, fun i => overLanes.fst_one i, fun i j hij => ?_⟩
    have q := fun i => hsam true i
    simp only [level, if_true, cond] at q
    rw [q i, q j] at hij
    fin_cases i <;> fin_cases j <;>
      simp [ρ, ExitRibbon.place, p1.1, p1.2.1, p1.2.2, framePlace_lt, n0, n1, n2] at hij ⊢ <;>
      linarith
  have hL : L.Layered (![2, 1, 0] : Fin (1 + 2) → ℝ) := by
    intro t i j hy hr
    rw [hLp, hLp] at hy ⊢
    set y := e (a + (b - a) * max 0 (min 1 t))
    have hy' : (ρ i : ExitRibbon).place y = (ρ j : ExitRibbon).place y := framePlace_inj.1 hy
    have hyI : y ∈ Icc (1 - 8 * chartEps) 1 := by
      have m : a + (b - a) * max 0 (min 1 t) ∈ Icc a b :=
        ⟨le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 h.lt.le) (le_max_left _ _)), by
          nlinarith [h.lt, max_le (zero_le_one' ℝ) (min_le_left (1 : ℝ) t)]⟩
      have n1 := e.monotone m.1
      have n2 := e.monotone m.2
      rw [ha] at n1
      rw [hb] at n2
      constructor <;> linarith
    have hU := warpedPath_mem true hyI
    have hV := warpedPath_mem false hyI
    have hI := intoPath_mem y
    simp only [columnSlot, Bool.false_eq_true, if_false, if_true, mem_Icc] at hU hV hI
    fin_cases i <;> fin_cases j <;> simp [ρ, ExitRibbon.place] at hy' hr ⊢ <;>
      first
        | (exfalso; linarith)
        | skip
    show (1 / 2 : ℝ) < sliceDepth (intoPath y) y
    have hne := ExitRibbon.sliceDepth_cross hyI hy'.symm
    refine lt_of_le_of_ne ?_ (Ne.symm hne)
    have hw : liftWeight (intoPath y) = -1 := by
      rw [← hy']
      exact (columnWeights_of_near false (x := warpedPath false y) (abs_le.2
        ⟨by simp only [columnSlot, Bool.false_eq_true, if_false]; linarith,
         by simp only [columnSlot, Bool.false_eq_true, if_false]; linarith⟩)).2.trans
          (by simp [columnSide])
    rw [sliceDepth, hw]
    linarith [(liftProfile_mem y).1]
  have hM : overLanes.Layered (![2, 1, 0] : Fin (1 + 2) → ℝ) :=
    Lanes.layered_juxtapose
      (fun t i j _ hr => absurd hr (by rw [Subsingleton.elim i j]; exact lt_irrefl _))
      (Lanes.layered_crossLanes (by simp [Fin.natAdd]))
  have hrank : Function.Injective (![2, 1, 0] : Fin (1 + 2) → ℝ) := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp at h ⊢
  have hw : (S.row a h.low).colWord = [(U, true), (A, true), (V, true)] := by
    refine (GraphSketch.colWord_row h.low [ρ 0, ρ 1, ρ 2] ?_ fun r => ?_).trans rfl
    · show List.Pairwise (fun r r' : ExitRibbon => framePlace (r.place (e a)) <
        framePlace (r'.place (e a))) [ExitRibbon.left, ExitRibbon.into, ExitRibbon.right]
      simp [ExitRibbon.place, p0.1, p0.2.1, p0.2.2, framePlace_lt]
      norm_num
    · refine ⟨fun hr => ?_, fun hr => ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        exacts [⟨(hspan 0).1, h.lt.trans (hspan 0).2⟩, ⟨(hspan 1).1, h.lt.trans (hspan 1).2⟩,
          ⟨(hspan 2).1, h.lt.trans (hspan 2).2⟩]
      · obtain ⟨i, rfl⟩ := hall r (hr.1.trans h.lt) hr.2
        fin_cases i <;> simp
  have hw' : (S.row b h.high).colWord = [(U, true), (V, true), (A, true)] := by
    refine (GraphSketch.colWord_row h.high [ρ 0, ρ 2, ρ 1] ?_ fun r => ?_).trans rfl
    · show List.Pairwise (fun r r' : ExitRibbon => framePlace (r.place (e b)) <
        framePlace (r'.place (e b))) [ExitRibbon.left, ExitRibbon.right, ExitRibbon.into]
      simp [ExitRibbon.place, p1.1, p1.2.1, p1.2.2, framePlace_lt]
      norm_num
    · refine ⟨fun hr => ?_, fun hr => ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        exacts [⟨(hspan 0).1.trans h.lt, (hspan 0).2⟩, ⟨(hspan 2).1.trans h.lt, (hspan 2).2⟩,
          ⟨(hspan 1).1.trans h.lt, (hspan 1).2⟩]
      · obtain ⟨i, rfl⟩ := hall r hr.1 (h.lt.trans hr.2)
        fin_cases i <;> simp
  have hr := GraphSketch.readsAs_of_eval hθ h ρ L overLanes hrank hL hM hs0 hs1 hfig hlow hhigh
    (overV A U V) (hcol ▸ boundary_crossBottom A U V) (hcol ▸ boundary_crossTop A U V)
    (hcol ▸ figure_overV A U V) hw hw' rfl rfl
  refine cast (congrArg (fun φ => S.ReadsAs hθ a b φ) ?_) hr
  refine Eq.symm ?_
  show _ = (tensorListIso signedObj [(U, true), (A, true), (V, true)]).inv ≫ 𝟙 _ ≫
    (RibbonDiagramB.rowIso (crossBottom A U V)).hom ≫
      (𝟙 U ⊗ₘ (β_ A V).hom : U ⊗ (A ⊗ V) ⟶ U ⊗ (V ⊗ A)) ≫
      (RibbonDiagramB.rowIso (crossTop A U V)).inv ≫ 𝟙 _ ≫
        (tensorListIso signedObj [(U, true), (V, true), (A, true)]).hom
  have hi : (tensorListIso signedObj [(U, true), (A, true), (V, true)]).inv =
      (U ◁ A ◁ (ρ_ V).hom : U ⊗ (A ⊗ (V ⊗ 𝟙_ C)) ⟶ U ⊗ (A ⊗ V)) := by
    refine Iso.inv_ext ?_
    rw [tensorListIso_three]
    show U ◁ A ◁ (ρ_ V).inv ≫ U ◁ A ◁ (ρ_ V).hom = 𝟙 (U ⊗ (A ⊗ V))
    simp only [← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id,
      MonoidalCategory.whiskerLeft_id]
  rw [hi, tensorListIso_three]
  show _ = _ ≫ 𝟙 _ ≫ (𝟙 _ ≫ (𝟙 U ⊗ₘ (𝟙 _ ≫ (𝟙 A ⊗ₘ 𝟙 V)))) ≫ _ ≫
    ((𝟙 U ⊗ₘ ((𝟙 V ⊗ₘ 𝟙 A) ≫ 𝟙 _)) ≫ 𝟙 _) ≫ 𝟙 _ ≫ _
  simp

end DefectTQFT.FRS

end
