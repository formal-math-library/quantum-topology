/-
A loop around the fragment leaves the vector.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.Fragment.ChartVectors
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.Fragment.LoopBase
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.LoopSketch.Value

/-!
# The loop in the chart of an insertion

The chart of space over the places from `-1` to `5` and the levels up to `17 / 5` lies over the
disc of radius `47 / 10` of an insertion.  It carries the sketches without and with a loop to what
two networks show there, and above it both show the middle line; hence the networks give one
vector.

## Main results

* `DefectTQFT.FRS.fillingVector_eq_of_loopChart`.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj Set Filter DGGPR
open RibbonGraphB (unitSquare IsSameCoupon)
open DGGPR.Spanning (column columnSlab)
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

/-- The chart of a loop lies over the disc of radius `47 / 10` of the insertion. -/
theorem discSq_chartSpace_lt {m : ℝ} {p : ℝ × ℝ × ℝ} (hp : p ∈ column) :
    discSq (chartSpace 5 (17 / 5) m p).1 < 2209 / 100 := by
  have hε := chartEps_pos
  have hε' := chartEps_le
  have hmo := (strictMono_chartLevel (show (1 : ℝ) ≤ 17 / 5 by norm_num)).monotone
  have h1 := hmo hp.2.1
  have h2 := hmo hp.2.2
  rw [chartLevel_of_nonpos _ (by norm_num : (-1 : ℝ) ≤ 0)] at h1
  rw [chartLevel_of_one_le _ (by norm_num : (1 : ℝ) ≤ 2)] at h2
  set y := chartLevel (17 / 5) p.2.2
  set x := -1 + (5 + 1) * p.2.1 with hx
  obtain ⟨u1, u2⟩ : (warp (x, y)).1 ∈ Icc (-1 : ℝ) 5 := by
    obtain ⟨x1, x2⟩ := hp.1.2
    have hend : ∀ e : ℝ, 2 / 5 ≤ |e - 1| → 2 / 5 ≤ |e - 3| → (warp (e, y)).1 = e := fun e he he' =>
      congrArg Prod.fst (warp_of_weight (q := (e, y)) (weights_of_far he he').1)
    have a := (strictMono_warp y).monotone (show -1 ≤ x by rw [hx]; linarith)
    have a' := (strictMono_warp y).monotone (show x ≤ 5 by rw [hx]; linarith)
    simp only [hend (-1) (by norm_num) (by norm_num)] at a
    simp only [hend 5 (by norm_num) (by norm_num)] at a'
    exact ⟨a, a'⟩
  have e : (chartSpace 5 (17 / 5) m p).1 = ((warp (x, y)).1, y) := rfl
  rw [e, discSq, lineShift_of_ge (show 1 / 2 ≤ y by linarith)]
  nlinarith

/-- The warp and the lift keep the rectangles of a loop. -/
theorem warp_keep_low {c : LoopCoupon} {x v : ℝ}
    (hx : x ∈ Icc (loopPlace c.rect.1.1) (loopPlace c.rect.1.2))
    (hv : v ∈ Icc c.rect.2.1 c.rect.2.2) :
    warp (-1 + (5 + 1) * x, v) = (-1 + (5 + 1) * x, v) ∧
      liftProfile v * liftWeight (-1 + (5 + 1) * x) = 0 := by
  have := chartEps_pos
  rcases le_or_gt 1 v with h | h
  · exact BulkFrame.warp_keep_high h
  obtain ⟨x1, x2⟩ := hx
  rw [loopPlace] at x1 x2
  obtain ⟨h1, h2⟩ : 7 / 5 ≤ -1 + (5 + 1) * x ∧ -1 + (5 + 1) * x ≤ 13 / 5 := by
    rcases c with c | _ | _ | _ | _ | _
    all_goals try cases c
    all_goals
      simp only [LoopCoupon.rect, BaseCoupon.toExit, ExitCoupon.rect, mem_Icc] at x1 x2 hv
      constructor <;> linarith [hv.1]
  have hw := weights_of_far (x := -1 + (5 + 1) * x) (le_abs.2 (Or.inl (by linarith)))
    (le_abs.2 (Or.inr (by linarith)))
  exact ⟨warp_of_weight hw.1, by rw [hw.2, mul_zero]⟩

section

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {b : X.Bulk}

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] [RightRigidCategory C] in
/-- The warped places over the levels of a chart are those over the levels of a higher one. -/
theorem GraphSketch.framePlaces_iff {S : GraphSketch C} {side : S.Ribbon → Option Bool}
    {right top top' : ℝ} (h : top ≤ top') {p : (ℝ × ℝ) × ℝ}
    (hp : p.1.2 ∈ Ioo (1 - 7 * chartEps) (top + chartEps)) :
    p ∈ S.framePlaces right top' side ↔ p ∈ S.framePlaces right top side := by
  constructor <;> rintro ⟨r, hr, y, ⟨hy, hy'⟩, rfl⟩
  · exact ⟨r, hr, y, ⟨hy, hp⟩, rfl⟩
  · exact ⟨r, hr, y, ⟨hy, hy'.1, hy'.2.trans_le (by linarith)⟩, rfl⟩

omit [RightRigidCategory C] in
theorem isFrameSketch_loopSketch (b : X.Bulk) :
    (loopSketch A (X.bulkField b)).IsFrameSketch b 5 LoopRibbon.side where
  slice r hr := by
    change LoopRibbon at r
    rcases r with q | _ | _ | _ | _ | _ | _
    all_goals try cases q
    all_goals first
      | (cases hr; done)
      | exact ⟨fun y => by simp only [loopSketch, loopPlace_plane]; rfl, rfl⟩
  column r above hr := by
    change LoopRibbon at r
    rcases r with q | _ | _ | _ | _ | _ | _
    all_goals try cases q
    all_goals
      simp only [LoopRibbon.side, BaseRibbon.side, Option.some.injEq, reduceCtorEq] at hr
    all_goals
      subst hr
      exact ⟨fun y => loopPlace_plane _, fun _ => rfl, rfl, le_rfl⟩
  columns above := by
    have := chartEps_pos
    refine ⟨(.base (if above then .left else .right) : LoopRibbon), ?_, ?_, ?_⟩ <;>
      cases above <;> simp [LoopRibbon.side, BaseRibbon.side, loopSketch, LoopRibbon.levels,
        BaseRibbon.levels, BaseRibbon.toExit, ExitRibbon.levels] <;> linarith

omit [RightRigidCategory C] in
/-- Above the levels of the chart both sketches are the middle line. -/
theorem framePlaces_above_chart {p : (ℝ × ℝ) × ℝ}
    (hp : p.1.2 ∉ Ioo (1 - 7 * chartEps) (17 / 5 + chartEps)) :
    p ∈ (baseSketch A (X.bulkField b)).framePlaces 5 9 BaseRibbon.side ↔
      p ∈ (loopSketch A (X.bulkField b)).framePlaces 5 9 LoopRibbon.side := by
  have := chartEps_pos
  have := chartEps_le
  have hline : ∀ y : ℝ, (warp (2, y)).1 = 2 := fun y =>
    congrArg Prod.fst (warp_of_weight (q := (2, y)) (weights_of_far (by norm_num) (by norm_num)).1)
  have e₀ : (baseSketch A (X.bulkField b)).frameCurve 5 BaseRibbon.exit =
      (loopSketch A (X.bulkField b)).frameCurve 5 LoopRibbon.out := by
    funext y
    simp only [GraphSketch.frameCurve, baseSketch, loopSketch, loopPlace_plane, BaseRibbon.place,
      LoopRibbon.place, hline]
  constructor
  · rintro ⟨r, hr, y, ⟨hy, hw⟩, rfl⟩
    have hy' : 17 / 5 + chartEps ≤ y := not_lt.1 fun h => hp ⟨hw.1, h⟩
    change BaseRibbon at r
    obtain rfl : r = .exit := by
      cases r <;> first
        | rfl
        | (simp only [baseSketch, BaseRibbon.levels, BaseRibbon.toExit, ExitRibbon.levels,
            mem_Icc] at hy
           exfalso
           linarith [hy.2])
    exact ⟨LoopRibbon.out, rfl, y, ⟨⟨show 121 / 40 ≤ y by linarith, hy.2⟩, hw⟩, by rw [e₀]⟩
  · rintro ⟨r, hr, y, ⟨hy, hw⟩, rfl⟩
    have hy' : 17 / 5 + chartEps ≤ y := not_lt.1 fun h => hp ⟨hw.1, h⟩
    obtain rfl := LoopRibbon.high_margin hy (by linarith)
    exact ⟨BaseRibbon.exit, rfl, y, ⟨⟨show 2 ≤ y by linarith, hy.2⟩, hw⟩, by rw [e₀]⟩

end

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : k} (Z : RTTheory k θ d)
  (hθ : TensorCat.IsModular k θ) (hd : d ^ 2 = TensorCat.premodularDim k θ)
  {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  {F : ∀ b, BulkFrame X b} {m κ : X.Bulk → ℝ}

include hθ hd in
/-- **A loop around the fragment of an insertion leaves the vector**, for a special algebra: two
networks which show in the disc of radius `47 / 10` of an insertion the sketches without and with
the loop, and elsewhere the same, give one vector. -/
theorem fillingVector_eq_of_loopChart (hμΔ : Δ[A] ≫ μ[A] = 𝟙 A)
    (h₀ : IsColumnData D F m κ) (b : X.Bulk) {H H' : Network X}
    (hH : {z ∈ H.strandFigure D.height | z.1.1 ∈ F b '' {q | discSq q < 2209 / 100}} =
      {z ∈ (F b).contents D (m b) (κ b)
          ((baseSketch A (X.bulkField b)).framePlaces 5 9 BaseRibbon.side) |
        z.1.1 ∈ F b '' {q | discSq q < 2209 / 100}})
    (hH' : {z ∈ H'.strandFigure D.height | z.1.1 ∈ F b '' {q | discSq q < 2209 / 100}} =
      {z ∈ (F b).contents D (m b) (κ b)
          ((loopSketch A (X.bulkField b)).framePlaces 5 9 LoopRibbon.side) |
        z.1.1 ∈ F b '' {q | discSq q < 2209 / 100}})
    (hc : {w ∈ H.couponFigure | ∃ q, (w.1 q).1 ∈ F b '' {q | discSq q < 2209 / 100}} =
      {w | ∃ c, w.2 = Arrow.mk ((baseSketch A (X.bulkField b)).morph c) ∧ IsSameCoupon
        (fun q : unitSquare =>
          (F b ((baseSketch A (X.bulkField b)).frameSquare 5 c (q : ℝ × ℝ)), (0 : ℝ))) w.1})
    (hc' : {w ∈ H'.couponFigure | ∃ q, (w.1 q).1 ∈ F b '' {q | discSq q < 2209 / 100}} =
      {w | ∃ c, w.2 = Arrow.mk ((loopSketch A (X.bulkField b)).morph c) ∧ IsSameCoupon
        (fun q : unitSquare =>
          (F b ((loopSketch A (X.bulkField b)).frameSquare 5 c (q : ℝ × ℝ)), (0 : ℝ))) w.1})
    (hout : Network.AgreeOn D.height H H' (F b '' {q | discSq q < 2209 / 100})ᶜ)
    {M M' : DecoratedCobordism DecoratedSurface.empty D.surface} (hM : IsCarried D H M)
    (hM' : IsCarried D H' M') :
    fillingVector Z.map Z.unit M = fillingVector Z.map Z.unit M' := by
  set G := F b
  set O : Set X.carrier := G '' {q | discSq q < 2209 / 100}
  set Sb := baseSketch A (X.bulkField b)
  set Sl := loopSketch A (X.bulkField b)
  have hm := h₀.pos b
  have htop : (17 / 5 : ℝ) ∈ Icc (1 : ℝ) 9 := ⟨by norm_num, by norm_num⟩
  have h9 : (9 : ℝ) ∈ Icc (1 : ℝ) 9 := ⟨by norm_num, le_rfl⟩
  have hr : (5 : ℝ) ∈ Ioc (-1 : ℝ) 11 := ⟨by norm_num, by norm_num⟩
  set e := chartLevelEquiv htop.1 with he
  have he' : ContDiff ℝ ∞ e := contDiff_chartLevel _
  have hv : ∀ t, e t = chartLevel (17 / 5) t := fun _ => rfl
  have e0 : e 0 = 1 - 6 * chartEps := by rw [hv, chartLevel_of_nonpos _ le_rfl]; ring
  have e1 : e 1 = 17 / 5 := chartLevel_one _
  have em : e (-1) = 1 - 7 * chartEps := by
    rw [hv, chartLevel_of_nonpos _ (by norm_num)]; ring
  have e2 : e 2 = 17 / 5 + chartEps := by
    rw [hv, chartLevel_of_one_le _ (by norm_num)]; ring
  have hlev : 1 - 6 * chartEps ∈ loopLevels ∧ (17 / 5 : ℝ) ∈ loopLevels ∧
      1 - 6 * chartEps < 17 / 5 := ⟨by simp [loopLevels], by simp [loopLevels],
    by linarith [chartEps_pos]⟩
  have hS₀ : (Sb.precomp e he').IsWindow 0 1 := Sb.isWindow_precomp (by
    rw [e0, e1]; exact isWindow_baseSketch A _ hlev.1 hlev.2.1 hlev.2.2)
  have hS₁ : (Sl.precomp e he').IsWindow 0 1 := Sl.isWindow_precomp (by
    rw [e0, e1]; exact isWindow_loopSketch A _ hlev.1 hlev.2.1 hlev.2.2)
  have hlo₀ : (Sb.precomp e he').IsStill (-1) 0 :=
    GraphSketch.IsStill.precomp _ (by rw [em, e0]; exact (isStill_baseSketch A _).1)
  have hhi₀ : (Sb.precomp e he').IsStill 1 2 :=
    GraphSketch.IsStill.precomp _ (by rw [e1, e2]; exact (isStill_baseSketch A _).2)
  have hlo₁ : (Sl.precomp e he').IsStill (-1) 0 :=
    GraphSketch.IsStill.precomp _ (by rw [em, e0]; exact (isStill_loopSketch A _).1)
  have hhi₁ : (Sl.precomp e he').IsStill 1 2 :=
    GraphSketch.IsStill.precomp _ (by rw [e1, e2]; exact (isStill_loopSketch A _).2)
  have hlow : ((Sl.precomp e he').row 0 hS₁.low).pts = ((Sb.precomp e he').row 0 hS₀.low).pts :=
    (GraphSketch.row_precomp _ e0 hS₁.low (isCut_loopSketch A _ hlev.1)).trans
      ((row_loopSketch_low A _).trans
        (GraphSketch.row_precomp _ e0 hS₀.low (isCut_baseSketch A _ hlev.1)).symm)
  have hhigh : ((Sl.precomp e he').row 1 hS₁.high).pts = ((Sb.precomp e he').row 1 hS₀.high).pts :=
    (GraphSketch.row_precomp _ e1 hS₁.high (isCut_loopSketch A _ hlev.2.1)).trans
      ((row_loopSketch_high A _).trans
        (GraphSketch.row_precomp _ e1 hS₀.high (isCut_baseSketch A _ hlev.2.1)).symm)
  set Φ := G.fragmentMap 5 (17 / 5) (m b)
  have hO : ∀ p ∈ column, (Φ p).1 ∈ O := fun p hp =>
    mem_image_of_mem _ (discSq_chartSpace_lt hp)
  have hslab : ∀ {x : X.carrier × ℝ}, x ∈ Φ '' columnSlab → x.1 ∈ O := by
    rintro _ ⟨p, hp, rfl⟩
    exact hO p (DGGPR.Spanning.columnSlab_subset_column hp)
  -- the places over the levels up to `9` in the slab
  have hcongr : ∀ (S : GraphSketch C) (side : S.Ribbon → Option Bool),
      {z ∈ G.contents D (m b) (κ b) (S.framePlaces 5 (17 / 5) side) | z.1 ∈ Φ '' columnSlab} =
        {z ∈ G.contents D (m b) (κ b) (S.framePlaces 5 9 side) | z.1 ∈ Φ '' columnSlab} :=
    fun S side => G.contents_slab_congr (Ioc_subset_Icc_self hr) htop
      (fun p hp => (G.framePlaces_mem (m := m b) hr htop hp).1)
      (fun p hp => (G.framePlaces_mem (m := m b) hr h9 hp).1)
      fun p hp => (GraphSketch.framePlaces_iff htop.2 hp).symm
  have hinside : ∀ (S : GraphSketch C) (side : S.Ribbon → Option Bool),
      ∀ p ∈ S.framePlaces 5 9 side, p.1.2 ∈ Ioo (1 - 7 * chartEps) (17 / 5 + chartEps) →
        (G p.1, (0 : ℝ)) ∈ Φ '' columnSlab := fun S side p hp hy =>
    (G.framePlaces_mem (m := m b) hr htop ((GraphSketch.framePlaces_iff htop.2 hy).1 hp)).2
  refine fillingVector_eq_of_sketches Z hθ hd
    (G.isSpaceMap_fragmentMap (D' := D) hr htop hm (h₀.below b))
    hS₀ hS₁ hlow hhigh
    (fun d₁ hf₁ => presentedVal_loopSketch_eq hθ.1.2 hμΔ (X.bulkField b) (X.bulkField_mem b).1
      (X.bulkField_mem b).2 e he' e0 e1 hS₀ hS₁ _ _ rfl rfl rfl hf₁)
    O hO ?_ ?_ (hc.trans ?_) (hc'.trans ?_) (fun z hs => ?_) (fun w hq => ?_) hM hM'
  · refine Eq.trans ?_ ((G.image_frameSketch (D := D) (κ := κ b) (isFrameSketch_baseSketch b) hr
      htop hm hS₀ hlo₀ hhi₀).trans (hcongr _ _)).symm
    exact Set.ext fun z =>
      ⟨fun h => ⟨((Set.ext_iff.1 hH z).1 ⟨h.1, hslab h.2⟩).1, h.2⟩,
        fun h => ⟨((Set.ext_iff.1 hH z).2 ⟨h.1, hslab h.2⟩).1, h.2⟩⟩
  · refine Eq.trans ?_ ((G.image_frameSketch (D := D) (κ := κ b) (isFrameSketch_loopSketch b) hr
      htop hm hS₁ hlo₁ hhi₁).trans (hcongr _ _)).symm
    exact Set.ext fun z =>
      ⟨fun h => ⟨((Set.ext_iff.1 hH' z).1 ⟨h.1, hslab h.2⟩).1, h.2⟩,
        fun h => ⟨((Set.ext_iff.1 hH' z).2 ⟨h.1, hslab h.2⟩).1, h.2⟩⟩
  · refine (G.coupons_frameSketch (S := Sb) htop.1 (m b) hS₀ (fun c => ?_)
      fun c x hx v hv => ?_).symm
    · change BaseCoupon at c
      have := chartEps_pos
      constructor <;> cases c <;>
        simp only [Sb, baseSketch, BaseCoupon.toExit, ExitCoupon.rect] <;> linarith
    · exact warp_keep_low (c := .base c) hx hv
  · refine (G.coupons_frameSketch (S := Sl) htop.1 (m b) hS₁ (fun c => ?_)
      fun c x hx v hv => ?_).symm
    · change LoopCoupon at c
      have := chartEps_pos
      constructor <;> rcases c with c | _ | _ | _ | _ | _
      all_goals try cases c
      all_goals
        simp only [Sl, loopSketch, LoopCoupon.rect, BaseCoupon.toExit, ExitCoupon.rect]
        linarith
    · exact warp_keep_low hx hv
  · by_cases hz : z.1.1 ∈ O
    · have a1 := Set.ext_iff.1 hH z
      have a2 := Set.ext_iff.1 hH' z
      simp only [mem_ofPred_eq, hz, and_true] at a1 a2
      exact a1.trans ((G.contents_iff_of_window (top := 17 / 5) (right := 5) (hinside Sb _)
        (hinside Sl _) (fun _ hy => framePlaces_above_chart hy) hs).trans a2.symm)
    · have a := Set.ext_iff.1 hout.1 z
      simpa only [mem_ofPred_eq, mem_compl_iff, hz, not_false_eq_true, and_true] using a
  · have ha := Set.ext_iff.1 hout.2 w
    have hex : ∃ q, (w.1 q).1 ∈ Oᶜ := ⟨⟨(0, 0), by simp [unitSquare]⟩, hq _⟩
    simpa only [mem_ofPred_eq, hex, and_true] using ha

end DefectTQFT.FRS

end
