/-
Sketches read through the charts of space around bulk fields.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.Fragment.Chart
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.Fragment.Contents
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.Fragment.SketchColumn
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.Fragment.Models

/-!
# Sketches in the charts around bulk fields

The chart `fragmentMap right top m` carries a cube over the places from `-1` to `right` and the
levels about those up to `top`.  A sketch over the levels whose ribbons are either standard
columns, made vertical by the warp, or run in the slice, shows there the two columns and the
warped graphs, framed upwards; rectangles which the warp and the lift keep show as they are.

## Main definitions

* `DefectTQFT.FRS.GraphSketch.IsFrameSketch`: such sketches.
* `DefectTQFT.FRS.GraphSketch.framePlaces`: their warped places, with slopes.
* `DefectTQFT.FRS.GraphSketch.frameSquare`: their rectangles in the plane of the frame.
* `DefectTQFT.FRS.BulkFrame.chartPush`: the push of coloured points by a chart.

## Main results

* `DefectTQFT.FRS.BulkFrame.image_frameSketch`: the ribbons in the slab.
* `DefectTQFT.FRS.BulkFrame.coupons_frameSketch`: the rectangles.
-/

open CategoryTheory MonoidalCategory Set Filter Function
open RibbonGraphB (Figure unitSquare IsSameCoupon)
open DGGPR.Spanning (column columnSlab)
open DefectTQFT.RT (drawingColumn)
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

/-- Still intervals of a sketch over rescaled heights. -/
theorem GraphSketch.IsStill.precomp {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {S : GraphSketch C} {lo hi : ℝ} {e : ℝ ≃o ℝ} (he : ContDiff ℝ ∞ e)
    (hs : S.IsStill (e lo) (e hi)) : (S.precomp e he).IsStill lo hi := by
  intro r h hh hlt
  obtain ⟨h1, h2, h3⟩ := hs r (e h) ⟨e.symm_apply_le.1 hh.1, e.le_symm_apply.1 hh.2⟩
    ⟨e.lt_iff_lt.2 hlt.1, e.lt_iff_lt.2 hlt.2⟩
  exact ⟨e.symm_apply_le.2 h1, e.le_symm_apply.2 h2,
    fun h' hh' => h3 (e h') ⟨e.le_iff_le.2 hh'.1, e.le_iff_le.2 hh'.2⟩⟩

/-- The levels over the slab of a chart. -/
theorem chartLevel_window {top : ℝ} (htop : 1 ≤ top) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 2) :
    chartLevel top t ∈ Ioo (1 - 7 * chartEps) (top + chartEps) := by
  have h1 := strictMono_chartLevel htop ht.1
  have h2 := strictMono_chartLevel htop ht.2
  rw [chartLevel_of_nonpos top (by norm_num : (-1 : ℝ) ≤ 0)] at h1
  rw [chartLevel_of_one_le top (by norm_num : (1 : ℝ) ≤ 2)] at h2
  exact ⟨by linarith, by linarith⟩

/-- The heights in the cube of the levels over the slab. -/
theorem chartLevel_symm_window {top : ℝ} (htop : 1 ≤ top) {y : ℝ}
    (hy : y ∈ Ioo (1 - 7 * chartEps) (top + chartEps)) :
    (chartLevelEquiv htop).symm y ∈ Ioo (-1 : ℝ) 2 := by
  refine ⟨(chartLevelEquiv htop).lt_symm_apply.2 ?_, (chartLevelEquiv htop).symm_apply_lt.2 ?_⟩
  · show chartLevel top (-1) < y
    rw [chartLevel_of_nonpos top (by norm_num : (-1 : ℝ) ≤ 0)]
    linarith [hy.1]
  · show y < chartLevel top 2
    rw [chartLevel_of_one_le top (by norm_num : (1 : ℝ) ≤ 2)]
    linarith [hy.2]

/-- The coordinates of a point of a sketch over the levels. -/
theorem chartPlane_cube (right top x t : ℝ) :
    chartPlane right top (x, (t - 0) / (1 - 0)) = (-1 + (right + 1) * x, chartLevel top t) := by
  simp [chartPlane]

/-- In the slice a point of the warped plane has height `0`. -/
theorem chartSpace_slice (right top x t m : ℝ) :
    chartSpace right top m
        (sliceDepth (-1 + (right + 1) * x) (chartLevel top t), x, (t - 0) / (1 - 0)) =
      (warp (-1 + (right + 1) * x, chartLevel top t), 0) := by
  simp only [chartSpace, chartPlane_cube, sliceDepth]
  exact Prod.ext rfl (by ring)

/-- The warp and the lift at the path of a standard column. -/
theorem chartSpace_slot (above : Bool) {right top x t m : ℝ}
    (ht : 1 - 8 * chartEps ≤ chartLevel top t)
    (hx : -1 + (right + 1) * x = warpedPath above (chartLevel top t)) :
    chartSpace right top m (1 / 2, x, (t - 0) / (1 - 0)) =
      ((columnSlot above * chartLevel top t, chartLevel top t),
        m * liftProfile (chartLevel top t) * columnSide above) := by
  simp only [chartSpace, chartPlane_cube, hx, sub_self, mul_zero, zero_add]
  rcases le_or_gt (chartLevel top t) 1 with h | h
  · obtain ⟨h1, h2⟩ := BulkFrame.warp_slot above ⟨ht, h⟩
    rw [show warpedPath above (chartLevel top t) =
      columnSlot above * (chartLevel top t - warpGain (chartLevel top t)) from rfl, h1, h2]
  · have hg : warpGain (chartLevel top t) = 0 :=
      warpGain_eq_zero (Or.inr (by linarith [chartEps_pos]))
    rw [warp_of_gain (q := (warpedPath above (chartLevel top t), chartLevel top t)) hg,
      liftProfile_of_one_le h.le, warpedPath, hg]
    simp

/-- The reparametrisation of a square by the levels. -/
theorem exists_levelSquare (e : ℝ ≃o ℝ) (bot top : ℝ) (h : bot < top) :
    ∃ ρ : unitSquare ≃ₜ unitSquare, (∀ q : unitSquare,
      (ρ q : ℝ × ℝ) = ((q : ℝ × ℝ).1, (e (e.symm bot +
        (e.symm top - e.symm bot) * (q : ℝ × ℝ).2) - bot) / (top - bot))) ∧
      (∀ q : unitSquare, ((ρ q : ℝ × ℝ).2 = 0 ↔ (q : ℝ × ℝ).2 = 0) ∧
        ((ρ q : ℝ × ℝ).2 = 1 ↔ (q : ℝ × ℝ).2 = 1)) ∧
      ∀ q q' : unitSquare, (q : ℝ × ℝ).2 = (q' : ℝ × ℝ).2 →
        (q : ℝ × ℝ).2 = 0 ∨ (q : ℝ × ℝ).2 = 1 →
          (q : ℝ × ℝ).1 ≤ (q' : ℝ × ℝ).1 → (ρ q : ℝ × ℝ).1 ≤ (ρ q' : ℝ × ℝ).1 := by
  have hd : 0 < e.symm top - e.symm bot :=
    sub_pos.2 (e.symm.strictMono h)
  have hD : 0 < top - bot := sub_pos.2 h
  set φ : ℝ → ℝ := fun u => (e (e.symm bot +
    (e.symm top - e.symm bot) * u) - bot) / (top - bot) with hφ
  have hmono : StrictMono φ := fun u u' hu =>
    (div_lt_div_iff_of_pos_right hD).2 (sub_lt_sub_right
      (e.strictMono (by nlinarith)) _)
  have h0 : φ 0 = 0 := by simp [hφ]
  have h1 : φ 1 = 1 := by
    simp [hφ, div_self hD.ne']
  have hsurj : Surjective φ := fun v => by
    refine ⟨(e.symm (bot + (top - bot) * v) - e.symm bot) /
      (e.symm top - e.symm bot), ?_⟩
    simp only [hφ]
    rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel, OrderIso.apply_symm_apply, add_sub_cancel_left,
      mul_div_cancel_left₀ _ hD.ne']
  set g := (StrictMono.orderIsoOfSurjective φ hmono hsurj).toHomeomorph
  have he : ∀ u, g u = φ u := fun _ => rfl
  refine ⟨((Homeomorph.refl ℝ).prodCongr g).subtype fun q => ?_, fun q => Prod.ext rfl rfl,
    fun q => ?_, fun q q' _ _ h => h⟩
  · show (_ ∧ _) ↔ ((_ : ℝ) ∈ Icc (0 : ℝ) 1 ∧ φ q.2 ∈ Icc (0 : ℝ) 1)
    refine and_congr Iff.rfl ?_
    simp only [mem_Icc]
    conv_rhs => rw [← h0, ← h1]
    exact (and_congr hmono.le_iff_le hmono.le_iff_le).symm
  · show (φ (q : ℝ × ℝ).2 = 0 ↔ _) ∧ (φ (q : ℝ × ℝ).2 = 1 ↔ _)
    constructor
    · conv_lhs => rw [← h0]
      exact hmono.injective.eq_iff
    · conv_lhs => rw [← h1]
      exact hmono.injective.eq_iff

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X} {b : X.Bulk}
  {right top m κ : ℝ}

namespace GraphSketch

/-- A sketch in the frame of `b` over the levels, the place `p` standing for `-1 + (right + 1) p`:
every ribbon is one of the two standard columns, made vertical by the warp, or runs in the slice
and has the colour of the algebra. -/
structure IsFrameSketch (S : GraphSketch C) (b : X.Bulk) (right : ℝ)
    (side : S.Ribbon → Option Bool) : Prop where
  slice : ∀ r, side r = none →
    (∀ y, S.depth r y = sliceDepth (-1 + (right + 1) * S.path r y) y) ∧ S.colour r = A
  column : ∀ r above, side r = some above →
    (∀ y, -1 + (right + 1) * S.path r y = warpedPath above y) ∧ (∀ y, S.depth r y = 1 / 2) ∧
      S.colour r = (if above then X.bulkLeft b else X.bulkRight b) ∧ S.finish r ≤ 1
  columns : ∀ above, ∃ r, side r = some above ∧ S.start r ≤ 1 - 7 * chartEps ∧ 1 ≤ S.finish r

/-- The warped place of a ribbon of a frame sketch. -/
def frameCurve (S : GraphSketch C) (right : ℝ) (r : S.Ribbon) (y : ℝ) : ℝ :=
  (warp (-1 + (right + 1) * S.path r y, y)).1

/-- The warped places of the ribbons in the slice over the levels of a chart, with their
slopes. -/
def framePlaces (S : GraphSketch C) (right top : ℝ) (side : S.Ribbon → Option Bool) :
    Set ((ℝ × ℝ) × ℝ) :=
  {p | ∃ r, side r = none ∧ ∃ y ∈ Icc (S.start r) (S.finish r) ∩
    Ioo (1 - 7 * chartEps) (top + chartEps),
      p = ((S.frameCurve right r y, y), deriv (S.frameCurve right r) y)}

/-- A rectangle of a frame sketch in the plane of the frame. -/
def frameSquare (S : GraphSketch C) (right : ℝ) (c : S.Coupon) (q : ℝ × ℝ) : ℝ × ℝ :=
  (-1 + (right + 1) * (S.left c + (S.right c - S.left c) * q.1),
    S.bot c + q.2 * (S.top c - S.bot c))

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] [RightRigidCategory C] in
theorem contDiff_frameCurve (S : GraphSketch C) (right : ℝ) (r : S.Ribbon) :
    ContDiff ℝ ∞ (S.frameCurve right r) :=
  contDiff_fst.comp (contDiff_warp.comp
    ((contDiff_const.add (contDiff_const.mul (S.contDiff_path r))).prodMk contDiff_id))

end GraphSketch

namespace BulkFrame

variable (F : BulkFrame X b)

/-- The chart pushes points of ribbons with direction, framing and colour. -/
def chartPush (right top m : ℝ) (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :
    Σ x : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
      TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C :=
  ⟨F.fragmentMap right top m z.1,
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (F.fragmentMap right top m) z.1 z.2.1,
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (F.fragmentMap right top m) z.1 z.2.2.1,
    z.2.2.2⟩

omit [RightRigidCategory C] in
theorem hasMFDerivAt_fragmentMap (right top m : ℝ) {p : ℝ × ℝ × ℝ}
    (hp : (chartSpace right top m p).1 ∈ F.dom) :
    ∃ L : ℝ × ℝ × ℝ →L[ℝ] (ℝ × ℝ) × ℝ, HasFDerivAt (chartSpace right top m) L p ∧
      ∀ v, (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (F.fragmentMap right top m) p v :
        EuclideanSpace ℝ (Fin 2) × ℝ) =
          (F.diff (chartSpace right top m p).1 (L v).1, (L v).2) := by
  have hL := ((contDiff_chartSpace right top m).differentiable (by simp) p).hasFDerivAt
  have hF := ((F.contMDiffOn.contMDiffAt (F.isOpen_dom.mem_nhds hp)).mdifferentiableAt
    (by simp)).hasMFDerivAt
  have h := ((hF.comp p (hL.fst.hasMFDerivAt)).prodMk hL.snd.hasMFDerivAt).mfderiv
  refine ⟨_, hL, fun v => ?_⟩
  erw [h]
  rfl

omit [RightRigidCategory C] in
/-- The images of the classes of a point. -/
theorem image_figureClass (right top m : ℝ) (p τ n : ℝ × ℝ × ℝ) (c : C) :
    F.chartPush right top m '' figureClass p τ n c =
      pointClass (F.fragmentMap right top m p)
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (F.fragmentMap right top m) p τ)
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (F.fragmentMap right top m) p n) c := by
  ext z
  constructor
  · rintro ⟨_, ⟨α, hα, β, hβ, γ, rfl⟩, rfl⟩
    exact ⟨α, hα, β, hβ, γ, Network.figurePoint_ext rfl (map_smul _ _ _)
      ((map_add _ _ _).trans (congrArg₂ (· + ·) (map_smul _ _ _) (map_smul _ _ _)))⟩
  · rintro ⟨α, hα, β, hβ, γ, rfl⟩
    exact ⟨_, ⟨α, hα, β, hβ, γ, rfl⟩, Network.figurePoint_ext rfl (map_smul _ _ _)
      ((map_add _ _ _).trans (congrArg₂ (· + ·) (map_smul _ _ _) (map_smul _ _ _)))⟩

omit [RightRigidCategory C] in
/-- A ribbon of a sketch which runs over the levels along a graph in the chart. -/
theorem image_figureClass_graph {m : ℝ} (hr : -1 < right) (htop : 1 ≤ top) (hm : 0 < m)
    {S : GraphSketch C} {r : S.Ribbon} {t : ℝ}
    {w h : ℝ → ℝ} {w' h' : ℝ}
    (hev : ∀ᶠ t' in 𝓝 t, chartSpace right top m (S.cubePoint 0 1 r t') =
      ((w (chartLevel top t'), chartLevel top t'), h (chartLevel top t')))
    (hw : HasDerivAt w w' (chartLevel top t)) (hh : HasDerivAt h h' (chartLevel top t))
    (hdom : (w (chartLevel top t), chartLevel top t) ∈ F.dom) (c : C) :
    F.chartPush right top m ''
      figureClass (S.cubePoint 0 1 r t) (S.cubeSpeed 0 1 r t) (1, 0, 0) c =
    pointClass (F (w (chartLevel top t), chartLevel top t), h (chartLevel top t))
      (F.diff (w (chartLevel top t), chartLevel top t) (w', 1), h') (0, 1) c := by
  have ht := hev.self_of_nhds
  obtain ⟨L, hL, hmf⟩ := F.hasMFDerivAt_fragmentMap right top m (p := S.cubePoint 0 1 r t) (by
    rw [ht]; exact hdom)
  obtain ⟨d, hd, hl⟩ := hasDerivAt_chartLevel htop t
  have hspeed : L (S.cubeSpeed 0 1 r t) = d • ((w', 1), h') := by
    refine (hL.comp_hasDerivAt t (S.hasDerivAt_cubePoint 0 1 r t)).unique ?_
    refine ((((hw.comp t hl).prodMk hl).prodMk (hh.comp t hl)).congr_of_eventuallyEq hev
      ).congr_deriv ?_
    simp [mul_comm]
  obtain ⟨L', hL', h1, -⟩ := exists_hasFDerivAt_chartSpace hr htop hm (S.cubePoint 0 1 r t)
  have hup : L ((1 : ℝ), (0 : ℝ), (0 : ℝ)) = ((0, 0), m) := by
    rw [hL.unique hL', h1 1, mul_one]
  rw [F.image_figureClass, F.fragmentMap_apply, ht]
  erw [hmf, hmf]
  rw [hspeed, hup, ht]
  have e1 : ((F.diff (w (chartLevel top t), chartLevel top t) (d • ((w', (1 : ℝ)), h')).1,
      (d • ((w', (1 : ℝ)), h')).2) : EuclideanSpace ℝ (Fin 2) × ℝ) =
      d • ((F.diff (w (chartLevel top t), chartLevel top t) (w', 1), h') :
        EuclideanSpace ℝ (Fin 2) × ℝ) := by
    rw [Prod.smul_fst, Prod.smul_snd, map_smul, Prod.smul_mk]
  have e2 : ((F.diff (w (chartLevel top t), chartLevel top t) ((0, 0), m).1,
      (((0 : ℝ), (0 : ℝ)), m).2) : EuclideanSpace ℝ (Fin 2) × ℝ) =
      m • ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ) + (0 : ℝ) •
        ((F.diff (w (chartLevel top t), chartLevel top t) (w', 1), h') :
          EuclideanSpace ℝ (Fin 2) × ℝ) := by
    simp [Prod.mk_zero_zero, Prod.smul_mk]
  rw [e1, e2]
  exact pointClass_congr _ _ _ c hd hm 0

omit [RightRigidCategory C] in
/-- The class of a standard column over a level of the chart. -/
theorem columnClass_eq (above : Bool) {y : ℝ}
    (hy : y ∈ Ioc (1 - 7 * chartEps) 1) :
    F.columnClass D m κ above (columnTime y) =
      pointClass (F (columnSlot above * y, y), m * liftProfile y * columnSide above)
        (F.diff (columnSlot above * y, y) (columnSlot above, 1),
          m * deriv liftProfile y * columnSide above) (0, 1)
        (if above then X.bulkLeft b else X.bulkRight b) := by
  have := chartEps_pos
  have := chartEps_le
  have hy0 : 0 < y := by linarith [hy.1]
  set R := Real.sqrt (D.height (X.bulkPt b))
  set s := columnTime y with hsdef
  have hs := columnTime_mem hy0 hy.2
  have h34 : 3 / 4 ≤ s := three_quarters_le_columnTime ⟨by linarith [hy.1], hy.2⟩
  have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
  have hp : columnProfile s = y := columnProfile_columnTime hy0 hy.2
  -- the height is the lift, up to the top
  have hH : ∀ u ∈ Ioc (1 / 2 : ℝ) 1, 1 / 4 ≤ columnProfile u →
      columnHeight R m u = m * liftProfile (columnProfile u) := fun u hu h4 => by
    rw [columnHeight, Real.smoothTransition.one_of_one_le (by linarith [hu.1]),
      ← liftProfile_columnProfile hu h4]
    ring
  have hderiv : deriv (columnHeight R m) s = m * (deriv liftProfile y * deriv columnProfile s) := by
    have hc : HasDerivAt (fun u => m * liftProfile (columnProfile u))
        (m * (deriv liftProfile y * deriv columnProfile s)) s :=
      (((contDiff_liftProfile.differentiable (by simp) y).hasDerivAt.comp_of_eq s
        (contDiff_columnProfile.differentiable (by simp) s).hasDerivAt hp.symm)).const_mul m
    refine (uniqueDiffWithinAt_Iic s).eq_deriv _ ((contDiff_columnHeight R m).differentiable
      (by simp) s).hasDerivAt.hasDerivWithinAt (hc.hasDerivWithinAt.congr_of_eventuallyEq ?_
        (hH s hs (by rw [hp]; linarith [hy.1])))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((contDiff_columnProfile.continuous.tendsto s).eventually
        (Ioi_mem_nhds (show 1 / 4 < columnProfile s by rw [hp]; linarith [hy.1]))),
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show 1 / 2 < s by linarith))] with u h1 h2 h3
    exact hH u ⟨h3, (mem_Iic.1 h1).trans hs.2⟩ (le_of_lt h2)
  have hframe : F.columnFraming κ above s = (0, s) := by
    simp only [BulkFrame.columnFraming, Real.smoothTransition.one_of_one_le
      (show (1 : ℝ) ≤ 4 * s - 2 by linarith), Real.smoothTransition.one_of_one_le
      (show (1 : ℝ) ≤ 4 * s - 1 by linarith), sub_self, mul_zero, zero_mul,
      Prod.mk_zero_zero, _root_.map_zero]
  have hpos : F.columnStrand R m above s =
      (F (columnSlot above * y, y), m * liftProfile y * columnSide above) := by
    simp only [BulkFrame.columnStrand, hH s hs (by rw [hp]; linarith [hy.1]), hp]
    exact Prod.ext rfl (mul_comm _ _)
  have hdp : 0 < deriv columnProfile s := deriv_columnProfile_pos hs.1
  unfold BulkFrame.columnClass
  rw [hpos, hframe, F.curveVelocity_columnStrand R m above hs01, hderiv, hp]
  have e1 : ((F.diff (columnSlot above * y, y)
      (columnSlot above * deriv columnProfile s, deriv columnProfile s),
      columnSide above * (m * (deriv liftProfile y * deriv columnProfile s))) :
        EuclideanSpace ℝ (Fin 2) × ℝ) = deriv columnProfile s •
      ((F.diff (columnSlot above * y, y) (columnSlot above, 1),
        m * deriv liftProfile y * columnSide above) : EuclideanSpace ℝ (Fin 2) × ℝ) := by
    rw [Prod.smul_mk, ← map_smul]
    simp only [Prod.smul_mk, smul_eq_mul, mul_one]
    refine Prod.ext ?_ (by show _ = _; ring)
    show _ = (F.diff _) (_, _)
    rw [mul_comm (deriv columnProfile s) (columnSlot above)]
  have e2 : (((0 : EuclideanSpace ℝ (Fin 2)), s) : EuclideanSpace ℝ (Fin 2) × ℝ) =
      s • ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ) + (0 : ℝ) •
        ((F.diff (columnSlot above * y, y) (columnSlot above, 1),
          m * deriv liftProfile y * columnSide above) : EuclideanSpace ℝ (Fin 2) × ℝ) := by
    simp [Prod.smul_mk]
  rw [e1, e2]
  exact pointClass_congr _ _ _ _ hdp (by linarith) 0

omit [RightRigidCategory C] in
/-- A point of the frame over the slab of a chart has its level in the chart. -/
theorem level_of_mem_slab (hr : right ∈ Icc (-1 : ℝ) 11) (htop : top ∈ Icc (1 : ℝ) 9)
    {q : ℝ × ℝ} (hq : q ∈ F.dom) {h : ℝ}
    (hmem : (F q, h) ∈ F.fragmentMap right top m '' columnSlab) :
    q.2 ∈ Ioo (1 - 7 * chartEps) (top + chartEps) := by
  obtain ⟨p, hp, he⟩ := hmem
  obtain rfl := F.injOn (F.rect_subset (chartSpace_mem_frameRect hr htop m
    (DGGPR.Spanning.columnSlab_subset_column hp))) hq (congrArg Prod.fst he)
  exact chartLevel_window htop.1 hp.2

/-- The ribbons of a sketch in the slab of the chart are given classes. -/
theorem image_column_eq (right top : ℝ) {S : GraphSketch C} (hS : S.IsWindow 0 1)
    (hlo : S.IsStill (-1) 0)
    (hhi : S.IsStill 1 2) (Z : Set (Σ x : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
      TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C))
    (hto : ∀ r, ∀ t ∈ Icc (S.start r) (S.finish r), t ∈ Ioo (-1 : ℝ) 2 →
      F.chartPush right top m ''
        figureClass (S.cubePoint 0 1 r t) (S.cubeSpeed 0 1 r t) (1, 0, 0) (S.colour r) ⊆ Z)
    (hfrom : ∀ z ∈ Z, z.1 ∈ F.fragmentMap right top m '' columnSlab →
      ∃ r, ∃ t ∈ Icc (S.start r) (S.finish r), t ∈ Ioo (-1 : ℝ) 2 ∧
        z ∈ F.chartPush right top m ''
          figureClass (S.cubePoint 0 1 r t) (S.cubeSpeed 0 1 r t) (1, 0, 0) (S.colour r)) :
    (Figure.image ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (F.fragmentMap right top m)
        (drawingColumn (S.row 0 hS.low) (S.row 1 hS.high) (S.diagram hS).figure)).1 =
      {z ∈ Z | z.1 ∈ F.fragmentMap right top m '' columnSlab} := by
  have key : ∀ z, z ∈ (drawingColumn (S.row 0 hS.low) (S.row 1 hS.high) (S.diagram hS).figure).1 ↔
      z.1 ∈ columnSlab ∧ ∃ r, ∃ t ∈ Icc (S.start r) (S.finish r), t ∈ Ioo (-1 : ℝ) 2 ∧
        z ∈ figureClass (S.cubePoint 0 1 r t) (S.cubeSpeed 0 1 r t) (1, 0, 0) (S.colour r) :=
    fun z => by
      have h := GraphSketch.mem_drawingColumn_diagram hS (by simpa using hlo)
        (by norm_num; exact hhi) (z := z)
      simpa [show (1 : ℝ) + 1 = 2 by norm_num] using h
  ext z
  constructor
  · rintro ⟨z₀, hz₀, rfl⟩
    obtain ⟨hslab, r, t, ht, hlt, hz⟩ := (key z₀).1 hz₀
    exact ⟨hto r t ht hlt ⟨z₀, hz, rfl⟩, mem_image_of_mem _ hslab⟩
  · rintro ⟨hz, hmem⟩
    obtain ⟨r, t, ht, hlt, z₀, hz₀, rfl⟩ := hfrom z hz hmem
    refine ⟨z₀, (key z₀).2 ⟨?_, r, t, ht, hlt, hz₀⟩, rfl⟩
    obtain ⟨_, _, _, _, _, rfl⟩ := hz₀
    obtain ⟨h1, h2⟩ := S.point_mem r t ht
    exact ⟨⟨Ioo_subset_Icc_self h1, Ioo_subset_Icc_self h2⟩, by simpa [GraphSketch.cubePoint]
      using hlt⟩

omit [RightRigidCategory C] in
/-- A column of a sketch in the chart is a standard column. -/
theorem image_figureClass_column (hr : -1 < right) (htop : 1 ≤ top) (hm : 0 < m)
    {S : GraphSketch C} {r : S.Ribbon} {t : ℝ} (above : Bool)
    (hdepth : ∀ t', S.depth r t' = 1 / 2)
    (hpath : ∀ t', -1 + (right + 1) * S.path r t' = warpedPath above (chartLevel top t'))
    (hy : chartLevel top t ∈ Ioc (1 - 7 * chartEps) 1) :
    F.chartPush right top m ''
      figureClass (S.cubePoint 0 1 r t) (S.cubeSpeed 0 1 r t) (1, 0, 0)
        (if above then X.bulkLeft b else X.bulkRight b) =
    F.columnClass D m κ above (columnTime (chartLevel top t)) := by
  have hε := chartEps_pos
  have hε' := chartEps_le
  rw [F.columnClass_eq above hy]
  refine F.image_figureClass_graph hr htop hm (w := fun y => columnSlot above * y)
    (h := fun y => m * liftProfile y * columnSide above) ?_ ?_
    (((contDiff_liftProfile.differentiable (by simp) _).hasDerivAt.const_mul m).mul_const _)
    (F.slot_mem_dom above ⟨by linarith [hy.1], hy.2⟩) _
  · filter_upwards [((contDiff_chartLevel top).continuous.tendsto t).eventually
      (Ioi_mem_nhds (show 1 - 8 * chartEps < chartLevel top t by linarith [hy.1]))] with t' ht'
    rw [GraphSketch.cubePoint, hdepth, chartSpace_slot above (le_of_lt ht') (hpath t')]
  · simpa using (hasDerivAt_id (chartLevel top t)).const_mul (columnSlot above)

omit [RightRigidCategory C] in
/-- A graph of a sketch in the slice of the chart. -/
theorem image_figureClass_slice (hr : -1 < right) (htop : 1 ≤ top) (hm : 0 < m)
    {S : GraphSketch C} {r : S.Ribbon} {t : ℝ} {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    (hev : ∀ᶠ t' in 𝓝 t, chartSpace right top m (S.cubePoint 0 1 r t') =
      ((w (chartLevel top t'), chartLevel top t'), 0))
    (hmem : (w (chartLevel top t), chartLevel top t) ∈ F.dom) :
    F.chartPush right top m ''
      figureClass (S.cubePoint 0 1 r t) (S.cubeSpeed 0 1 r t) (1, 0, 0) A =
    F.planarClass ((w (chartLevel top t), chartLevel top t), deriv w (chartLevel top t)) :=
  F.image_figureClass_graph hr htop hm (h := fun _ => 0) hev
    (hw.differentiable (by simp) _).hasDerivAt (hasDerivAt_const _ _) hmem A

/-- **A frame sketch shows the columns and its warped places** in the slab of its chart. -/
theorem image_frameSketch {S : GraphSketch C} {side : S.Ribbon → Option Bool}
    (hside : S.IsFrameSketch b right side) (hr : right ∈ Ioc (-1 : ℝ) 11)
    (htop : top ∈ Icc (1 : ℝ) 9) (hm : 0 < m)
    (hS : (S.precomp (chartLevelEquiv htop.1) (contDiff_chartLevel top)).IsWindow 0 1)
    (hlo : (S.precomp (chartLevelEquiv htop.1) (contDiff_chartLevel top)).IsStill (-1) 0)
    (hhi : (S.precomp (chartLevelEquiv htop.1) (contDiff_chartLevel top)).IsStill 1 2) :
    (Figure.image ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (F.fragmentMap right top m)
        (drawingColumn
          ((S.precomp (chartLevelEquiv htop.1) (contDiff_chartLevel top)).row 0 hS.low)
          ((S.precomp (chartLevelEquiv htop.1) (contDiff_chartLevel top)).row 1 hS.high)
          ((S.precomp (chartLevelEquiv htop.1) (contDiff_chartLevel top)).diagram hS).figure)).1 =
      {z ∈ F.contents D m κ (S.framePlaces right top side) |
        z.1 ∈ F.fragmentMap right top m '' columnSlab} := by
  set e := chartLevelEquiv htop.1
  set T := S.precomp e (contDiff_chartLevel top)
  have hε := chartEps_pos
  have hε' := chartEps_le
  have hr' := Ioc_subset_Icc_self hr
  -- the ribbons in the slice
  have hgraph : ∀ (r : S.Ribbon) (t : ℝ), side r = none →
      chartLevel top t ∈ Icc (S.start r) (S.finish r) → t ∈ Ioo (-1 : ℝ) 2 →
      ((S.frameCurve right r (chartLevel top t), chartLevel top t),
          deriv (S.frameCurve right r) (chartLevel top t)) ∈ S.framePlaces right top side ∧
        F.chartPush right top m '' figureClass (T.cubePoint 0 1 r t) (T.cubeSpeed 0 1 r t)
          (1, 0, 0) A = F.planarClass ((S.frameCurve right r (chartLevel top t),
            chartLevel top t), deriv (S.frameCurve right r) (chartLevel top t)) := by
    intro r t hr0 ht hlt
    obtain ⟨hd, -⟩ := hside.slice r hr0
    refine ⟨⟨r, hr0, _, ⟨ht, chartLevel_window htop.1 hlt⟩, rfl⟩,
      F.image_figureClass_slice hr.1 htop.1 hm (S := T) (r := r) (t := t)
        (S.contDiff_frameCurve right r) (.of_forall fun t' => ?_) ?_⟩
    · show chartSpace right top m (S.depth r (chartLevel top t'),
        S.path r (chartLevel top t'), (t' - 0) / (1 - 0)) = _
      rw [hd, chartSpace_slice]
      rfl
    · obtain ⟨h1, h2⟩ := S.point_mem r _ ht
      have hcol : ((S.depth r (chartLevel top t), S.path r (chartLevel top t),
          (t - 0) / (1 - 0)) : ℝ × ℝ × ℝ) ∈ column :=
        ⟨⟨Ioo_subset_Icc_self h1, Ioo_subset_Icc_self h2⟩, by
          simpa using Ioo_subset_Icc_self hlt⟩
      have := F.rect_subset (chartSpace_mem_frameRect hr' htop m hcol)
      simpa only [chartSpace, chartPlane_cube, GraphSketch.frameCurve, warp] using this
  -- the columns
  have hcol : ∀ (r : S.Ribbon) (above : Bool) (t : ℝ), side r = some above →
      chartLevel top t ∈ Ioc (1 - 7 * chartEps) 1 →
      F.chartPush right top m '' figureClass (T.cubePoint 0 1 r t) (T.cubeSpeed 0 1 r t)
          (1, 0, 0) (T.colour r) = F.columnClass D m κ above (columnTime (chartLevel top t)) := by
    intro r above t hr0 hy
    obtain ⟨hp, hd, hc, -⟩ := hside.column r above hr0
    rw [show T.colour r = _ from hc]
    exact F.image_figureClass_column hr.1 htop.1 hm above (fun t' => hd _) (fun t' => hp _) hy
  refine F.image_column_eq right top hS hlo hhi _ ?_ ?_
  · intro r t ht hlt
    have hl : chartLevel top t ∈ Icc (S.start r) (S.finish r) :=
      ⟨e.symm_apply_le.1 ht.1, e.le_symm_apply.1 ht.2⟩
    cases h : side r with
    | none =>
      intro z hz
      obtain ⟨hp, he⟩ := hgraph r t h hl hlt
      rw [show T.colour r = A from (hside.slice r h).2, he] at hz
      exact Or.inl ⟨_, hp, hz⟩
    | some above =>
      intro z hz
      have hy : chartLevel top t ∈ Ioc (1 - 7 * chartEps) 1 :=
        ⟨(chartLevel_window htop.1 hlt).1, hl.2.trans (hside.column r above h).2.2.2⟩
      have hs := columnTime_mem (show 0 < chartLevel top t by linarith [hy.1]) hy.2
      rw [hcol r above t h hy] at hz
      exact Or.inr ⟨above, _, ⟨by linarith [hs.1], hs.2⟩, hz⟩
  · rintro z (⟨p, ⟨r, hr0, y, ⟨hl, hyw⟩, rfl⟩, hz⟩ | ⟨above, s, hs, hz⟩) hmem
    · have ht := chartLevel_symm_window htop.1 hyw
      have hey : chartLevel top (e.symm y) = y := e.apply_symm_apply y
      obtain ⟨-, he⟩ := hgraph r _ hr0 (by rw [hey]; exact hl) ht
      refine ⟨r, e.symm y, ⟨e.symm.monotone hl.1, e.symm.monotone hl.2⟩, ht, ?_⟩
      rw [show T.colour r = A from (hside.slice r hr0).2, he, hey]
      exact hz
    · rw [fst_of_mem_pointClass hz] at hmem
      have hs01 := Ioc_subset_Icc_self hs
      have hyw : columnProfile s ∈ Ioo (1 - 7 * chartEps) (top + chartEps) :=
        F.level_of_mem_slab hr' htop (F.columnPoint_mem_dom above hs01) hmem
      have hy1 := (columnProfile_mem_Icc hs01).2
      have hhalf : 1 / 2 < s := by
        by_contra h
        rw [columnProfile_of_le (not_lt.1 h)] at hyw
        linarith [hyw.1]
      obtain ⟨r, hr0, h0, h1⟩ := hside.columns above
      have hey : chartLevel top (e.symm (columnProfile s)) = columnProfile s :=
        e.apply_symm_apply _
      refine ⟨r, e.symm (columnProfile s), ⟨e.symm.monotone (h0.trans hyw.1.le),
        e.symm.monotone (hy1.trans h1)⟩, chartLevel_symm_window htop.1 hyw, ?_⟩
      rw [hcol r above _ hr0 (by rw [hey]; exact ⟨hyw.1, hy1⟩), hey,
        columnTime_columnProfile ⟨hhalf, hs.2⟩]
      exact hz

omit [RightRigidCategory C] in
/-- A square which the warp and the lift keep, rescaled by the levels. -/
theorem isSameCoupon_levelSquare (htop : 1 ≤ top) (l r lo hi : ℝ) (h : lo < hi) (m : ℝ)
    (hfix : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc lo hi,
      warp (-1 + (right + 1) * (l + (r - l) * u), v) =
        (-1 + (right + 1) * (l + (r - l) * u), v) ∧
      liftProfile v * liftWeight (-1 + (right + 1) * (l + (r - l) * u)) = 0) :
    IsSameCoupon (fun q : unitSquare => (F (-1 + (right + 1) * (l + (r - l) * (q : ℝ × ℝ).1),
        lo + (q : ℝ × ℝ).2 * (hi - lo)), (0 : ℝ)))
      (fun q : unitSquare => F.fragmentMap right top m (1 / 2, l + (r - l) * (q : ℝ × ℝ).1,
        ((chartLevelEquiv htop).symm lo + ((chartLevelEquiv htop).symm hi -
          (chartLevelEquiv htop).symm lo) * (q : ℝ × ℝ).2 - 0) / (1 - 0))) := by
  set e := chartLevelEquiv htop
  obtain ⟨ρ, hρ, hends, hmono⟩ := exists_levelSquare e lo hi h
  refine ⟨ρ, fun q => ?_, hends, hmono⟩
  set u := (q : ℝ × ℝ).1
  set z := e.symm lo + (e.symm hi - e.symm lo) * (q : ℝ × ℝ).2
  have hD := sub_pos.2 h
  have hv : chartLevel top z ∈ Icc lo hi := by
    obtain ⟨g0, g1⟩ := (ρ q).2.2
    rw [hρ q] at g0 g1
    exact ⟨by linarith [(le_div_iff₀ hD).1 g0, show e z = chartLevel top z from rfl],
      by linarith [(div_le_iff₀ hD).1 g1, show e z = chartLevel top z from rfl]⟩
  obtain ⟨h1, h2⟩ := hfix u q.2.1 _ hv
  show F.fragmentMap right top m (1 / 2, l + (r - l) * u, (z - 0) / (1 - 0)) = (F _, (0 : ℝ))
  rw [F.fragmentMap_apply, hρ q]
  simp only [chartSpace, chartPlane_cube, h1]
  refine Prod.ext ?_ ?_
  · show F _ = F _
    congr 1
    refine Prod.ext rfl ?_
    show chartLevel top z = lo + (chartLevel top z - lo) / (hi - lo) * (hi - lo)
    rw [div_mul_cancel₀ _ hD.ne']
    ring
  · show m * ((1 : ℝ) / 2 - 1 / 2) + m * liftProfile _ * liftWeight _ = 0
    rw [mul_assoc, h2]
    ring

/-- The squares of a sketch in the chart, up to reparametrisation. -/
theorem image_couponFigure (right top : ℝ) {S : GraphSketch C} (hS : S.IsWindow 0 1)
    (g : S.Coupon → unitSquare → X.carrier × ℝ) (hin : ∀ c, 0 < S.bot c ∧ S.top c < 1)
    (hsame : ∀ c, IsSameCoupon (g c)
      (fun q : unitSquare => F.fragmentMap right top m (S.cubeSquare 0 1 c (q : ℝ × ℝ)))) :
    (Figure.image ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (F.fragmentMap right top m)
        (drawingColumn (S.row 0 hS.low) (S.row 1 hS.high) (S.diagram hS).figure)).2 =
      {w | ∃ c, w.2 = Arrow.mk (S.morph c) ∧ IsSameCoupon (g c) w.1} := by
  ext w
  constructor
  · rintro ⟨w₀, hw₀, hc, hs⟩
    rw [GraphSketch.drawingColumn_diagram_snd] at hw₀
    obtain ⟨c, -, rfl⟩ := hw₀
    exact ⟨c, hc, (hsame c).trans hs⟩
  · rintro ⟨c, hc, hs⟩
    refine ⟨(RibbonGraphB.unitSquare.domRestrict (S.cubeSquare 0 1 c), Arrow.mk (S.morph c)),
      ?_, hc, (hsame c).symm.trans hs⟩
    rw [GraphSketch.drawingColumn_diagram_snd]
    exact ⟨c, hin c, rfl⟩

/-- **The rectangles of a frame sketch** which the warp and the lift keep show as they are. -/
theorem coupons_frameSketch {S : GraphSketch C} (htop : 1 ≤ top) (m : ℝ)
    (hS : (S.precomp (chartLevelEquiv htop) (contDiff_chartLevel top)).IsWindow 0 1)
    (hin : ∀ c, 1 - 6 * chartEps < S.bot c ∧ S.top c < top)
    (hfix : ∀ c, ∀ x ∈ Icc (S.left c) (S.right c), ∀ v ∈ Icc (S.bot c) (S.top c),
      warp (-1 + (right + 1) * x, v) = (-1 + (right + 1) * x, v) ∧
        liftProfile v * liftWeight (-1 + (right + 1) * x) = 0) :
    (Figure.image ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (F.fragmentMap right top m)
        (drawingColumn ((S.precomp (chartLevelEquiv htop) (contDiff_chartLevel top)).row 0 hS.low)
          ((S.precomp (chartLevelEquiv htop) (contDiff_chartLevel top)).row 1 hS.high)
          ((S.precomp (chartLevelEquiv htop) (contDiff_chartLevel top)).diagram hS).figure)).2 =
      {w | ∃ c, w.2 = Arrow.mk (S.morph c) ∧ IsSameCoupon
        (fun q : unitSquare => (F (S.frameSquare right c (q : ℝ × ℝ)), (0 : ℝ))) w.1} := by
  refine F.image_couponFigure right top
    (S := S.precomp (chartLevelEquiv htop) (contDiff_chartLevel top)) hS _ (fun c => ⟨?_, ?_⟩)
    fun c => F.isSameCoupon_levelSquare htop (S.left c) (S.right c) (S.bot c) (S.top c)
      (S.bot_lt_top c) m fun u hu => hfix c _ ?_
  · refine (chartLevelEquiv htop).lt_symm_apply.2 ?_
    show chartLevel top 0 < S.bot c
    rw [chartLevel_of_nonpos top le_rfl]
    linarith [(hin c).1]
  · refine (chartLevelEquiv htop).symm_apply_lt.2 ?_
    show S.top c < chartLevel top 1
    rw [chartLevel_one]
    exact (hin c).2
  · have := S.left_lt_right c
    constructor <;> nlinarith [hu.1, hu.2]

omit [RightRigidCategory C] in
/-- A place of the warped plane over the levels of a chart is in its slab. -/
theorem mem_image_slab (hr : -1 < right) (htop : 1 ≤ top) {x y x' : ℝ}
    (hx : x ∈ Icc (-1 : ℝ) right) (hy : y ∈ Ioo (1 - 7 * chartEps) (top + chartEps))
    (hw : warp (x, y) = (x', y)) :
    (F (x', y), (0 : ℝ)) ∈ F.fragmentMap right top m '' columnSlab := by
  have hd : 0 < right + 1 := by linarith
  refine ⟨(sliceDepth x y, (x + 1) / (right + 1),
    ((chartLevelEquiv htop).symm y - 0) / (1 - 0)),
    ⟨⟨Ioo_subset_Icc_self (sliceDepth_mem x y), ?_⟩, ?_⟩, ?_⟩
  · exact ⟨div_nonneg (by linarith [hx.1]) hd.le,
      (div_le_one hd).2 (by linarith [hx.2])⟩
  · simpa using chartLevel_symm_window htop hy
  · have he : -1 + (right + 1) * ((x + 1) / (right + 1)) = x := by
      rw [mul_div_cancel₀ _ hd.ne']
      ring
    have h := chartSpace_slice right top ((x + 1) / (right + 1)) ((chartLevelEquiv htop).symm y) m
    rw [he, show chartLevel top ((chartLevelEquiv htop).symm y) = y from
      (chartLevelEquiv htop).apply_symm_apply y, hw] at h
    rw [F.fragmentMap_apply, h]

omit [RightRigidCategory C] in
/-- In the slab of a chart only the places over its levels count. -/
theorem contents_slab_congr (hr : right ∈ Icc (-1 : ℝ) 11) (htop : top ∈ Icc (1 : ℝ) 9)
    {P P' : Set ((ℝ × ℝ) × ℝ)} (hP : ∀ p ∈ P, p.1 ∈ F.dom) (hP' : ∀ p ∈ P', p.1 ∈ F.dom)
    (h : ∀ p : (ℝ × ℝ) × ℝ, p.1.2 ∈ Ioo (1 - 7 * chartEps) (top + chartEps) →
      (p ∈ P ↔ p ∈ P')) :
    {z ∈ F.contents D m κ P | z.1 ∈ F.fragmentMap right top m '' columnSlab} =
      {z ∈ F.contents D m κ P' | z.1 ∈ F.fragmentMap right top m '' columnSlab} := by
  ext z
  refine and_congr_left fun hz => or_congr (exists_congr fun p => ?_) Iff.rfl
  refine and_congr_left fun hzp => ?_
  have hlev : p.1 ∈ F.dom → p.1.2 ∈ Ioo (1 - 7 * chartEps) (top + chartEps) := fun hd =>
    F.level_of_mem_slab hr htop hd (fst_of_mem_pointClass hzp ▸ hz)
  exact ⟨fun hp => (h p (hlev (hP p hp))).1 hp, fun hp => (h p (hlev (hP' p hp))).2 hp⟩

omit [RightRigidCategory C] in
/-- Off the slab of a chart only the places off its levels count. -/
theorem contents_iff_of_window {P P' : Set ((ℝ × ℝ) × ℝ)}
    (hP : ∀ p ∈ P, p.1.2 ∈ Ioo (1 - 7 * chartEps) (top + chartEps) →
      (F p.1, (0 : ℝ)) ∈ F.fragmentMap right top m '' columnSlab)
    (hP' : ∀ p ∈ P', p.1.2 ∈ Ioo (1 - 7 * chartEps) (top + chartEps) →
      (F p.1, (0 : ℝ)) ∈ F.fragmentMap right top m '' columnSlab)
    (h : ∀ p : (ℝ × ℝ) × ℝ, p.1.2 ∉ Ioo (1 - 7 * chartEps) (top + chartEps) →
      (p ∈ P ↔ p ∈ P'))
    {z : Σ x : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
      TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C}
    (hz : z.1 ∉ F.fragmentMap right top m '' columnSlab) :
    z ∈ F.contents D m κ P ↔ z ∈ F.contents D m κ P' := by
  refine or_congr ⟨fun ⟨p, hp, hzp⟩ => ⟨p, ?_, hzp⟩, fun ⟨p, hp, hzp⟩ => ⟨p, ?_, hzp⟩⟩ Iff.rfl
  · exact (h p fun hy => hz (fst_of_mem_pointClass hzp ▸ hP p hp hy)).1 hp
  · exact (h p fun hy => hz (fst_of_mem_pointClass hzp ▸ hP' p hp hy)).2 hp

omit [RightRigidCategory C] in
/-- A warped place of a sketch is in the slab of the chart and in the domain of the frame. -/
theorem framePlaces_mem {S : GraphSketch C} {side : S.Ribbon → Option Bool}
    (hr : right ∈ Ioc (-1 : ℝ) 11) (htop : top ∈ Icc (1 : ℝ) 9) {p : (ℝ × ℝ) × ℝ}
    (hp : p ∈ S.framePlaces right top side) :
    p.1 ∈ F.dom ∧ (F p.1, (0 : ℝ)) ∈ F.fragmentMap right top m '' columnSlab := by
  obtain ⟨r, -, y, ⟨hy, hyw⟩, rfl⟩ := hp
  obtain ⟨-, h0, h1⟩ := S.point_mem r y hy
  have hmem : -1 + (right + 1) * S.path r y ∈ Icc (-1 : ℝ) right := by
    constructor <;> nlinarith [hr.1]
  have hs := F.mem_image_slab (m := m) hr.1 htop.1 hmem hyw
    (x' := S.frameCurve right r y) rfl
  refine ⟨?_, hs⟩
  have hcol : ((sliceDepth (-1 + (right + 1) * S.path r y) y, S.path r y,
      (chartLevelEquiv htop.1).symm y) : ℝ × ℝ × ℝ) ∈ column :=
    ⟨⟨Ioo_subset_Icc_self (sliceDepth_mem _ _), h0.le, h1.le⟩,
      Ioo_subset_Icc_self (chartLevel_symm_window htop.1 hyw)⟩
  have h := F.rect_subset (chartSpace_mem_frameRect (Ioc_subset_Icc_self hr) htop m hcol)
  simp only [chartSpace, chartPlane] at h
  rw [show chartLevel top ((chartLevelEquiv htop.1).symm y) = y from
    (chartLevelEquiv htop.1).apply_symm_apply y] at h
  exact h

end BulkFrame

end DefectTQFT.FRS

end
