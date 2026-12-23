/-
The column of space round the linking ribbon in a hole.
-/
import Canon.DefectTQFT.Proofs.RT.Handlebody.PointTurn
import Canon.DefectTQFT.Proofs.RT.Handlebody.Rim.Column
import Canon.DefectTQFT.Proofs.RT.Handlebody.TopColumn

/-!
# The column round the linking ribbon

In the window of heights of the turn in a hole the linking ribbons of the closing show, near the
axis of the hole, one ribbon only: the front foot of that hole, sinking back into it. So in a
column round this ribbon the linking part is a straight ribbon, and outside the column it is off
the heights or off the discs of the turn.

## Main definitions

* `DefectTQFT.HandlebodyModel.rimCentre`: the ribbon in the window.
* `DefectTQFT.HandlebodyModel.linkColumn`: the column round it.

## Main results

* `DefectTQFT.HandlebodyModel.exists_of_mem_linkingFigure`,
  `DefectTQFT.HandlebodyModel.mem_linkingFigure_centre`: the ribbons in the window.
* `DefectTQFT.HandlebodyModel.linkingFigure_eq_column`: the linking part is straight in the column.
-/

open scoped Manifold ContDiff Topology
open CategoryTheory MonoidalCategory Set Filter RibbonGraphB
open DGGPR.StateSpace.Handlebody (solid openSolid xinv)
open DGGPR.Spanning (column columnSlab columnSlab_subset_column)
open DefectTQFT.RT (turnColumn)
open LatticeConjectures.Skein.LabelledLanes

noncomputable section

universe v u

namespace DefectTQFT.HandlebodyModel

variable {g j : ℕ}

/-! ### The chart -/

/-- The rate at which the time of the turn passes. -/
def rimRate (j : ℕ) : ℝ :=
  (49 / 50 - rimStart j) / 5

/-- The linking ribbon at a parameter of the window. -/
def rimCentre (j : ℕ) (h : ℝ) : ℝ × ℝ × ℝ :=
  (holeMiddle j + 3 / 10, -(6 / 5) + 3 / 8 * rimTime j h, rimHeight j h)

/-- The velocity of the linking ribbon in the window. -/
def rimVelocity (j : ℕ) (h : ℝ) : ℝ × ℝ × ℝ :=
  (0, 3 / 8 * rimRate j, deriv (rimHeight j) h)

/-- The column round the linking ribbon. -/
def linkColumn (j : ℕ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  rimCentre j p.2.2 + ((p.2.1 - 1 / 2) / 100, (p.1 - 1 / 2) / 100, 0)

theorem rimRate_pos (j : ℕ) : 0 < rimRate j :=
  div_pos (sub_pos.2 (Classical.choose_spec (exists_rimStart j)).1.2) (by norm_num)

theorem hasDerivAt_rimTime (j : ℕ) (h : ℝ) : HasDerivAt (rimTime j) (rimRate j) h :=
  (((((hasDerivAt_id h).add_const 2).const_mul (49 / 50 - rimStart j)).div_const 5).const_add
    (rimStart j)).congr_deriv (by simp [rimRate])

theorem hasDerivAt_rimHeight (j : ℕ) (h : ℝ) :
    HasDerivAt (rimHeight j) (deriv (rimHeight j) h) h :=
  (contDiff_rimHeight.differentiable (by simp) h).hasDerivAt

theorem hasDerivAt_rimCentre (j : ℕ) (h : ℝ) :
    HasDerivAt (rimCentre j) (rimVelocity j h) h :=
  (hasDerivAt_const h _).prodMk
    ((((hasDerivAt_rimTime j h).const_mul (3 / 8 : ℝ)).const_add (-(6 / 5) : ℝ)).prodMk
      (hasDerivAt_rimHeight j h))

theorem linkColumn_centre (j : ℕ) (t : ℝ) : linkColumn j (1 / 2, 1 / 2, t) = rimCentre j t := by
  simp [linkColumn]

theorem contDiff_linkColumn (j : ℕ) : ContDiff ℝ ∞ (linkColumn j) := by
  have := contDiff_rimHeight (j := j)
  unfold linkColumn rimCentre rimTime
  fun_prop

/-- The derivative of the column. -/
theorem fderiv_linkColumn (j : ℕ) (p v : ℝ × ℝ × ℝ) :
    fderiv ℝ (linkColumn j) p v =
      v.2.2 • rimVelocity j p.2.2 + (v.2.1 / 100, v.1 / 100, 0) := by
  have h3 := (hasFDerivAt_snd (𝕜 := ℝ) (p := p.2)).comp p (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
  have h2 := (((hasFDerivAt_fst (𝕜 := ℝ) (p := p.2)).comp p
    (hasFDerivAt_snd (𝕜 := ℝ) (p := p))).sub_const (1 / 2 : ℝ)).mul_const (1 / 100 : ℝ)
  have h1 := ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).sub_const (1 / 2 : ℝ)).mul_const (1 / 100 : ℝ)
  have h0 := (hasDerivAt_rimCentre j p.2.2).hasFDerivAt.comp p h3
  have h := h0.add (h2.prodMk (h1.prodMk (hasFDerivAt_const (0 : ℝ) p)))
  rw [(h.congr_of_eventuallyEq (f₁ := linkColumn j) (Eventually.of_forall fun q => by
    simp [linkColumn, div_eq_mul_inv])).fderiv]
  simp
  refine ⟨?_, ?_⟩ <;> ring

theorem height_mem_of_mem_domain {p : ℝ × ℝ × ℝ} (hp : p ∈ topChartDomain) :
    p.2.2 ∈ Ioo (-2 : ℝ) 3 :=
  ⟨by linarith [hp.2.2.1], by linarith [hp.2.2.2]⟩

theorem injOn_linkColumn (j : ℕ) : InjOn (linkColumn j) topChartDomain := fun p hp q hq h => by
  simp only [linkColumn, rimCentre, Prod.mk_add_mk, Prod.mk.injEq, add_zero] at h
  obtain ⟨h1, h2, h3⟩ := h
  have e := strictAntiOn_rimHeight.injOn (height_mem_of_mem_domain hp)
    (height_mem_of_mem_domain hq) h3
  rw [e] at h2
  exact Prod.ext (by linarith) (Prod.ext (by linarith) e)

theorem preservesAt_linkColumn {p : ℝ × ℝ × ℝ} (hp : p ∈ topChartDomain) :
    spaceManifoldOrientation.PreservesAt spaceManifoldOrientation (linkColumn j) p := by
  refine preservesAt_space_of_det3_pos ?_
  simp only [fderiv_linkColumn, det3, rimVelocity]
  simp
  nlinarith [deriv_rimHeight_neg (j := j) (height_mem_of_mem_domain hp)]

theorem linkColumn_mem_window {p : ℝ × ℝ × ℝ} (hp : p ∈ topChartDomain) :
    (linkColumn j p).2.2 ∈ rimWindow j ∧
      rimParam j (linkColumn j p).2.2 = p.2.2 ∧
      Complex.normSq (rimReading j (linkColumn j p)) < 1 := by
  have hh := height_mem_of_mem_domain hp
  have e : (linkColumn j p).2.2 = rimHeight j p.2.2 := by simp [linkColumn, rimCentre]
  obtain ⟨h1, h2⟩ := rimTime_mem (j := j) hh
  obtain ⟨⟨ha, ha'⟩, ⟨hb, hb'⟩, -⟩ := hp
  refine ⟨⟨_, hh, e.symm⟩, by rw [e, rimParam_rimHeight hh], ?_⟩
  simp only [rimReading, linkColumn, rimCentre, Prod.mk_add_mk, Complex.normSq_mk]
  nlinarith

variable (g) in
/-- **The column is off the handlebody.** -/
theorem linkColumn_notMem_solid (j : Fin (g + 1)) {p : ℝ × ℝ × ℝ} (hp : p ∈ topChartDomain) :
    linkColumn j p ∉ solid g := by
  obtain ⟨hw, -, hn⟩ := linkColumn_mem_window (j := j) hp
  have hb := (rimWindow_bounds hw).2
  have hR := (rimRadiusSq_mem (g := g) hb).1
  exact (notMem_openSolid_iff_disc j (by linarith) hb).2.2 (by linarith)

/-- An abscissa to the left of the axis is far from it. -/
theorem normSq_rimReading_of_neg {q : ℝ × ℝ × ℝ} (h : q.1 < 0) :
    3 / 2 < Complex.normSq (rimReading j q) := by
  simp only [rimReading, holeMiddle, Complex.normSq_mk]
  have hu : (3 : ℝ) ≤ -(q.1 - 3 * ((j : ℝ) + 1)) := by linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
  nlinarith [mul_le_mul hu hu (by norm_num) (by linarith), mul_self_nonneg q.2.1]

/-! ### The ribbons in the window -/

variable (g) in
/-- The sliding feet in space. -/
def slideSpace (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  closeMap g (layerMap (3 / 8) (1 / 16) p)

variable (g) in
theorem fderiv_slideSpace_frame (p : ℝ × ℝ × ℝ) :
    fderiv ℝ (slideSpace g) p (1, 0, 0) = (0, 0, 4 * (g : ℝ) + 12) := by
  show fderiv ℝ (closeMap g ∘ layerMap (3 / 8) (1 / 16)) p (1, 0, 0) = _
  rw [fderiv_comp p ((contDiff_closeMap g).differentiable (by simp) _)
    (differentiable_layerMap _ _ p)]
  have e : layerMap (3 / 8) (1 / 16) =
      fun p : ℝ × ℝ × ℝ => (p.1, 0 + 1 * p.2.1, 3 / 8 + 1 / 16 * p.2.2) := by
    funext p; simp [layerMap]
  rw [ContinuousLinearMap.comp_apply, e, fderiv_axes, (hasFDerivAt_closeMap g _).fderiv]
  simp

theorem differentiable_slideSpace : Differentiable ℝ (slideSpace g) :=
  ((contDiff_closeMap g).differentiable (by simp)).comp (differentiable_layerMap _ _)

theorem stepOut_of_ge {t : ℝ} (h : 49 / 50 ≤ t) : stepOut t = 0 := by
  rw [stepOut, smoothStep_of_ge (b := 49 / 50) (by norm_num) h, sub_self, mul_zero]

variable (g) in
/-- The path of a foot in space. -/
def slideCurve (x : HoleFoot) (t : ℝ) : ℝ × ℝ × ℝ :=
  slideSpace g ((stepPath (startPlace g) (endPlace g) (footDepth g) x t).1,
    (stepPath (startPlace g) (endPlace g) (footDepth g) x t).2, t)

theorem slideCurve_height (x : HoleFoot) (t : ℝ) :
    (slideCurve g x t).2.2 = stepOut t * ((4 * (g : ℝ) + 12) * footDepth g x) := by
  simp only [slideCurve, slideSpace, closeMap, layerMap, stepPath]
  ring

theorem slideCurve_late {x : HoleFoot} {t : ℝ} (h : stepAlong t = 1) :
    (slideCurve g x t).1 = endAbscissa x ∧ (slideCurve g x t).2.1 = -(6 / 5) + 3 / 8 * t := by
  constructor
  · have e : (stepPath (startPlace g) (endPlace g) (footDepth g) x t).2 =
        cubePlace g (endAbscissa x) := by simp [stepPath, h, endPlace]
    simp only [slideCurve, slideSpace, layerMap, e]
    exact closeMap_cubePlace g _ _ _
  · simp only [slideCurve, slideSpace, closeMap, layerMap]
    ring

theorem slideCurve_front {t : ℝ} (h : stepAlong t = 1) :
    slideCurve g (Foot.front, j) t =
      (holeMiddle j + 3 / 10, -(6 / 5) + 3 / 8 * t, ((j : ℝ) + 3 / 2) * stepOut t) := by
  obtain ⟨h1, h2⟩ := slideCurve_late (g := g) (x := (Foot.front, j)) h
  refine Prod.ext (h1.trans ?_) (Prod.ext h2 ?_)
  · simp [endAbscissa, holeMiddle]
  · rw [slideCurve_height]
    simp only [footDepth, footRank]
    field_simp
    ring

/-- A time at which a foot is in a window, near the axis of its hole, is a time of the turn. -/
theorem slide_mem_window {x : HoleFoot} (hx : x.1 = .back ∨ x.1 = .front) (hxj : x.2 < g + 1)
    {t : ℝ} (hw : (slideCurve g x t).2.2 ∈ rimWindow j)
    (hr : Complex.normSq (rimReading j (slideCurve g x t)) ≤ 3 / 2) :
    x = (Foot.front, j) ∧ ∃ h ∈ Ioo (-2 : ℝ) 3, t = rimTime j h := by
  obtain ⟨hz0, hz2⟩ := rimWindow_bounds hw
  have hz1 : (slideCurve g x t).2.2 < 1 := by
    nlinarith [edge_le_one]
  rw [slideCurve_height] at hz0 hz1
  obtain ⟨s0, s1⟩ := stepOut_mem t
  obtain ⟨f, i⟩ := x
  obtain rfl : f = .front := by
    rcases hx with rfl | rfl
    · exfalso
      have e : (4 * (g : ℝ) + 12) * footDepth g (Foot.back, i) = -((i : ℝ) + 3 / 2) := by
        simp only [footDepth, footRank]
        field_simp
        ring
      rw [e] at hz0
      nlinarith [(i.cast_nonneg : (0 : ℝ) ≤ i)]
    · rfl
  have e : (4 * (g : ℝ) + 12) * footDepth g (Foot.front, i) = (i : ℝ) + 3 / 2 := by
    simp only [footDepth, footRank]
    field_simp
    ring
  rw [e] at hz0 hz1
  have hne : stepOut t ≠ 1 := fun h => by
    rw [h, one_mul] at hz1
    linarith [(i.cast_nonneg : (0 : ℝ) ≤ i)]
  rcases stepAlong_of_stepOut_ne_one hne with ⟨-, h1⟩ | ⟨h2, h1⟩
  · exfalso
    refine (normSq_rimReading_of_neg (j := j) ?_).not_ge hr
    have hs := (startPlace_mem_link (g := g) (x := (Foot.front, i)) hx hxj).2
    rw [lt_div_iff₀ (by positivity)] at hs
    simp only [slideCurve, slideSpace, closeMap, layerMap, stepPath, h1]
    linarith [(g.cast_nonneg : (0 : ℝ) ≤ g)]
  have hlt : t < 49 / 50 := lt_of_not_ge fun h => by
    rw [stepOut_of_ge h, zero_mul] at hz0
    exact lt_irrefl _ hz0
  obtain ⟨e1, -⟩ := slideCurve_late (g := g) (x := (Foot.front, i)) h1
  simp only [rimReading, e1, endAbscissa, holeMiddle, Complex.normSq_mk] at hr
  obtain rfl : i = j := by
    rcases lt_trichotomy i j with hl | hl | hl
    · have hl' : (i : ℝ) + 1 ≤ j := by exact_mod_cast hl
      have hu : (27 / 10 : ℝ) ≤ -(3 * ((i : ℝ) + 1) + 3 / 10 - 3 * ((j : ℝ) + 1)) := by linarith
      nlinarith [mul_le_mul hu hu (by norm_num) (by linarith),
        mul_self_nonneg (slideCurve g (Foot.front, i) t).2.1]
    · exact hl
    · have hl' : (j : ℝ) + 1 ≤ i := by exact_mod_cast hl
      have hu : (33 / 10 : ℝ) ≤ 3 * ((i : ℝ) + 1) + 3 / 10 - 3 * ((j : ℝ) + 1) := by linarith
      nlinarith [mul_le_mul hu hu (by norm_num) (by linarith),
        mul_self_nonneg (slideCurve g (Foot.front, i) t).2.1]
  refine ⟨rfl, ?_⟩
  obtain ⟨h, hh, hZ⟩ := hw
  rw [slideCurve_height, e, rimHeight] at hZ
  refine ⟨h, hh, ?_⟩
  obtain ⟨r1, r2⟩ := rimTime_mem (j := i) hh
  have hS : ∀ u, (23 / 25 : ℝ) < u → stepOut u = 1 - smoothStep (23 / 25) (49 / 50) u :=
    fun u hu => by
      rw [stepOut, smoothStep_of_ge (b := 3 / 10) (by norm_num) (by linarith), one_mul]
  have hm : StrictMonoOn (smoothStep (23 / 25) (49 / 50)) (Icc (23 / 25) (49 / 50)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) (contDiff_smoothStep _ _).continuous.continuousOn
      fun x hx => deriv_smoothStep_pos (by norm_num) (by simpa using hx)
  rw [mul_comm _ (stepOut (rimTime i h)), hS _ r1, hS _ h2] at hZ
  have := mul_right_cancel₀ (by positivity : (i : ℝ) + 3 / 2 ≠ 0) hZ
  exact hm.injOn ⟨h2.le, hlt.le⟩ ⟨r1.le, r2.le⟩ (by linarith)

/-- The velocity of the front foot at a time of the turn. -/
theorem deriv_slideCurve {h : ℝ} (hh : h ∈ Ioo (-2 : ℝ) 3) :
    slideCurve g (Foot.front, j) (rimTime j h) = rimCentre j h ∧
      deriv (slideCurve g (Foot.front, j)) (rimTime j h) =
        (rimRate j)⁻¹ • rimVelocity j h := by
  obtain ⟨r1, r2⟩ := rimTime_mem (j := j) hh
  have hev : ∀ᶠ t in 𝓝 (rimTime j h), stepAlong t = 1 := by
    filter_upwards [Ioi_mem_nhds r1] with t ht
    exact smoothStep_of_ge (by norm_num) (by linarith [show (23 / 25 : ℝ) < t from ht])
  refine ⟨slideCurve_front hev.self_of_nhds, ?_⟩
  have hk := rimRate_pos j
  have hout : DifferentiableAt ℝ stepOut (rimTime j h) := by
    have h1 := contDiff_smoothStep (1 / 20) (3 / 10)
    have h2 := contDiff_smoothStep (23 / 25) (49 / 50)
    exact (h1.mul (contDiff_const.sub h2)).differentiable (by simp) _
  have hZ : deriv (rimHeight j) h =
      ((j : ℝ) + 3 / 2) * (deriv stepOut (rimTime j h) * rimRate j) :=
    ((hout.hasDerivAt.comp h (hasDerivAt_rimTime j h)).const_mul ((j : ℝ) + 3 / 2)).deriv
  have hd : HasDerivAt (fun t : ℝ => ((holeMiddle j + 3 / 10, -(6 / 5) + 3 / 8 * t,
      ((j : ℝ) + 3 / 2) * stepOut t) : ℝ × ℝ × ℝ))
      (0, 3 / 8, ((j : ℝ) + 3 / 2) * deriv stepOut (rimTime j h)) (rimTime j h) :=
    (hasDerivAt_const _ _).prodMk
      (((((hasDerivAt_id _).const_mul (3 / 8 : ℝ)).const_add (-(6 / 5) : ℝ)).congr_deriv
        (by simp)).prodMk (hout.hasDerivAt.const_mul _))
  rw [(hd.congr_of_eventuallyEq (hev.mono fun t ht => slideCurve_front ht)).deriv]
  simp only [rimVelocity, hZ, Prod.smul_mk, smul_eq_mul, mul_zero]
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> field_simp

/-! ### The figures -/

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {X Y : ℕ → C}
  {f : 𝟙_ C ⟶ labelObj (footColour X Y) (linkRow (g + 1))}

variable (X Y g f) in
/-- The linking part of the closing in space. -/
def linkSpace : Figure C :=
  (linkingFigure X Y g f).map (closeMap g)

/-- The ribbons of the linking part at positive heights right of the origin are sliding feet. -/
theorem exists_slide_of_mem {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : z ∈ (linkSpace g X Y f).1) (h0 : z.1.2.2 ≠ 0) (h1 : 0 ≤ z.1.1) :
    ∃ x : HoleFoot, (x.1 = .back ∨ x.1 = .front) ∧ x.2 < g + 1 ∧ ∃ t ∈ Icc (0 : ℝ) 1,
      ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ e : ℝ, z = (slideCurve g x t,
        (a * outward (footColour X Y x).2) • deriv (slideCurve g x) t,
        b • ((0, 0, 4 * (g : ℝ) + 12) : ℝ × ℝ × ℝ) + e • deriv (slideCurve g x) t,
        (footColour X Y x).1) := by
  obtain ⟨z₀, hz₀, rfl⟩ := hz
  have halone : (linkArchesAlone X Y g).diagram.figure =
      (⨆ i : Fin (g + 1), curveFigure (capCurve g .back i) (fun _ => (1, 0, 0)) (outward false)
          (Y i)) :=
    (figure_capData X Y g (k := .back) (L := labels (linkRow (g + 1))) (l := [])
      _ _ _ _ _ _ _).trans (by simp [footColour])
  rw [linkingFigure, linkCoupon, figure_windowCoupon (footColour X Y) _
    (pointList_of_pts rfl (fun _ => Iff.rfl)
      ((pairwise_linkRow (g := g) le_rfl).imp fun h => by linarith)), restLanes, slideLanes,
    figure_stepLanes, figure_stepLanes, halone] at hz₀
  simp only [Figure.map, Prod.fst_sup, Prod.fst_iSup, iSup_eq_iUnion, sup_eq_union, union_empty,
    mem_union, mem_image, mem_iUnion] at hz₀
  rcases hz₀ with ⟨_, ⟨z₁, ⟨x, hx, s, -, a, -, b, -, c, rfl⟩, rfl⟩, rfl⟩ |
    ⟨_, ⟨x, hx, s, -, a, -, b, -, c, rfl⟩, rfl⟩ |
    ⟨_, ⟨x, hx, t, ht, a, ha, b, hb, c, rfl⟩, rfl⟩ |
    ⟨_, ⟨i, s, -, a, -, b, -, c, rfl⟩, rfl⟩
  · exact absurd (by simp [closeMap, layerMap, Block.tube, Block.lHalf, Block.app_rect]) h0
  · exfalso
    have hs := (startPlace_mem_link (g := g) (labels_linkRow_mem.1 hx).1
      (labels_linkRow_mem.1 hx).2).2
    rw [lt_div_iff₀ (by positivity)] at hs
    simp [closeMap, layerMap, stepPath] at h1
    nlinarith [(g.cast_nonneg : (0 : ℝ) ≤ g)]
  · refine ⟨x, (labels_linkRow_mem.1 hx).1, (labels_linkRow_mem.1 hx).2, t, ht, a, ha, b, hb, c,
      ?_⟩
    set γ := fun s => ((stepPath (startPlace g) (endPlace g) (footDepth g) x s).1,
      (stepPath (startPlace g) (endPlace g) (footDepth g) x s).2, s)
    have hγ : DifferentiableAt ℝ γ t := by
      have h1 := contDiff_smoothStep (1 / 20) (3 / 10)
      have h2 := contDiff_smoothStep (23 / 25) (49 / 50)
      have h3 := contDiff_smoothStep (7 / 20) (9 / 10)
      have : ContDiff ℝ ∞ γ := by
        simp only [γ, stepPath, stepOut, stepAlong]
        fun_prop
      exact this.differentiable (by simp) t
    have hd : deriv (slideCurve g x) t = fderiv ℝ (slideSpace g) (γ t) (deriv γ t) :=
      fderiv_comp_deriv t (differentiable_slideSpace _) hγ
    have hL : ∀ v, fderiv ℝ (closeMap g) (layerMap (3 / 8) (1 / 16) (γ t))
        (fderiv ℝ (layerMap (3 / 8) (1 / 16)) (γ t) v) = fderiv ℝ (slideSpace g) (γ t) v :=
      fun v => by
        rw [show slideSpace g = closeMap g ∘ layerMap (3 / 8) (1 / 16) from rfl,
          fderiv_comp _ ((contDiff_closeMap g).differentiable (by simp) _)
            (differentiable_layerMap _ _ _), ContinuousLinearMap.comp_apply]
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
    · show fderiv ℝ (closeMap g) _ (fderiv ℝ _ (γ t) ((a * _) • deriv γ t)) = _
      rw [hL, map_smul, hd]
    · show fderiv ℝ (closeMap g) _ (fderiv ℝ _ (γ t) (b • _ + c • deriv γ t)) = _
      rw [hL, map_add, map_smul, map_smul, hd, fderiv_slideSpace_frame]
  · exact absurd (by simp [closeMap, layerMap, capCurve]) h0

/-- **Near the axis, in the window, there is only the front foot.** -/
theorem exists_of_mem_linkingFigure {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : z ∈ (linkSpace g X Y f).1) (hw : z.1.2.2 ∈ rimWindow j)
    (hr : Complex.normSq (rimReading j z.1) ≤ 3 / 2) :
    ∃ h ∈ Ioo (-2 : ℝ) 3, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ e : ℝ,
      z = (rimCentre j h, a • rimVelocity j h,
        b • ((0, 0, 1) : ℝ × ℝ × ℝ) + e • rimVelocity j h, Y j) := by
  obtain ⟨x, hx, hxj, t, ht, a, ha, b, hb, c, rfl⟩ := exists_slide_of_mem hz
    (rimWindow_bounds hw).1.ne'
    (le_of_not_gt fun h => (normSq_rimReading_of_neg h).not_ge hr)
  obtain ⟨rfl, h, hh, rfl⟩ := slide_mem_window hx hxj hw hr
  obtain ⟨e1, e2⟩ := deriv_slideCurve (g := g) (j := j) hh
  refine ⟨h, hh, a * (rimRate j)⁻¹, mul_pos ha (inv_pos.2 (rimRate_pos j)),
    b * (4 * (g : ℝ) + 12), mul_pos hb (by positivity), c * (rimRate j)⁻¹, ?_⟩
  simp only [e1, e2, footColour, outward, if_true, mul_one, smul_smul]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
  simp

/-- The front foot is in the linking part all along the window. -/
theorem mem_linkingFigure_centre (hj : j < g + 1) {h : ℝ} (hh : h ∈ Ioo (-2 : ℝ) 3) {a b e : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    (rimCentre j h, a • rimVelocity j h,
      b • ((0, 0, 1) : ℝ × ℝ × ℝ) + e • rimVelocity j h, Y j) ∈ (linkSpace g X Y f).1 := by
  obtain ⟨r1, r2⟩ := rimTime_mem (j := j) hh
  obtain ⟨e1, e2⟩ := deriv_slideCurve (g := g) (j := j) hh
  have hM : (0 : ℝ) < 4 * g + 12 := by positivity
  have hx : ((Foot.front, j) : HoleFoot) ∈ labels (linkRow (g + 1)) :=
    labels_linkRow_mem.2 ⟨Or.inr rfl, hj⟩
  have hsub : (curveFigure (fun s => ((stepPath (startPlace g) (endPlace g) (footDepth g)
      (Foot.front, j) s).1, (stepPath (startPlace g) (endPlace g) (footDepth g)
      (Foot.front, j) s).2, s)) (fun _ => (1, 0, 0)) (outward true) (Y j)).map
        (layerMap (3 / 8) (1 / 16)) ≤ linkingFigure X Y g f := by
    refine le_sup_of_le_right (le_sup_of_le_right (le_sup_of_le_left ?_))
    rw [slideLanes, figure_stepLanes, map_iSup_mem]
    exact le_iSup₂_of_le (Foot.front, j) hx le_rfl
  have hγd : Differentiable ℝ fun s => ((stepPath (startPlace g) (endPlace g) (footDepth g)
      (Foot.front, j) s).1, (stepPath (startPlace g) (endPlace g) (footDepth g)
      (Foot.front, j) s).2, s) := by
    have h1 := contDiff_smoothStep (1 / 20) (3 / 10)
    have h2 := contDiff_smoothStep (23 / 25) (49 / 50)
    have h3 := contDiff_smoothStep (7 / 20) (9 / 10)
    refine ContDiff.differentiable (n := ∞) ?_ (by simp)
    simp only [stepPath, stepOut, stepAlong]
    fun_prop
  have hk := rimRate_pos j
  have hmem : (rimCentre j h, a • rimVelocity j h,
      b • ((0, 0, 1) : ℝ × ℝ × ℝ) + e • rimVelocity j h, Y j) ∈
      ((curveFigure (fun s => ((stepPath (startPlace g) (endPlace g) (footDepth g)
      (Foot.front, j) s).1, (stepPath (startPlace g) (endPlace g) (footDepth g)
      (Foot.front, j) s).2, s)) (fun _ => (1, 0, 0)) (outward true) (Y j)).map
        (slideSpace g)).1 := by
    rw [curveFigure, curveFigureOn_map differentiable_slideSpace hγd]
    refine ⟨rimTime j h, ⟨by linarith, by linarith⟩, a * rimRate j, mul_pos ha hk,
      b / (4 * (g : ℝ) + 12), div_pos hb hM, e * rimRate j, ?_⟩
    show _ = (slideCurve g (Foot.front, j) (rimTime j h),
      (a * rimRate j * outward true) • deriv (slideCurve g (Foot.front, j)) (rimTime j h),
      (b / (4 * (g : ℝ) + 12)) • fderiv ℝ (slideSpace g) _ (1, 0, 0) +
        (e * rimRate j) • deriv (slideCurve g (Foot.front, j)) (rimTime j h), Y j)
    rw [e1, e2, fderiv_slideSpace_frame]
    simp only [outward, if_true, mul_one, smul_smul, mul_assoc, mul_inv_cancel₀ hk.ne']
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
    simp [div_mul_cancel₀ _ hM.ne']
  rw [show slideSpace g = closeMap g ∘ layerMap (3 / 8) (1 / 16) from rfl,
    ← Figure.map_map (differentiable_layerMap _ _)
      ((contDiff_closeMap g).differentiable (by simp))] at hmem
  exact image_mono hsub.1 hmem

/-- The coupons of the linking part are in the plane of the holes. -/
theorem linkSpace_coupon_height {w : (unitSquare → ℝ × ℝ × ℝ) × Arrow C}
    (hw : w ∈ (linkSpace g X Y f).2) (q : unitSquare) : (w.1 q).2.2 = 0 := by
  obtain ⟨w₀, hw₀, rfl⟩ := hw
  have halone : (linkArchesAlone X Y g).diagram.figure.2 = ∅ := by
    refine (congrArg Prod.snd (figure_capData X Y g (k := .back) (L := labels (linkRow (g + 1)))
      (l := []) _ _ _ _ _ _ _)).trans ?_
    simp [Prod.snd_iSup, curveFigure]
  rw [linkingFigure, linkCoupon, figure_windowCoupon (footColour X Y) _
    (pointList_of_pts rfl (fun _ => Iff.rfl)
      ((pairwise_linkRow (g := g) le_rfl).imp fun h => by linarith))] at hw₀
  simp only [restLanes, slideLanes, figure_stepLanes, Figure.map, halone, Prod.snd_sup,
    Prod.snd_iSup, segFigure, curveFigure, curveFigureOn_snd, iSup_eq_iUnion, iUnion_empty,
    image_empty, sup_eq_union, union_empty, empty_union, image_singleton,
    mem_singleton_iff] at hw₀
  subst hw₀
  simp [closeMap, layerMap, Block.tube, Block.lHalf, Block.app_rect, flatPlaque,
    Set.domRestrict]

variable (X Y g f j) in
/-- The linking part outside the column. -/
def linkRest : Figure C :=
  ({z ∈ (linkSpace g X Y f).1 | z.1 ∉ linkColumn j '' columnSlab}, (linkSpace g X Y f).2)

omit [MonoidalCategory C] [RightRigidCategory C] in
theorem mem_turnColumn_linkColumn (Z : C) (φ : ℝ → ℝ)
    (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :
    z ∈ ((turnColumn Z φ).map (linkColumn j)).1 ↔ ∃ t ∈ Ioo (-1 : ℝ) 2, ∃ x > (0 : ℝ),
      ∃ y > (0 : ℝ), ∃ w : ℝ, z = (rimCentre j t, x • rimVelocity j t,
        w • rimVelocity j t +
          (y * Real.sin (φ t) / 100, y * Real.cos (φ t) / 100, 0), Z) := by
  constructor
  · rintro ⟨_, ⟨t, ht, x, hx, y, hy, w, rfl⟩, rfl⟩
    exact ⟨t, ht, x, hx, y, hy, w, by simp [fderiv_linkColumn, linkColumn]⟩
  · rintro ⟨t, ht, x, hx, y, hy, w, rfl⟩
    exact ⟨_, ⟨t, ht, x, hx, y, hy, w, rfl⟩, by simp [fderiv_linkColumn, linkColumn]⟩

/-- **The linking part is straight in the column.** -/
theorem linkingFigure_eq_column (hj : j < g + 1) :
    linkSpace g X Y f =
      linkRest g j X Y f ⊔ (turnColumn (Y j) fun _ => 0).map (linkColumn j) := by
  refine Prod.ext (Set.ext fun z => ?_) (by simp [linkRest, turnColumn, Figure.map])
  simp only [linkRest, Prod.fst_sup, sup_eq_union, mem_union, mem_ofPred_eq,
    mem_turnColumn_linkColumn, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, zero_div]
  constructor
  · intro hz
    refine or_iff_not_imp_left.2 fun hn => ?_
    obtain ⟨p, hp, e⟩ : z.1 ∈ linkColumn j '' columnSlab := by
      by_contra h
      exact hn ⟨hz, h⟩
    have hp' := column_subset_topChartDomain (columnSlab_subset_column hp)
    obtain ⟨hw, hpar, hn1⟩ := linkColumn_mem_window (j := j) hp'
    rw [e] at hw hpar hn1
    obtain ⟨h, hh, a, ha, b, hb, c, rfl⟩ := exists_of_mem_linkingFigure hz hw (by linarith)
    obtain rfl : h = p.2.2 := by rw [← hpar]; exact (rimParam_rimHeight hh).symm
    have hZ := deriv_rimHeight_neg (j := j) hh
    have hk := rimRate_pos j
    refine ⟨p.2.2, hp.2, a, ha, b * (3 / 8 * rimRate j) / (-deriv (rimHeight j) p.2.2) * 100,
      mul_pos (div_pos (by positivity) (by linarith)) (by norm_num),
      c + b / deriv (rimHeight j) p.2.2, ?_⟩
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
    simp only [rimVelocity, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    refine Prod.ext (by ring) (Prod.ext ?_ ?_)
    · field_simp
      ring
    · field_simp [hZ.ne]
      ring
  · rintro (⟨hz, -⟩ | ⟨t, ht, x, hx, y, hy, w, rfl⟩)
    · exact hz
    have hh : t ∈ Ioo (-2 : ℝ) 3 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hZ := deriv_rimHeight_neg (j := j) hh
    have hk := rimRate_pos j
    convert mem_linkingFigure_centre (f := f) hj hh hx
      (b := -deriv (rimHeight j) t * (y / 100) / (3 / 8 * rimRate j))
      (e := w + y / 100 / (3 / 8 * rimRate j))
      (div_pos (mul_pos (by linarith) (by positivity)) (by positivity)) using 1
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
    simp only [rimVelocity, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    refine Prod.ext (by ring) (Prod.ext ?_ ?_) <;> field_simp <;> ring

end DefectTQFT.HandlebodyModel

end
