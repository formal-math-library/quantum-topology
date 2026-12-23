/-
The one-holed torus as one pair of pants closed up along a circle.
-/
import Canon.Lemmas.BordismPresentation.Markings.OneHoledTorus.Point
import Canon.Lemmas.BordismPresentation.GenusZero.ChartOrientation
import Canon.Lemmas.Surface.HalfTwistModel
import Canon.Lemmas.Surface.PantsModel
import Canon.Surface.Curve

/-!
# The piece of the one-holed torus

The coordinates close the standard pair of pants up to the one-holed torus: both holes go to
the circle `u = -1`, their lowest points to `(-1, i)`, and the outer circle to the boundary.

## Main definitions

* `BordismPresentation.OneHoledTorus.eSurface`: the e-surface.
* `BordismPresentation.OneHoledTorus.curve`, `.seam`: the two circles.

## Main results

* `BordismPresentation.OneHoledTorus.isPieceChart_chart`: the coordinates are a chart of the one
  piece of the torus cut along the curve.
-/

open scoped Manifold ContDiff Topology
open Set Function Metric Filter Surface Surface.Planar

noncomputable section

namespace BordismPresentation.OneHoledTorus

theorem mem_openHoledDisc_iff {z : ℂ} :
    z ∈ openHoledDisc 2 pantsHoles ↔ weight z < 19 / 4 ∧ 2 * |z.re| < weight z := by
  have hd : ∀ (c : ℂ) (r : ℝ), 0 ≤ r → (dist z c < r ↔
      (z.re - c.re) * (z.re - c.re) + (z.im - c.im) * (z.im - c.im) < r ^ 2) := fun c r hr => by
    rw [dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hr, Complex.sq_norm, Complex.normSq_apply,
      Complex.sub_re, Complex.sub_im]
  have hd' : ∀ (c : ℂ) (r : ℝ), 0 ≤ r → (dist z c ≤ r ↔
      (z.re - c.re) * (z.re - c.re) + (z.im - c.im) * (z.im - c.im) ≤ r ^ 2) := fun c r hr => by
    rw [dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) hr, Complex.sq_norm, Complex.normSq_apply,
      Complex.sub_re, Complex.sub_im]
  simp only [openHoledDisc, Set.mem_sdiff, mem_closedBall, pantsHoles, Finset.mem_insert,
    Finset.mem_singleton, mem_iUnion, mem_ball, exists_prop, not_exists, not_and,
    forall_eq_or_imp, forall_eq]
  rw [hd 0 2 (by norm_num), hd' _ _ (by norm_num), hd' _ _ (by norm_num)]
  simp [weight]
  rcases abs_choice z.re with h | h <;> rw [h]
  · have := abs_nonneg z.re
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · have := abs_nonneg z.re
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

theorem openHoledDisc_subset : openHoledDisc 2 pantsHoles ⊆ holedDisc 2 pantsHoles :=
  fun _ hz => mem_holedDisc_iff.2 ((mem_openHoledDisc_iff.1 hz).imp le_of_lt le_of_lt)

theorem mem_outer_iff {z : ℂ} : z ∈ sphere (0 : ℂ) 2 ↔ weight z = 19 / 4 := by
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
    Complex.sq_norm, Complex.normSq_apply]
  unfold weight
  constructor <;> intro h <;> linarith

theorem mem_hole_iff {z : ℂ} {s : ℝ} (hs : s = 1 ∨ s = -1) :
    z ∈ sphere (s : ℂ) (1 / 2) ↔ weight z = 2 * (s * z.re) := by
  rw [mem_sphere, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2),
    Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, weight]
  rcases hs with rfl | rfl <;> constructor <;> intro h <;> nlinarith

theorem outer_subset : sphere (0 : ℂ) 2 ⊆ holedDisc 2 pantsHoles := by
  intro z hz
  rw [mem_outer_iff] at hz
  refine mem_holedDisc_iff.2 ⟨hz.le, ?_⟩
  unfold weight at hz
  rw [weight, hz]
  nlinarith [sq_abs z.re, abs_nonneg z.re]

theorem hole_subset {s : ℝ} (hs : s = 1 ∨ s = -1) :
    sphere (s : ℂ) (1 / 2) ⊆ holedDisc 2 pantsHoles := by
  intro z hz
  rw [mem_hole_iff hs] at hz
  have h : |z.re| = s * z.re := by
    have h0 : 0 ≤ s * z.re := by
      have : (0 : ℝ) ≤ weight z := by unfold weight; positivity
      linarith
    rw [← abs_of_nonneg h0, abs_mul]
    rcases hs with rfl | rfl <;> simp
  refine mem_holedDisc_iff.2 ⟨?_, by rw [h, hz]⟩
  have ha : |z.re| * |z.re| = z.re * z.re := abs_mul_abs_self _
  unfold weight at hz ⊢
  rw [← h] at hz
  nlinarith [abs_nonneg z.re]

theorem continuous_weight : Continuous weight := by
  unfold weight
  fun_prop

theorem continuousOn_raw : ContinuousOn raw (holedDisc 2 pantsHoles) := by
  have hW : Continuous spread := by
    unfold spread weight
    fun_prop
  have hne : ∀ z ∈ holedDisc 2 pantsHoles, spread z ≠ 0 := fun z hz => (spread_pos hz).ne'
  have hr : ContinuousOn radial (holedDisc 2 pantsHoles) :=
    (continuous_const.mul continuous_weight).continuousOn.div hW.continuousOn hne
  have hu : ContinuousOn rawU (holedDisc 2 pantsHoles) := by
    refine Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
      ((continuousOn_const.sub hr).prodMk (ContinuousOn.div ?_ ?_ fun z hz => ?_))
    · exact (continuous_const.mul Complex.continuous_re).continuousOn.mul
        (continuousOn_const.sub hr).sqrt
    · exact hW.continuousOn.mul (hr.add continuousOn_const).sqrt
    · exact mul_ne_zero (hne z hz)
        (Real.sqrt_pos.2 (by linarith [(radial_bounds hz).1])).ne'
  have hw : ContinuousOn rawW (holedDisc 2 pantsHoles) :=
    Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
      (((continuous_weight.sub continuous_const).continuousOn.div hW.continuousOn hne).prodMk
        (((continuous_const.mul Complex.continuous_im).neg).continuousOn.div hW.continuousOn hne))
  refine ContinuousOn.prodMk ?_ ?_ <;>
    refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 ?_
  · exact hu.congr fun z hz => congrArg Prod.fst (coords_raw hz)
  · exact hw.congr fun z hz => congrArg Prod.snd (coords_raw hz)

theorem continuousOn_chart : ContinuousOn chart (holedDisc 2 pantsHoles) :=
  isEmbedding_toTorus.isInducing.continuousOn_iff.2
    ((straighten.continuous.comp_continuousOn continuousOn_raw).congr fun _ hz => toTorus_chart hz)

theorem injOn_chart : InjOn chart (openHoledDisc 2 pantsHoles) := fun z hz w hw e => by
  rw [← back_chart (openHoledDisc_subset hz) (mem_openHoledDisc_iff.1 hz).2.ne',
    ← back_chart (openHoledDisc_subset hw) (mem_openHoledDisc_iff.1 hw).2.ne', e]

/-- The curve `u = -1`. -/
def curve : Set Body :=
  {x | (x : ℂ × ℂ).1 = -1}

/-- The circle `w = i`. -/
def seam : Set Body :=
  {x | (x : ℂ × ℂ).2 = Complex.I}

theorem level_pos_curve {x : Body} (hx : x ∈ curve) : 0 < level (x : ℂ × ℂ) := by
  have h := abs_circle_re_le (toTorus x).2
  rw [coe_toTorus_snd] at h
  have e : (x : ℂ × ℂ).1.re = -1 := by rw [show (x : ℂ × ℂ).1 = -1 from hx]; simp
  unfold level
  rw [e]
  linarith [(abs_le.1 h).2]

theorem disjoint_curve : Disjoint curve ((𝓡∂ 2).boundary Body) :=
  disjoint_left.2 fun x hx hb => by
    rw [boundary_eq] at hb
    exact (level_pos_curve hx).ne' hb

/-- The point `-1` of the circle. -/
def negOne : Circle :=
  ⟨-1, mem_sphere_zero_iff_norm.2 (by simp)⟩

/-- The curve as a loop. -/
def curveLoop (w : Circle) : Body :=
  ofTorus (negOne, w)

theorem toTorus_curveLoop (w : Circle) :
    toTorus (curveLoop w) = (negOne, w) := by
  refine toTorus_ofTorus ?_
  show 0 ≤ 39 - 13 * (-1 : ℂ).re - 38 * (w : ℂ).re
  simp
  linarith [(abs_le.1 (abs_circle_re_le w)).2]

theorem isEmbedding_curveLoop : Topology.IsEmbedding curveLoop := by
  refine (Topology.IsEmbedding.of_comp_iff isEmbedding_toTorus).1 ?_
  rw [show toTorus ∘ curveLoop = _ from funext toTorus_curveLoop]
  exact isEmbedding_prodMkRight _

theorem range_curveLoop : range curveLoop = curve := by
  ext x
  constructor
  · rintro ⟨w, rfl⟩
    exact congrArg (fun p : Circle × Circle => (p.1 : ℂ)) (toTorus_curveLoop w)
  · intro hx
    exact ⟨(toTorus x).2, injective_toTorus ((toTorus_curveLoop _).trans
      (Prod.ext (Subtype.ext hx.symm) rfl))⟩

theorem isSimpleClosedCurve_curve : IsSimpleClosedCurve curve :=
  ⟨curveLoop, isEmbedding_curveLoop, range_curveLoop⟩

/-- The open pair of pants goes onto everything but the boundary and the curve. -/
theorem image_chart_open : chart '' openHoledDisc 2 pantsHoles =
    ((𝓡∂ 2).boundary Body ∪ ⋃₀ {curve})ᶜ := by
  rw [sUnion_singleton, boundary_eq]
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    have h := openHoledDisc_subset hz
    rintro (e | e)
    · exact (mem_openHoledDisc_iff.1 hz).1.ne ((level_chart h).1 e)
    · exact (mem_openHoledDisc_iff.1 hz).2.ne' ((chart_fst_eq_iff h).1 e)
  · intro hx
    have hne : (x : ℂ × ℂ).1 ≠ -1 := fun e => hx (Or.inr e)
    obtain ⟨h1, h2, -⟩ := back_spec (p := toTorus x) x.2.2 hne
    obtain ⟨a, b⟩ := mem_holedDisc_iff.1 h1
    refine ⟨_, mem_openHoledDisc_iff.2 ⟨lt_of_le_of_ne a fun e => hx (Or.inl ?_),
      lt_of_le_of_ne b h2.symm⟩, chart_back hne⟩
    show level (x : ℂ × ℂ) = 0
    rw [← chart_back hne]
    exact (level_chart h1).2 e

theorem isPreconnected_image_chart_open :
    IsPreconnected (chart '' openHoledDisc 2 pantsHoles) :=
  (PantsModel.inner_eq ▸ PantsModel.isPreconnected_inner).image _
    (continuousOn_chart.mono openHoledDisc_subset)

theorem isCutComponent_chart :
    IsCutComponent (𝓡∂ 2) {curve} (chart '' openHoledDisc 2 pantsHoles) := by
  have h0 : (0 : ℂ) ∈ openHoledDisc 2 pantsHoles := mem_openHoledDisc_iff.2 (by norm_num [weight])
  refine ⟨chart 0, image_chart_open ▸ mem_image_of_mem _ h0, ?_⟩
  refine subset_antisymm ?_ ((connectedComponentIn_subset _ _).trans image_chart_open.ge)
  exact isPreconnected_image_chart_open.subset_connectedComponentIn (mem_image_of_mem _ h0)
    image_chart_open.le

theorem image_chart_outer : chart '' sphere (0 : ℂ) 2 = (𝓡∂ 2).boundary Body := by
  rw [boundary_eq]
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (level_chart (outer_subset hz)).2 (mem_outer_iff.1 hz)
  · intro hx
    have hne : (x : ℂ × ℂ).1 ≠ -1 := fun e => (level_pos_curve (x := x) e).ne' hx
    refine ⟨_, mem_outer_iff.2 ((level_chart (back_spec (p := toTorus x) x.2.2 hne).1).1 ?_),
      chart_back hne⟩
    rw [chart_back hne]
    exact hx

theorem injOn_chart_outer : InjOn chart (sphere (0 : ℂ) 2) := by
  have key : ∀ z ∈ sphere (0 : ℂ) 2, weight z ≠ 2 * |z.re| := fun z hz e => by
    have h := mem_outer_iff.1 hz
    rw [h] at e
    unfold weight at h
    nlinarith [sq_abs z.re, sq_nonneg z.im]
  intro z hz w hw e
  rw [← back_chart (outer_subset hz) (key z hz), ← back_chart (outer_subset hw) (key w hw), e]

/-- Each hole goes one to one onto the curve. -/
theorem chart_hole {s : ℝ} (hs : s = 1 ∨ s = -1) :
    InjOn chart (sphere (s : ℂ) (1 / 2)) ∧ chart '' sphere (s : ℂ) (1 / 2) = curve := by
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3 : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  have data : ∀ z ∈ sphere (s : ℂ) (1 / 2), weight z = 2 * |z.re| ∧ |z.re| = s * z.re ∧
      spread z = |z.re| ∧ 0 < |z.re| := by
    intro z hz
    have hmem := hole_subset hs hz
    have e := (mem_hole_iff hs).1 hz
    have ha : |z.re| = s * z.re := by
      have h0 : 0 ≤ s * z.re := by
        have : (0 : ℝ) ≤ weight z := by unfold weight; positivity
        linarith
      rw [← abs_of_nonneg h0, abs_mul]
      rcases hs with rfl | rfl <;> simp
    rw [← ha] at e
    have hsp : spread z = |z.re| := by
      refine (sq_eq_sq₀ (spread_pos hmem).le (abs_nonneg _)).1 ?_
      rw [spread_sq hmem, e, mul_pow, sq_abs]
      ring
    exact ⟨e, ha, hsp, hsp ▸ spread_pos hmem⟩
  constructor
  · intro z hz w hw e
    have hzm := hole_subset hs hz
    have hwm := hole_subset hs hw
    have h := congrArg toTorus e
    rw [toTorus_chart hzm, toTorus_chart hwm] at h
    have hW : rawW z = rawW w := by
      have := congrArg (fun p => (coords p).2) (straighten.injective h)
      simpa only [coords_raw hzm, coords_raw hwm] using this
    obtain ⟨a1, a2, a3, a4⟩ := data z hz
    obtain ⟨b1, b2, b3, b4⟩ := data w hw
    have hre := congrArg Complex.re hW
    have him := congrArg Complex.im hW
    simp only [rawW, a1, a3, b1, b3] at hre him
    have hx : |z.re| = |w.re| := by
      rw [div_eq_div_iff a4.ne' b4.ne'] at hre
      linarith
    apply Complex.ext
    · calc z.re = s * (s * z.re) := by rw [← mul_assoc, hs2, one_mul]
        _ = s * (s * w.re) := by rw [← a2, ← b2, hx]
        _ = w.re := by rw [← mul_assoc, hs2, one_mul]
    · rw [← hx, div_left_inj' a4.ne', neg_inj] at him
      exact mul_left_cancel₀ hs3.ne' him
  · refine subset_antisymm ?_ fun x hx => ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact (chart_fst_eq_iff (hole_subset hs hz)).2 (data z hz).1
    set o := straighten.symm (toTorus x) with ho
    set R := (o.2 : ℂ).re with hR
    have hw := circle_re_im o.2
    have hRle := (abs_le.1 (abs_circle_re_le o.2)).2
    set N := 3 / (2 * (2 - R)) with hN
    have hN0 : 0 < N := div_pos (by norm_num) (by linarith)
    have hNR : N * (2 * (2 - R)) = 3 := div_mul_cancel₀ _ (by linarith)
    set z : ℂ := ⟨s * N, -(N * (o.2 : ℂ).im) / √3⟩ with hz
    have hwz : weight z = 2 * N := by
      show (s * N) ^ 2 + (-(N * (o.2 : ℂ).im) / √3) ^ 2 + 3 / 4 = _
      rw [div_pow, h3]
      linear_combination N ^ 2 * hs2 + N ^ 2 / 3 * hw + (N * (2 + R) / 6 - 1 / 4) * hNR
    have hmem : z ∈ sphere (s : ℂ) (1 / 2) := by
      refine (mem_hole_iff hs).2 ?_
      rw [hwz]
      show _ = 2 * (s * (s * N))
      rw [← mul_assoc s, hs2, one_mul]
    obtain ⟨a1, -, a3, -⟩ := data z hmem
    have hsp : spread z = N := by
      rw [a3]
      show |s * N| = N
      rw [abs_mul, abs_of_pos hN0]
      rcases hs with rfl | rfl <;> simp
    refine ⟨z, hmem, injective_toTorus ?_⟩
    have hzm := hole_subset hs hmem
    rw [toTorus_chart hzm, ← Homeomorph.eq_symm_apply, ← ho]
    have hc := coords_raw hzm
    simp only [coords, Prod.mk.injEq] at hc
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · rw [hc.1, show (o.1 : ℂ) = -1 from hx]
      have h4 : radial z = 4 := by
        rw [radial, hwz, hsp]
        field_simp
        norm_num
      apply Complex.ext <;> simp [rawU, h4]
      norm_num
    · rw [hc.2]
      apply Complex.ext
      · show (weight z - 3 / 2) / spread z = R
        rw [hwz, hsp, div_eq_iff hN0.ne']
        linear_combination hNR / 2
      · show -(√3 * (-(N * (o.2 : ℂ).im) / √3)) / spread z = _
        rw [hsp]
        field_simp

theorem mem_curve_basePoint : basePoint ∈ curve :=
  rfl

/-- The one-holed torus with the image of the lowest point of the outer circle. -/
def eSurface : ESurface (𝓡∂ 2) Body where
  orientation := orientation
  finrank_eq_two := finrank_euclideanSpace_fin
  t2Space := inferInstance
  compactSpace := inferInstance
  markedPoints := {chart outerPoint}
  markedPoints_subset := singleton_subset_iff.2 (image_chart_outer ▸
    mem_image_of_mem _ (by simp [outerPoint]))
  existsUnique_markedPoint x hx := by
    have hp : IsPreconnected ((𝓡∂ 2).boundary Body) := image_chart_outer ▸
      (isPreconnected_sphere (by simp [Complex.rank_real_complex]) 0 2).image _
        (continuousOn_chart.mono outer_subset)
    refine ⟨chart outerPoint, ⟨rfl, hp.subset_connectedComponentIn hx Subset.rfl ?_⟩,
      fun p hp => hp.1⟩
    exact image_chart_outer ▸ mem_image_of_mem _ (by simp [outerPoint])

theorem eventually_chart_eq_angles : chart =ᶠ[𝓝 (0 : ℂ)]
    angles ∘ fun z => (⟨Complex.arg (rawU z), Complex.arg (-rawW z)⟩ : ℂ) := by
  have h0 : (0 : ℂ) ∈ openHoledDisc 2 pantsHoles := mem_openHoledDisc_iff.2 (by norm_num [weight])
  have hopen : IsOpen (openHoledDisc 2 pantsHoles) := PantsModel.inner_eq ▸
    PantsModel.pants.isOpen_inner
  have hn : holedDisc 2 pantsHoles ∈ 𝓝 (0 : ℂ) :=
    mem_of_superset (hopen.mem_nhds h0) openHoledDisc_subset
  have hc : ContinuousAt (fun z => ((raw z).2 : ℂ).re) 0 :=
    Complex.continuous_re.continuousAt.comp (continuous_subtype_val.continuousAt.comp
      (continuousAt_snd.comp (continuousOn_raw.continuousAt hn)))
  have hlt : ((raw 0).2 : ℂ).re < -bandRadius := by
    have hc := coords_raw (openHoledDisc_subset h0)
    simp only [coords, Prod.mk.injEq] at hc
    rw [hc.2]
    norm_num [rawW, weight, spread, bandRadius]
  filter_upwards [hn, hc.eventually (eventually_lt_nhds hlt)] with z hz hz'
  refine congrArg ofTorus ?_
  rw [(straighten_of_outside (Or.inr (le_abs.2 (Or.inr (by linarith))))).1]
  have hc := coords_raw hz
  simp only [coords, Prod.mk.injEq] at hc
  refine Prod.ext ?_ ?_
  · show _ = Circle.exp (Complex.arg (rawU z))
    rw [← hc.1, Circle.exp_arg]
  · show _ = Circle.exp (Real.pi + Complex.arg (-rawW z))
    rw [← hc.2, Circle.exp_add]
    let n : Circle :=
      ⟨-((raw z).2 : ℂ), mem_sphere_zero_iff_norm.2 (by rw [norm_neg, Circle.norm_coe])⟩
    have he : Circle.exp (Complex.arg (-((raw z).2 : ℂ))) = n := Circle.exp_arg n
    refine Subtype.ext ?_
    rw [he, Circle.coe_mul, Circle.coe_exp, Complex.exp_pi_mul_I]
    show _ = -1 * -((raw z).2 : ℂ)
    ring

/-- The coordinates preserve orientation in the middle. -/
theorem preservesOrientationAt_chart_zero :
    PreservesOrientationAt orientation chart 0 := by
  set g : ℂ → ℂ := fun z => ⟨Complex.arg (rawU z), Complex.arg (-rawW z)⟩ with hg
  have h0 : (0 : ℂ) ∈ openHoledDisc 2 pantsHoles := mem_openHoledDisc_iff.2 (by norm_num [weight])
  have hopen : IsOpen (openHoledDisc 2 pantsHoles) := PantsModel.inner_eq ▸
    PantsModel.pants.isOpen_inner
  have hn : holedDisc 2 pantsHoles ∈ 𝓝 (0 : ℂ) :=
    mem_of_superset (hopen.mem_nhds h0) openHoledDisc_subset
  have hU : ContinuousAt rawU 0 := by
    refine ((continuous_subtype_val.continuousAt.comp (continuousAt_fst.comp
      (continuousOn_raw.continuousAt hn))).congr (mem_of_superset hn fun z hz => ?_))
    exact congrArg Prod.fst (coords_raw hz)
  have hW : ContinuousAt rawW 0 := by
    refine ((continuous_subtype_val.continuousAt.comp (continuousAt_snd.comp
      (continuousOn_raw.continuousAt hn))).congr (mem_of_superset hn fun z hz => ?_))
    exact congrArg Prod.snd (coords_raw hz)
  have hU0 : rawU 0 = 1 := by
    apply Complex.ext <;> norm_num [rawU, radial, weight, spread]
  have hW0 : rawW 0 = -1 := by
    apply Complex.ext <;> norm_num [rawW, weight, spread]
  have hg0 : g 0 = 0 := by
    simp only [hg, hU0, hW0, neg_neg, Complex.arg_one]
    rfl
  have hev : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ openHoledDisc 2 pantsHoles ∧ 0 < (rawU z).re ∧
      (rawW z).re < 0 :=
    (hopen.eventually_mem h0).and
      (((Complex.continuous_re.continuousAt.comp hU).eventually
        (eventually_gt_nhds (by simp [hU0]))).and
        ((Complex.continuous_re.continuousAt.comp hW).eventually
          (eventually_lt_nhds (by simp [hW0]))))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hop : IsOrientationPreservingAt g 0 := by
    refine isOrientationPreservingAt_of_segment hε (fun z hz => ?_) fun t ht z hz e => ?_
    · obtain ⟨hz1, hz2, hz3⟩ := hball hz
      have hc := continuousOn_raw.continuousAt (mem_of_superset (hopen.mem_nhds hz1)
        openHoledDisc_subset)
      refine ContinuousAt.continuousWithinAt ?_
      refine Complex.equivRealProdCLM.symm.continuous.continuousAt.comp
        ((ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg (Or.inl hz2)) ?_).prodMk
          (ContinuousAt.comp (g := Complex.arg)
            (Complex.continuousAt_arg (Or.inl (by simpa using hz3))) ?_))
      · exact (continuous_subtype_val.continuousAt.comp (continuousAt_fst.comp hc)).congr
          (mem_of_superset (hopen.mem_nhds hz1) fun w hw =>
            congrArg Prod.fst (coords_raw (openHoledDisc_subset hw)))
      · exact ((continuous_subtype_val.continuousAt.comp (continuousAt_snd.comp hc)).congr
          (mem_of_superset (hopen.mem_nhds hz1) fun w hw =>
            congrArg Prod.snd (coords_raw (openHoledDisc_subset hw)))).neg
    -- the two angles have the signs of the two coordinates
    obtain ⟨hz1, hz2, hz3⟩ := hball hz.1
    have hmem := openHoledDisc_subset hz1
    have hsp := spread_pos hmem
    have hs3 : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
    have hsu : 0 < 2 * √3 * √(4 - radial z) / (spread z * √(radial z + 2)) := by
      refine div_pos (mul_pos (by positivity) (Real.sqrt_pos.2 ?_))
        (mul_pos hsp (Real.sqrt_pos.2 (by linarith [(radial_bounds hmem).1])))
      have : (rawU z).re = 3 - radial z := rfl
      linarith
    have hiu : (rawU z).im = 2 * √3 * √(4 - radial z) / (spread z * √(radial z + 2)) * z.re := by
      show _ / _ = _
      ring
    have hiw : (-rawW z).im = √3 / spread z * z.im := by
      show -(-(√3 * z.im) / spread z) = _
      ring
    have sign : ∀ (v : ℂ) (k r : ℝ), 0 < v.re → 0 < k → v.im = k * r →
        (1 - t) * Complex.arg v + t * r = 0 → r = 0 := by
      intro v k r hv hk hi h
      rcases lt_trichotomy r 0 with hr | hr | hr
      · have h1 : Complex.arg v < 0 := Complex.arg_neg_iff.2 (hi ▸ mul_neg_of_pos_of_neg hk hr)
        rcases ht.1.eq_or_lt with h0 | h0
        · subst h0; linarith
        · nlinarith [mul_neg_of_pos_of_neg h0 hr,
            mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 ht.2) h1.le]
      · exact hr
      · have hvi : 0 < v.im := hi ▸ mul_pos hk hr
        have h1 : 0 ≤ Complex.arg v := Complex.arg_nonneg_iff.2 hvi.le
        have h2 : Complex.arg v ≠ 0 := fun h0 => hvi.ne' (Complex.arg_eq_zero_iff.1 h0).2
        have h3 : 0 < Complex.arg v := lt_of_le_of_ne h1 h2.symm
        rcases ht.1.eq_or_lt with h0 | h0
        · subst h0; linarith
        · nlinarith [mul_pos h0 hr, mul_nonneg (sub_nonneg.2 ht.2) h1]
    rw [hg0, sub_zero, sub_zero] at e
    have e1 := congrArg Complex.re e
    have e2 := congrArg Complex.im e
    simp [hg] at e1 e2
    refine hz.2 (Complex.ext ?_ ?_)
    · exact sign _ _ _ hz2 hsu hiu e1
    · exact sign _ _ _ (by simpa using hz3) (div_pos hs3 hsp) hiw e2
  refine (PreservesOrientationAt.comp_right (φ := angles) ?_ hop).congr
    eventually_chart_eq_angles.symm
  rw [hg0]
  exact preservesOrientationAt_angles

theorem isPieceChart_chart :
    IsPieceChart eSurface {curve} ({basePoint} ∪ eSurface.markedPoints) 2 pantsHoles chart := by
  refine ⟨continuousOn_chart, injOn_chart, isCutComponent_chart, fun z hz => ?_, ?_, ?_⟩
  · exact preservesOrientationAt_of_isPreconnected (o := eSurface.orientation)
      finrank_euclideanSpace_fin (PantsModel.inner_eq ▸ PantsModel.pants.isOpen_inner)
      (continuousOn_chart.mono openHoledDisc_subset) injOn_chart
      (PantsModel.inner_eq ▸ PantsModel.isPreconnected_inner) Subset.rfl
      (mem_openHoledDisc_iff.2 (by norm_num [weight])) preservesOrientationAt_chart_zero hz
  · rintro C (rfl | ⟨a, ha, rfl⟩)
    · refine ⟨injOn_chart_outer, Or.inr ⟨chart outerPoint, ?_, ?_⟩⟩
      · exact image_chart_outer ▸ mem_image_of_mem _ (by simp [outerPoint])
      · rw [image_chart_outer]
        refine subset_antisymm ?_ (connectedComponentIn_subset _ _)
        exact (image_chart_outer ▸ (isPreconnected_sphere (by simp [Complex.rank_real_complex])
          (0 : ℂ) 2).image _ (continuousOn_chart.mono outer_subset)).subset_connectedComponentIn
          (image_chart_outer ▸ mem_image_of_mem _ (by simp [outerPoint])) Subset.rfl
    · obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ a = (s : ℂ) := by
        simp only [pantsHoles, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
          mem_singleton_iff] at ha
        rcases ha with rfl | rfl
        exacts [⟨-1, Or.inr rfl, by simp⟩, ⟨1, Or.inl rfl, by simp⟩]
      exact ⟨(chart_hole hs).1, Or.inl (chart_hole hs).2⟩
  · rw [PantsModel.vertices_eq]
    rintro z (rfl | rfl | rfl)
    · exact Or.inr rfl
    · exact Or.inl chart_ends.1
    · exact Or.inl chart_ends.2

end BordismPresentation.OneHoledTorus
