/-
The sphere less two points as the torus less a band: the model of a sum with `S¹ × S²`.
-/
import Canon.Lemmas.HeegaardFloer.AngleTorus
import Canon.Lemmas.RiemannSurface.SphereCharts
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Complex.Determinant
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# The sphere less two points in the torus of two angles

The sphere less `1` and `∞` is the plane less `1`; the point at distance `r` and angle `θ` from
`1` goes to the point of angles `θ` and `π + (π - 1) (1 - r²) / (1 + r²)`.  This is an orientation
preserving diffeomorphism onto the torus less the band of second angles in `[-1, 1]`, which holds
the meridian and a sine wave over it, and carries `0` to `(-1, -1)`.

## Main definitions

* `FloerAnalysis.OneHandleAnnulus.band`: the band.
* `FloerAnalysis.OneHandleAnnulus.annulus`: the diffeomorphism.
-/

open scoped Manifold ContDiff Real Topology
open Set Filter HeegaardFloer Canon.Models.RiemannSphereOnePoint

noncomputable section

namespace FloerAnalysis.OneHandleAnnulus

attribute [local instance] sphereChartedSpace

/-- The band of second angles in `[-1, 1]`. -/
def band : Set AngleTorus :=
  (fun p : Circle × ℝ => AngleTorus.mk p.1 (Circle.exp p.2)) '' univ ×ˢ Icc (-1) 1

/-- The band is compact. -/
theorem isCompact_band : IsCompact band :=
  (isCompact_univ.prod isCompact_Icc).image
    (AngleTorus.continuous_mk continuous_fst (Circle.exp.continuous.comp continuous_snd))

/-- The band is connected. -/
theorem isConnected_band : IsConnected band :=
  (((Circle.exp_surjective.range_eq ▸ isPreconnected_range Circle.exp.continuous :
    IsPreconnected (univ : Set Circle)).prod isPreconnected_Icc).image _
      (AngleTorus.continuous_mk continuous_fst
        (Circle.exp.continuous.comp continuous_snd)).continuousOn) |> fun h =>
    ⟨⟨_, (1, 0), ⟨mem_univ _, by norm_num⟩, rfl⟩, h⟩

/-- A point of second angle `t ∈ [-1, 1]` is in the band. -/
theorem mk_exp_mem_band (u : Circle) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    AngleTorus.mk u (Circle.exp t) ∈ band :=
  ⟨(u, t), ⟨mem_univ _, ht⟩, rfl⟩

/-- The angle from `π` of the second coordinate. -/
def height (p : AngleTorus) : ℝ := AngleTorus.angleChart (Circle.exp π) p.2

/-- The second coordinate from the angle. -/
theorem exp_pi_mul_height (p : AngleTorus) : Circle.exp π * Circle.exp (height p) = p.2 := by
  rw [height, AngleTorus.angleChart_apply, Circle.exp_arg, mul_div_cancel]

/-- The band is where the angle from `π` has size at least `π - 1`. -/
theorem notMem_band_iff (p : AngleTorus) : p ∉ band ↔ |height p| < π - 1 := by
  have hπ := Real.pi_gt_three
  have h1 : -π < height p := Complex.neg_pi_lt_arg _
  have h2 : height p ≤ π := Complex.arg_le_pi _
  constructor
  · intro h
    by_contra hle
    rw [not_lt, le_abs] at hle
    refine h ⟨(p.1, if 0 < height p then height p - π else height p + π),
      ⟨mem_univ _, by split_ifs <;> constructor <;> rcases hle with h' | h' <;> linarith⟩,
      Prod.ext rfl ?_⟩
    show Circle.exp _ = p.2
    rw [← exp_pi_mul_height p, ← Circle.exp_add, Circle.exp_eq_exp]
    split_ifs
    · exact ⟨-1, by push_cast; ring⟩
    · exact ⟨0, by push_cast; ring⟩
  · rintro h ⟨⟨u, t⟩, ⟨-, ht1, ht2⟩, rfl⟩
    obtain ⟨hl, hr⟩ := abs_lt.1 h
    have e := exp_pi_mul_height (AngleTorus.mk u (Circle.exp t))
    rw [← Circle.exp_add] at e
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1
      (show Circle.exp (π + height (AngleTorus.mk u (Circle.exp t))) = Circle.exp t from e)
    dsimp only at ht1 ht2
    rcases lt_trichotomy m 0 with hm0 | rfl | hm0
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
      nlinarith
    · push_cast at hm
      linarith
    · have : (1 : ℝ) ≤ m := by exact_mod_cast (show (1 : ℤ) ≤ m by omega)
      nlinarith

/-- The second angle, less `π`, of the image of a point. -/
def level (z : ℂ) : ℝ := (π - 1) * ((1 - Complex.normSq (z - 1)) / (1 + Complex.normSq (z - 1)))

/-- The map on the plane. -/
def planeFun (z : ℂ) : AngleTorus :=
  AngleTorus.mk (Circle.exp (z - 1).arg) (Circle.exp π * Circle.exp (level z))

/-- The level is less than `π - 1` in size off `1`. -/
theorem abs_level_lt {z : ℂ} (hz : z ≠ 1) : |level z| < π - 1 := by
  have hπ := Real.pi_gt_three
  have hr : 0 < Complex.normSq (z - 1) := Complex.normSq_pos.2 (sub_ne_zero.2 hz)
  have h : |(1 - Complex.normSq (z - 1)) / (1 + Complex.normSq (z - 1))| < 1 := by
    rw [abs_div, abs_of_pos (by linarith : 0 < 1 + Complex.normSq (z - 1)),
      div_lt_one (by linarith), abs_lt]
    constructor <;> linarith
  rw [level, abs_mul, abs_of_pos (by linarith : 0 < π - 1)]
  exact mul_lt_of_lt_one_right (by linarith) h

/-- The angle from `π` of the image is the level. -/
theorem height_planeFun {z : ℂ} (hz : z ≠ 1) : height (planeFun z) = level z := by
  have hπ := Real.pi_gt_three
  obtain ⟨h1, h2⟩ := abs_lt.1 (abs_level_lt hz)
  exact AngleTorus.angleChart_mul_exp _ (by linarith) (by linarith)

/-- The map of the plane, lifted near `w + 1` to the plane of the two angles. -/
def lifted (w : ℂ) (z : ℂ) : ℂ :=
  ((w.arg + (Complex.log ((z - 1) / w)).im : ℝ) : ℂ) + ((π + level z : ℝ) : ℂ) * Complex.I

/-- The lift projects to the map off `1`. -/
theorem planeFun_eq_proj {w z : ℂ} (hw : w ≠ 0) (hz : z ≠ 1) :
    planeFun z = AngleTorus.proj (lifted w z) := by
  rw [lifted, AngleTorus.proj_ofReal_add, planeFun, Circle.exp_add, Circle.exp_add π]
  congr 1
  refine Circle.ext ?_
  have hz' : z - 1 ≠ 0 := sub_ne_zero.2 hz
  have e : ∀ v : ℂ, v ≠ 0 → (Circle.exp v.arg : ℂ) = v / (‖v‖ : ℂ) := fun v hv => by
    rw [Circle.coe_exp, eq_div_iff (by simpa using hv), mul_comm, Complex.norm_mul_exp_arg_mul_I]
  rw [Complex.log_im, Circle.coe_mul, e _ hz', e w hw, e _ (div_ne_zero hz' hw), norm_div]
  have h1 : (‖z - 1‖ : ℂ) ≠ 0 := by simpa using hz'
  have h2 : (‖w‖ : ℂ) ≠ 0 := by simpa using hw
  push_cast
  field_simp

/-- The factor by which the lift expands the orientation. -/
def stretch (z : ℂ) : ℝ := 4 * (π - 1) / (1 + Complex.normSq (z - 1)) ^ 2

/-- The stretch is positive. -/
theorem stretch_pos (z : ℂ) : 0 < stretch z := by
  have hπ := Real.pi_gt_three
  have := Complex.normSq_nonneg (z - 1)
  exact div_pos (by linarith) (by positivity)

/-- The derivative of the lift at the point it is made for. -/
def liftedDeriv (z : ℂ) : ℂ →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (Complex.imCLM.comp
      ((ContinuousLinearMap.toSpanSingleton ℂ (z - 1)⁻¹).restrictScalars ℝ)) +
    Complex.I • Complex.ofRealCLM.comp ((-stretch z) • innerSL ℝ (z - 1))

/-- The derivative of the lift. -/
theorem hasFDerivAt_lifted {z : ℂ} (hz : z ≠ 1) :
    HasFDerivAt (lifted (z - 1)) (liftedDeriv z) z := by
  have hw : z - 1 ≠ 0 := sub_ne_zero.2 hz
  have h0 : HasDerivAt (fun x : ℂ => (x - 1) / (z - 1)) (z - 1)⁻¹ z := by
    simpa [one_div] using ((hasDerivAt_id z).sub_const 1).div_const (z - 1)
  have hl : HasDerivAt (fun x : ℂ => Complex.log ((x - 1) / (z - 1))) (z - 1)⁻¹ z := by
    have := (Complex.hasDerivAt_log (z := (z - 1) / (z - 1))
      ((div_self hw).symm ▸ Complex.one_mem_slitPlane)).comp z h0
    simpa [div_self hw, Function.comp_def] using this
  have h1 := Complex.ofRealCLM.hasFDerivAt.comp z
    ((Complex.imCLM.hasFDerivAt.comp z (hl.hasFDerivAt.restrictScalars ℝ)).const_add
      (z - 1).arg)
  have hn : HasFDerivAt (fun x : ℂ => ‖x - 1‖ ^ 2) (2 • innerSL ℝ (z - 1)) z := by
    simpa using ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const 1).norm_sq
  have hlev : HasFDerivAt (fun x : ℂ => π + level x) ((-stretch z) • innerSL ℝ (z - 1)) z := by
    have hq : HasDerivAt (fun t : ℝ => π + (π - 1) * ((1 - t) / (1 + t)))
        (-2 * (π - 1) / (1 + ‖z - 1‖ ^ 2) ^ 2) (‖z - 1‖ ^ 2) := by
      have h := (((hasDerivAt_id (‖z - 1‖ ^ 2)).const_sub 1).div
        ((hasDerivAt_id (‖z - 1‖ ^ 2)).const_add 1)
        (show 1 + id (‖z - 1‖ ^ 2) ≠ 0 by simp; positivity)).const_mul (π - 1)
      refine (h.const_add π).congr_deriv ?_
      simp only [id]
      field_simp
      ring
    have h := hq.comp_hasFDerivAt z hn
    simp only [level, Complex.normSq_eq_norm_sq]
    refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [stretch, Complex.normSq_eq_norm_sq]
    ring
  have h2 := (Complex.ofRealCLM.hasFDerivAt.comp z hlev).const_smul Complex.I
  have hf : lifted (z - 1) = fun x : ℂ =>
      (((z - 1).arg + (Complex.log ((x - 1) / (z - 1))).im : ℝ) : ℂ) +
        Complex.I • ((π + level x : ℝ) : ℂ) := by
    funext x
    rw [lifted, smul_eq_mul, mul_comm Complex.I]
  rw [hf]
  exact h1.add h2

/-- The lift keeps the orientation. -/
theorem det_liftedDeriv_pos {z : ℂ} (hz : z ≠ 1) : 0 < (liftedDeriv z).det := by
  have hc := stretch_pos z
  have hn : 0 < Complex.normSq (z - 1) := Complex.normSq_pos.2 (sub_ne_zero.2 hz)
  suffices (liftedDeriv z).det = stretch z by rw [this]; exact hc
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr, liftedDeriv,
    Complex.inner, Complex.inv_re, Complex.inv_im]
  rw [Complex.normSq_apply] at hn ⊢
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero] at hn ⊢
  have hne : 1 + z.im ^ 2 - z.re * 2 + z.re ^ 2 ≠ 0 := by
    intro h
    nlinarith
  field_simp
  ring_nf
  field_simp
  ring

/-- The lift is smooth near the point it is made for. -/
theorem contDiffAt_lifted {z : ℂ} (hz : z ≠ 1) : ContDiffAt ℝ ∞ (lifted (z - 1)) z := by
  have hw : z - 1 ≠ 0 := sub_ne_zero.2 hz
  have h0 : ContDiffAt ℝ ∞ (fun x : ℂ => (x - 1) / (z - 1)) z :=
    (contDiffAt_id.sub contDiffAt_const).div_const _
  have hl : ContDiffAt ℝ ∞ (fun x : ℂ => Complex.log ((x - 1) / (z - 1))) z :=
    ContDiffAt.comp z (f := fun x : ℂ => (x - 1) / (z - 1))
      ((Complex.contDiffAt_log ((div_self hw).symm ▸ Complex.one_mem_slitPlane)).restrict_scalars ℝ)
      h0
  have hn : ContDiffAt ℝ ∞ (fun x : ℂ => ‖x - 1‖ ^ 2) z :=
    (contDiffAt_id.sub contDiffAt_const).norm_sq ℝ
  have hlev : ContDiffAt ℝ ∞ level z := by
    unfold level
    simp only [Complex.normSq_eq_norm_sq]
    exact contDiffAt_const.mul ((contDiffAt_const.sub hn).div (contDiffAt_const.add hn)
      (by positivity))
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp z
      (contDiffAt_const.add (Complex.imCLM.contDiff.contDiffAt.comp z hl))).add
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp z (contDiffAt_const.add hlev)).mul
      contDiffAt_const)

/-- Near a point off `1` the map is the lift followed by a translation in the chart. -/
theorem eventually_chartAt_planeFun {z : ℂ} (hz : z ≠ 1) :
    ∃ c : ℂ, ∀ᶠ x in 𝓝 z, chartAt ℂ (planeFun z) (planeFun x) = lifted (z - 1) x + c := by
  have hw : z - 1 ≠ 0 := sub_ne_zero.2 hz
  obtain ⟨c, hc⟩ := AngleTorus.eventually_chartAt_proj (planeFun z) (lifted (z - 1) z)
    (planeFun_eq_proj hw hz ▸ mem_chart_source ℂ (planeFun z))
  refine ⟨c, ?_⟩
  filter_upwards [(contDiffAt_lifted hz).continuousAt.eventually hc,
    isOpen_ne.mem_nhds hz] with x hx hx1
  rw [← hx, planeFun_eq_proj hw hx1]

/-- The map is continuous off `1`. -/
theorem continuousAt_planeFun {z : ℂ} (hz : z ≠ 1) : ContinuousAt planeFun z :=
  ((AngleTorus.continuous_proj.continuousAt).comp (contDiffAt_lifted hz).continuousAt).congr
    (Filter.eventuallyEq_of_mem (isOpen_ne.mem_nhds hz) fun _ hx =>
      (planeFun_eq_proj (sub_ne_zero.2 hz) hx).symm)

/-- The point of the plane over a point off the band. -/
def planeInv (p : AngleTorus) : ℂ :=
  1 + (Real.sqrt ((π - 1 - height p) / (π - 1 + height p)) : ℂ) * (p.1 : ℂ)

/-- The map from the sphere less two points onto the torus less the band. -/
def annulus : OpenPartialHomeomorph (OnePoint ℂ) AngleTorus where
  toFun x := x.elim (AngleTorus.mk 1 1) planeFun
  invFun p := (planeInv p : OnePoint ℂ)
  source := {OnePoint.infty, ((1 : ℂ) : OnePoint ℂ)}ᶜ
  target := bandᶜ
  map_source' x hx := by
    induction x using OnePoint.rec with
    | infty => simp at hx
    | coe z =>
      have hz : z ≠ 1 := fun h => hx (by simp [h])
      exact (notMem_band_iff _).2 (height_planeFun hz ▸ abs_level_lt hz)
  map_target' p hp := by
    obtain ⟨h1, h2⟩ := abs_lt.1 ((notMem_band_iff p).1 hp)
    have hpos : 0 < Real.sqrt ((π - 1 - height p) / (π - 1 + height p)) :=
      Real.sqrt_pos.2 (div_pos (by linarith) (by linarith))
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, OnePoint.coe_ne_infty, false_or,
      OnePoint.coe_eq_coe, planeInv, add_eq_left, mul_eq_zero, Circle.coe_ne_zero, or_false,
      Complex.ofReal_eq_zero]
    exact hpos.ne'
  left_inv' x hx := by
    induction x using OnePoint.rec with
    | infty => simp at hx
    | coe z =>
      have hz : z ≠ 1 := fun h => hx (by simp [h])
      have hπ := Real.pi_gt_three
      have hn := Complex.normSq_nonneg (z - 1)
      show (planeInv (planeFun z) : OnePoint ℂ) = z
      rw [planeInv, height_planeFun hz, level]
      congr 1
      have e : (π - 1 - (π - 1) * ((1 - Complex.normSq (z - 1)) / (1 + Complex.normSq (z - 1)))) /
          (π - 1 + (π - 1) * ((1 - Complex.normSq (z - 1)) / (1 + Complex.normSq (z - 1)))) =
          ‖z - 1‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq]
        have : π - 1 ≠ 0 := by linarith
        field_simp
        ring
      rw [e, Real.sqrt_sq (norm_nonneg _)]
      show (1 : ℂ) + (‖z - 1‖ : ℂ) * (Circle.exp (z - 1).arg : ℂ) = z
      rw [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
      ring
  right_inv' p hp := by
    obtain ⟨h1, h2⟩ := abs_lt.1 ((notMem_band_iff p).1 hp)
    have hπ := Real.pi_gt_three
    have hq : 0 < (π - 1 - height p) / (π - 1 + height p) := div_pos (by linarith) (by linarith)
    show planeFun (planeInv p) = p
    rw [planeFun, level, planeInv, add_sub_cancel_left]
    refine Prod.ext ?_ ?_
    · show Circle.exp _ = p.1
      rw [Complex.arg_real_mul _ (Real.sqrt_pos.2 hq), Circle.exp_arg]
    · show _ * _ = p.2
      rw [Complex.normSq_mul, Complex.normSq_ofReal, Circle.normSq_coe, mul_one,
        Real.mul_self_sqrt hq.le]
      convert exp_pi_mul_height p using 3
      have h3 : π - 1 + height p ≠ 0 := by linarith
      have h4 : π - 1 + height p + (π - 1 - height p) ≠ 0 := by linarith
      field_simp
      ring
  open_source := (Set.toFinite _).isClosed.isOpen_compl
  open_target := isCompact_band.isClosed.isOpen_compl
  continuousOn_toFun x hx := by
    induction x using OnePoint.rec with
    | infty => simp at hx
    | coe z =>
      have hz : z ≠ 1 := fun h => hx (by simp [h])
      refine ContinuousAt.continuousWithinAt ?_
      rw [OnePoint.continuousAt_coe]
      exact continuousAt_planeFun hz
  continuousOn_invFun := fun p hp => by
    refine (OnePoint.continuous_coe.continuousAt.comp (f := planeInv) ?_).continuousWithinAt
    obtain ⟨h1, h2⟩ := abs_lt.1 ((notMem_band_iff p).1 hp)
    have hh : ContinuousAt height p := by
      refine ((AngleTorus.angleChart (Circle.exp π)).continuousAt ?_).comp
        AngleTorus.continuous_snd.continuousAt
      rw [AngleTorus.mem_angleChart_source, Complex.mem_slitPlane_iff_arg]
      refine ⟨fun h => ?_, Circle.coe_ne_zero _⟩
      have : height p = π := h
      linarith
    unfold planeInv
    exact continuousAt_const.add ((Complex.continuous_ofReal.continuousAt.comp
      (((continuousAt_const.sub hh).div (continuousAt_const.add hh)
        (show π - 1 + height p ≠ 0 by linarith)).sqrt)).mul
      (continuous_subtype_val.comp AngleTorus.continuous_fst).continuousAt)

/-- Near a finite point the map is smooth, with a derivative of positive determinant. -/
theorem smooth_annulus {z : ℂ} (hz : z ≠ 1) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ annulus ((z : OnePoint ℂ)) ∧
      0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) annulus ((z : OnePoint ℂ)) : ℂ →L[ℝ] ℂ).det := by
  obtain ⟨c, hc⟩ := eventually_chartAt_planeFun hz
  have hcont : ContinuousAt annulus ((z : OnePoint ℂ)) := by
    rw [OnePoint.continuousAt_coe]
    exact continuousAt_planeFun hz
  have hw : writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((z : OnePoint ℂ)) annulus =ᶠ[𝓝 z]
      fun x => lifted (z - 1) x + c := by
    filter_upwards [hc] with x hx
    exact hx
  have hx : extChartAt 𝓘(ℝ, ℂ) ((z : OnePoint ℂ)) (z : OnePoint ℂ) = z := chartZero_coe z
  refine ⟨?_, ?_⟩
  · rw [contMDiffAt_iff]
    refine ⟨hcont, ?_⟩
    rw [hx]
    exact (((contDiffAt_lifted hz).add contDiffAt_const).congr_of_eventuallyEq
      hw).contDiffWithinAt
  · have h : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) annulus ((z : OnePoint ℂ)) (liftedDeriv z) := by
      refine ⟨hcont, ?_⟩
      rw [hx]
      exact (((hasFDerivAt_lifted hz).add_const c).congr_of_eventuallyEq hw).hasFDerivWithinAt
    rw [h.mfderiv]
    exact det_liftedDeriv_pos hz

/-- The map is smooth on its source. -/
theorem contMDiffOn_annulus : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ annulus annulus.source := fun x hx => by
  induction x using OnePoint.rec with
  | infty => exact absurd (mem_insert _ _) hx
  | coe z => exact ((smooth_annulus fun h => hx (by simp [h])).1).contMDiffWithinAt

/-- The map keeps the orientation. -/
theorem det_mfderiv_annulus_pos {x : OnePoint ℂ} (hx : x ∈ annulus.source) :
    0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) annulus x : ℂ →L[ℝ] ℂ).det := by
  induction x using OnePoint.rec with
  | infty => exact absurd (mem_insert _ _) hx
  | coe z => exact (smooth_annulus fun h => hx (by simp [h])).2

/-- The inverse is smooth on the torus less the band. -/
theorem contMDiffOn_annulus_symm :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ annulus.symm annulus.target := fun p hp => by
  obtain ⟨h1, h2⟩ := abs_lt.1 ((notMem_band_iff p).1 hp)
  refine ContMDiffAt.contMDiffWithinAt ?_
  rw [contMDiffAt_iff]
  refine ⟨annulus.continuousAt_symm hp, ?_⟩
  have hπ := Real.pi_gt_three
  let G : ℂ → ℂ := fun w =>
    1 + (Real.sqrt ((π - 1 - (height p + w.im)) / (π - 1 + (height p + w.im))) : ℂ) *
      ((p.1 : ℂ) * Complex.exp ((w.re : ℂ) * Complex.I))
  have hbase : extChartAt 𝓘(ℝ, ℂ) p p = 0 := by
    show AngleTorus.chart p p = 0
    simp [AngleTorus.chart_apply, AngleTorus.angleChart_apply]
  have hev : ∀ᶠ w : ℂ in 𝓝 0, height p + w.im ∈ Ioo (-π) π :=
    (continuous_const.add Complex.continuous_im).continuousAt.eventually
      (isOpen_Ioo.mem_nhds (by constructor <;> simp <;> linarith))
  have hG : ContDiffAt ℝ ∞ G 0 := by
    have hnum : 0 < (π - 1 - (height p + (0 : ℂ).im)) / (π - 1 + (height p + (0 : ℂ).im)) := by
      simp only [Complex.zero_im, add_zero]
      exact div_pos (by linarith) (by linarith)
    have him : ContDiffAt ℝ ∞ (fun w : ℂ => height p + w.im) 0 :=
      contDiffAt_const.add Complex.imCLM.contDiff.contDiffAt
    refine contDiffAt_const.add ((Complex.ofRealCLM.contDiff.contDiffAt.comp 0
      (((contDiffAt_const.sub him).div (contDiffAt_const.add him) ?_).sqrt hnum.ne')).mul
      (contDiffAt_const.mul ((Complex.contDiff_exp (𝕜 := ℝ)).contDiffAt.comp 0
        ((Complex.ofRealCLM.contDiff.comp Complex.reCLM.contDiff).mul
          contDiff_const).contDiffAt)))
    simp only [Complex.zero_im, add_zero]
    linarith
  rw [hbase]
  refine (hG.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [hev] with w hw
  have hq : height (AngleTorus.mk (p.1 * Circle.exp w.re) (p.2 * Circle.exp w.im)) =
      height p + w.im := by
    show AngleTorus.angleChart (Circle.exp π) (p.2 * Circle.exp w.im) = _
    rw [← exp_pi_mul_height p, mul_assoc, ← Circle.exp_add,
      AngleTorus.angleChart_mul_exp _ hw.1 hw.2]
  show chartZero (planeInv ((AngleTorus.chart p).symm w) : OnePoint ℂ) = G w
  rw [chartZero_coe, AngleTorus.chart_symm_apply, planeInv, hq]
  simp [G, AngleTorus.mk, Circle.coe_exp]

/-- The point `0` goes to `(-1, -1)`. -/
theorem annulus_zero :
    annulus ((0 : ℂ) : OnePoint ℂ) = AngleTorus.mk (Circle.exp π) (Circle.exp π) := by
  show planeFun 0 = _
  simp [planeFun, level, Complex.arg_neg_one]

end FloerAnalysis.OneHandleAnnulus

end
