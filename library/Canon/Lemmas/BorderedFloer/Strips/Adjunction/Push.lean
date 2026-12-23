/-
Pushes along an angular field that turn by a profile about the puncture.
-/
import Canon.Lemmas.BorderedFloer.DomainFiniteness
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.RayPairs
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.Spin
import Canon.Lemmas.BorderedFloer.Strips.Setup
import Canon.Lemmas.FloerAnalysis.IND.Push
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Analytic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Pushes along angular fields

An angular field has a push that is the turn by its profile near the puncture.  Pushes to
opposite sides of the α-curves, or of the β-circles, are disjoint for small times, the puncture
excepted, which stays.

## Main results

* `BorderedFloer.Strips.Adjunction.exists_rotatingPush`: the push.
* `BorderedFloer.Strips.Adjunction.RotatingPush.eventually_alpha_separated`,
  `BorderedFloer.Strips.Adjunction.RotatingPush.eventually_beta_separated`: the separations.
-/

open scoped Manifold ContDiff Topology Real ComplexConjugate
open Set Filter HeegaardFloer FloerAnalysis FloerAnalysis.TransverseField
  BorderedFloer.DomainFiniteness

noncomputable section

namespace BorderedFloer.Strips.Adjunction

/-! ### Slowing a push down -/

/-- Slowing a push down by a continuous factor multiplies the field by it. -/
theorem isPush_slow {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {Φ : ℝ → S → S}
    {V : S → ℂ} (hΦ : IsPush Φ V) {η : S → ℝ} (hη : Continuous η) :
    IsPush (fun s q => Φ (s * η q) q) (fun q => (η q : ℂ) * V q) := by
  have hc : Continuous fun x : ℝ × S => ((x.1 * η x.2, x.2) : ℝ × S) :=
    ((continuous_fst.mul (hη.comp continuous_snd))).prodMk continuous_snd
  refine ⟨hΦ.continuous.comp hc, fun q => by simp [hΦ.apply_zero], fun φ hφ => ?_⟩
  obtain ⟨W, G, hW, h0, hm, hG, he, hv⟩ := hΦ.exists_quotient φ hφ
  refine ⟨(fun x : ℝ × S => (x.1 * η x.2, x.2)) ⁻¹' W, fun x => η x.2 • G (x.1 * η x.2, x.2),
    hW.preimage hc, fun q hq => by simpa using h0 q hq, fun x hx => hm _ hx,
    ((hη.comp continuous_snd).continuousOn).smul (hG.comp hc.continuousOn fun x hx => hx),
    fun x hx => ?_, fun q hq => ?_⟩
  · rw [he _ hx, smul_smul]
  · simp only [zero_mul, hv q hq, component, Complex.real_smul]
    ring

variable {k : ℕ} {Z : PointedMatchedCircle k} (H : AnalyticBorderedDiagram Z)

/-- The chart at the puncture is a chart of the maximal atlas. -/
theorem endChart_mem : H.endChart ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω H.Surface :=
  OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _
    (StableMappingClass.Moduli.contMDiffOn_omega_of_mdifferentiableOn H.endChart.open_source
      H.endChart_spec.2.2.2.1)
    (StableMappingClass.Moduli.contMDiffOn_omega_of_mdifferentiableOn H.endChart.open_target
      H.endChart_spec.2.2.2.2)

/-- One up to the radius `r`, zero from the radius `R` on. -/
def bump (r R : ℝ) (z : ℂ) : ℝ :=
  max 0 (min 1 ((R - ‖z‖) / (R - r)))

/-- The bump is continuous. -/
theorem continuous_bump (r R : ℝ) : Continuous (bump r R) := by
  unfold bump
  fun_prop

/-- The bump is one up to the inner radius. -/
theorem bump_eq_one {r R : ℝ} (h : r < R) {z : ℂ} (hz : ‖z‖ ≤ r) : bump r R z = 1 := by
  rw [bump, min_eq_left ((one_le_div (by linarith)).2 (by linarith)), max_eq_right zero_le_one]

/-- The bump vanishes from the outer radius on. -/
theorem bump_eq_zero {r R : ℝ} (h : r < R) {z : ℂ} (hz : R ≤ ‖z‖) : bump r R z = 0 := by
  have : (R - ‖z‖) / (R - r) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [bump, max_eq_left ((min_le_right _ _).trans this)]

/-- A time kept between `-1` and `1`. -/
def clamp (s : ℝ) : ℝ :=
  max (-1) (min 1 s)

/-- The clamped time is at most one in absolute value. -/
theorem abs_clamp_le (s : ℝ) : |clamp s| ≤ 1 :=
  abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- Small times are kept. -/
theorem clamp_eq {s : ℝ} (h : |s| ≤ 1) : clamp s = s := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [clamp, min_eq_right h2, max_eq_right h1]

/-- The clamp is continuous. -/
theorem continuous_clamp : Continuous clamp := by
  unfold clamp
  fun_prop

open Classical in
/-- The turn by the clamped time times the bump in the chart at the puncture, the identity
outside. -/
def rotation (f : ℂ → ℝ) (r R : ℝ) (s : ℝ) (q : H.Surface) : H.Surface :=
  if q ∈ H.endChart.source then
    H.endChart.symm (spun f (clamp s * bump r R (H.endChart q)) (H.endChart q))
  else q

/-- The field of the rotation. -/
def rotationField (f : ℂ → ℝ) (r R : ℝ) : H.Surface → ℂ :=
  localField H.endChart fun q =>
    (bump r R (H.endChart q) : ℂ) * spin f (H.endChart q) * H.endChart q

/-- Points of the chart at least `R` from the puncture, or outside it, are not moved. -/
theorem rotation_fixed {f : ℂ → ℝ} {r R : ℝ} (h : r < R) {q : H.Surface}
    (hq : q ∈ H.endChart.source → R ≤ ‖H.endChart q‖) (s : ℝ) : rotation H f r R s q = q := by
  unfold rotation
  split_ifs with hs
  · simp [bump_eq_zero h (hq hs), spun, H.endChart.left_inv hs]
  · rfl

/-- A turn by at most one keeps a small disc inside the unit disc. -/
theorem norm_spun_lt_one {f : ℂ → ℝ} {s : ℝ} (hs : |s| ≤ 1) {z : ℂ} (hz : ‖z‖ ≤ 1 / 4) :
    ‖spun f s z‖ < 1 := by
  refine (norm_spun_le s z).trans_lt ?_
  have h1 : Real.exp |s| < 3 := (Real.exp_le_exp.2 hs).trans_lt Real.exp_one_lt_three
  nlinarith [norm_nonneg z, Real.exp_pos |s|]

/-- **The rotation is a push.** -/
theorem isPush_rotation {f : ℂ → ℝ} (hf : IsEndProfile H f) {r R : ℝ} (hrR : r < R)
    (hR : R < 1 / 4) : IsPush (rotation H f r R) (rotationField H f r R) := by
  classical
  obtain ⟨hsrc, hctr, htgt, -, -⟩ := H.endChart_spec
  have hR1 : R < 1 := by linarith
  have hbump : ∀ s z, |clamp s * bump r R z| ≤ 1 := fun s z => by
    rw [abs_mul]
    refine mul_le_one₀ (abs_clamp_le s) (abs_nonneg _) ?_
    rw [abs_le, bump]
    exact ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans (le_max_left _ _),
      max_le zero_le_one (min_le_left _ _)⟩
  have hball : ∀ {q : H.Surface} (s : ℝ), q ∈ H.endChart.source →
      spun f (clamp s * bump r R (H.endChart q)) (H.endChart q) ∈ H.endChart.target := by
    intro q s hq
    rcases le_or_gt R ‖H.endChart q‖ with hle | hlt
    · rw [bump_eq_zero hrR hle, mul_zero]
      simpa [spun] using H.endChart.map_source hq
    · rw [htgt, mem_ball_zero_iff]
      exact norm_spun_lt_one (hbump _ _) (hlt.trans hR).le
  -- the closed set outside which nothing moves
  set K : Set H.Surface := H.endChart.symm '' Metric.closedBall (0 : ℂ) R with hK
  have hKc : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn
    (H.endChart.continuousOn_symm.mono (htgt ▸ Metric.closedBall_subset_ball hR1))
  have hfix : ∀ {q : H.Surface}, q ∉ K → ∀ s, rotation H f r R s q = q := fun {q} hq s =>
    rotation_fixed H hrR (fun hs => by
      by_contra hlt
      exact hq ⟨_, mem_closedBall_zero_iff.2 (not_le.1 hlt).le, H.endChart.left_inv hs⟩) s
  have hKs : K ⊆ H.endChart.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact H.endChart.map_target (htgt ▸ Metric.closedBall_subset_ball hR1 hz)
  have hfix' : ∀ {x : ℝ × H.Surface}, x.2 ∉ H.endChart.source →
      ∀ᶠ y in 𝓝 x, y.2 ∉ K := fun {x} hx =>
    (hKc.isClosed.isOpen_compl.preimage continuous_snd).mem_nhds fun h => hx (hKs h)
  -- the turned point
  set e : ℝ × ℂ → ℂ := fun y => spun f (clamp y.1 * bump r R y.2) y.2 with he
  have hec : Continuous e := (continuous_spun hf).comp (((continuous_clamp.comp continuous_fst).mul
    ((continuous_bump r R).comp continuous_snd)).prodMk continuous_snd)
  have hz : ∀ {x : ℝ × H.Surface}, x.2 ∈ H.endChart.source →
      ContinuousAt (fun y : ℝ × H.Surface => (y.1, H.endChart y.2)) x := fun {x} hx =>
    continuous_fst.continuousAt.prodMk
      ((H.endChart.continuousAt hx).comp_of_eq continuous_snd.continuousAt rfl)
  have hcont : Continuous fun x : ℝ × H.Surface => rotation H f r R x.1 x.2 := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x.2 ∈ H.endChart.source
    · refine (ContinuousAt.comp_of_eq (g := H.endChart.symm) (f := fun y : ℝ × H.Surface =>
        e (y.1, H.endChart y.2)) (H.endChart.continuousAt_symm (hball _ hx))
        (hec.continuousAt.comp (hz hx)) rfl).congr ?_
      filter_upwards [(H.endChart.open_source.preimage continuous_snd).mem_nhds hx] with y hy
      exact (if_pos hy).symm
    · refine continuous_snd.continuousAt.congr ?_
      filter_upwards [hfix' hx] with y hy using (hfix hy _).symm
  refine ⟨hcont, fun q => ?_, fun ψ hψ => ?_⟩
  · unfold rotation
    split_ifs with hs
    · simp [spun, clamp, H.endChart.left_inv hs]
    · rfl
  -- the quotient of the exponential
  have hds : Continuous (dslope Complex.exp 0) := continuous_iff_continuousAt.2 fun z => by
    rcases eq_or_ne z 0 with rfl | hz
    · exact continuousAt_dslope_same.2 Complex.differentiableAt_exp
    · exact (continuousAt_dslope_of_ne hz).2 Complex.continuous_exp.continuousAt
  set d : ℝ × ℂ → ℂ := fun y =>
    dslope Complex.exp 0 ((y.1 : ℂ) * ((bump r R y.2 : ℂ) * spin f y.2)) *
      ((bump r R y.2 : ℂ) * spin f y.2) * y.2 with hd
  have hdc : Continuous d := continuous_spin_mul hf
    (F := fun y => dslope Complex.exp 0 ((y.1 : ℂ) * ((bump r R y.2.2 : ℂ) * y.2.1)) *
      ((bump r R y.2.2 : ℂ) * y.2.1))
    (by
      have hb := continuous_bump r R
      exact (hds.comp (by fun_prop)).mul (by fun_prop))
  have hd' : ∀ {s : ℝ} {z : ℂ}, |s| ≤ 1 → e (s, z) - z = (s : ℂ) * d (s, z) := fun {s z} hs => by
    have h := sub_smul_dslope Complex.exp 0 ((s : ℂ) * ((bump r R z : ℂ) * spin f z))
    simp only [sub_zero, smul_eq_mul, Complex.exp_zero] at h
    simp only [he, hd, spun, clamp_eq hs]
    push_cast
    rw [mul_assoc (s : ℂ)]
    linear_combination -z * h
  set W : Set (ℝ × H.Surface) := ({x | |x.1| < 1} ∩ {x | x.2 ∈ ψ.source}) ∩
    (fun x : ℝ × H.Surface => rotation H f r R x.1 x.2) ⁻¹' ψ.source with hW
  refine ⟨W, fun x => if x.2 ∈ H.endChart.source then
      dslope (ψ ∘ H.endChart.symm) (H.endChart x.2) (e (x.1, H.endChart x.2)) *
        d (x.1, H.endChart x.2) else 0,
    ((isOpen_lt continuous_fst.abs continuous_const).inter
      (ψ.open_source.preimage continuous_snd)).inter (ψ.open_source.preimage hcont),
    fun q hq => ⟨⟨by simp, hq⟩, ?_⟩, fun x hx => ⟨hx.1.2, hx.2⟩, ?_, fun x hx => ?_,
    fun q hq => ?_⟩
  · simp only [mem_preimage, rotation]
    split_ifs with hs
    · simpa [spun, clamp, H.endChart.left_inv hs] using hq
    · exact hq
  · intro x hx
    refine ContinuousAt.continuousWithinAt ?_
    by_cases hp : x.2 ∈ H.endChart.source
    · have hb : e (x.1, H.endChart x.2) ∈ (H.endChart.symm ≫ₕ ψ).source :=
        ⟨hball _ hp, show H.endChart.symm _ ∈ ψ.source by
          simpa [rotation, hp] using hx.2⟩
      refine ((ContinuousAt.comp_of_eq (g := fun z : ℂ × ℂ => dslope (ψ ∘ H.endChart.symm) z.1 z.2)
        (ChartChange.continuousAt_slope (endChart_mem H) hψ
          (ChartChange.apply_mem_source hp hx.1.2) hb)
        (f := fun y : ℝ × H.Surface => (H.endChart y.2, e (y.1, H.endChart y.2)))
        ((continuous_snd.continuousAt.comp (hz hp)).prodMk (hec.continuousAt.comp (hz hp)))
        rfl).mul (hdc.continuousAt.comp (hz hp))).congr ?_
      filter_upwards [(H.endChart.open_source.preimage continuous_snd).mem_nhds hp] with y hy
      exact (if_pos (show y.2 ∈ H.endChart.source from hy)).symm
    · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
      filter_upwards [hfix' hp] with y hy
      split_ifs with hys
      · have hb : bump r R (H.endChart y.2) = 0 := bump_eq_zero hrR (by
          by_contra hlt
          exact hy ⟨_, mem_closedBall_zero_iff.2 (not_le.1 hlt).le, H.endChart.left_inv hys⟩)
        simp [hd, hb]
      · rfl
  · by_cases hp : x.2 ∈ H.endChart.source
    · simp only [rotation, if_pos hp]
      have h := sub_smul_dslope (ψ ∘ H.endChart.symm) (H.endChart x.2)
        (e (x.1, H.endChart x.2))
      simp only [Function.comp_apply, H.endChart.left_inv hp, hd' hx.1.1.le, smul_eq_mul] at h
      simp only [he] at h ⊢
      rw [← h, Complex.real_smul]
      ring
    · simp [rotation, hp]
  · by_cases hqe : q ∈ H.endChart.source
    · simp only [if_pos hqe, hd, he, clamp, spun, Complex.ofReal_zero, zero_mul, dslope_same,
        Complex.deriv_exp, Complex.exp_zero, one_mul, min_eq_right zero_le_one,
        max_eq_right (show (-1 : ℝ) ≤ 0 by norm_num)]
      rw [component, rotationField, localField, if_pos hqe, ← mul_assoc (deriv _ _) (deriv _ _),
        ChartChange.deriv_mul_deriv (endChart_mem H) (IsManifold.chart_mem_maximalAtlas q) hψ hqe
          (mem_chart_source ℂ q) hq]
    · simp [hqe, component, rotationField, localField]

/-- A push along `V` that near the puncture is the turn by a profile. -/
structure RotatingPush (V : H.Surface → ℂ) where
  /-- The family of maps. -/
  map : ℝ → H.Surface → H.Surface
  /-- It pushes along the field. -/
  isPush : IsPush map V
  /-- The profile. -/
  profile : ℂ → ℝ
  /-- It is a profile of the ends. -/
  isEndProfile : IsEndProfile H profile
  /-- The radius of turning. -/
  radius : ℝ
  /-- The radius lies well inside the chart. -/
  radius_pos : 0 < radius ∧ radius < 1 / 4
  /-- Near the puncture it turns. -/
  rotates : ∀ s, |s| ≤ 1 → ∀ q ∈ H.endChart.source, ‖H.endChart q‖ < radius →
    map s q = H.endChart.symm (spun profile s (H.endChart q))

/-- A function of the chart at the puncture that vanishes from the radius `R` on is continuous
when extended by zero. -/
theorem continuous_indicator_endChart {E : Type*} [Zero E] [TopologicalSpace E] {f : ℂ → E}
    (hf : Continuous f) {R : ℝ} (hR : R < 1) (h0 : ∀ z : ℂ, R ≤ ‖z‖ → f z = 0) :
    Continuous (H.endChart.source.indicator (f ∘ H.endChart)) ∧
      tsupport (H.endChart.source.indicator (f ∘ H.endChart)) ⊆ H.endChart.source := by
  obtain ⟨-, -, htgt, -, -⟩ := H.endChart_spec
  set K : Set H.Surface := H.endChart.symm '' Metric.closedBall (0 : ℂ) R
  have hKc : IsClosed K := ((isCompact_closedBall _ _).image_of_continuousOn
    (H.endChart.continuousOn_symm.mono (htgt ▸ Metric.closedBall_subset_ball hR))).isClosed
  have hKs : K ⊆ H.endChart.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact H.endChart.map_target (htgt ▸ Metric.closedBall_subset_ball hR hz)
  have hts : tsupport (H.endChart.source.indicator (f ∘ H.endChart)) ⊆ K := by
    refine closure_minimal (fun q hq => ?_) hKc
    obtain ⟨hs, hne⟩ := indicator_apply_ne_zero.1 hq
    exact ⟨_, mem_closedBall_zero_iff.2 (le_of_not_ge fun hle => hne (h0 _ hle)),
      H.endChart.left_inv hs⟩
  refine ⟨continuous_of_tsupport fun q hq => ?_, hts.trans hKs⟩
  refine (hf.continuousAt.comp (H.endChart.continuousAt (hKs (hts hq)))).congr ?_
  filter_upwards [H.endChart.open_source.mem_nhds (hKs (hts hq))] with y hy
  exact (indicator_of_mem hy _).symm

/-- **An angular field has a rotating push.** -/
theorem exists_rotatingPush {V : H.Surface → ℂ} (hV : IsAngularField H V) :
    Nonempty (RotatingPush H V) := by
  classical
  obtain ⟨-, -, htgt, -, -⟩ := H.endChart_spec
  obtain ⟨r₁, hr₁, f, hf, hnear⟩ := hV.near_puncture
  obtain ⟨R, hR0, hR1, hRr⟩ : ∃ R, 0 < R ∧ R < 1 / 4 ∧ R < r₁ :=
    ⟨min r₁ (1 / 4) / 2, half_pos (lt_min hr₁ (by norm_num)),
      by linarith [min_le_right r₁ (1 / 4 : ℝ)],
      by linarith [min_le_left r₁ (1 / 4 : ℝ), lt_min hr₁ (show (0 : ℝ) < 1 / 4 by norm_num)]⟩
  set r := R / 2
  have hrR : r < R := half_lt_self hR0
  have hr0 : 0 < r := half_pos hR0
  have hgc0 : Continuous fun z => (bump r R z : ℂ) * spin f z * z := by
    have := (continuous_spin_mul hf (F := fun y => (bump r R y.2.2 : ℂ) * y.2.1) (by
      have hb := continuous_bump r R
      fun_prop)).comp ((continuous_const (y := (0 : ℝ))).prodMk continuous_id)
    exact this
  obtain ⟨hgc, hgs⟩ := continuous_indicator_endChart H
    (f := fun z => (bump r R z : ℂ) * spin f z * z) hgc0 (hR1.trans (by norm_num))
    fun z hz => by simp [bump_eq_zero hrR hz]
  have heq : rotationField H f r R = localField H.endChart
      (H.endChart.source.indicator
        ((fun z => (bump r R z : ℂ) * spin f z * z) ∘ H.endChart)) := by
    funext q
    rw [rotationField, localField, localField]
    split_ifs with hq
    · rw [indicator_of_mem hq]; rfl
    · rfl
  have hW : IsContinuousField (rotationField H f r R) :=
    heq ▸ isContinuousField_localField (endChart_mem H) hgc.continuousOn hgs
  obtain ⟨Φ, hΦ⟩ := exists_push (V := fun q => V q - rotationField H f r R q) fun φ hφ =>
    ((hV.continuous φ hφ).sub (hW φ hφ)).congr fun q _ => by simp [component, mul_sub]
  -- nothing is left of the field where it is the rotation
  have hinside : ∀ q ∈ H.endChart.source, ‖H.endChart q‖ < r →
      V q - rotationField H f r R q = 0 := fun q hq hlt => by
    have hch := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) q
    have hne := ChartChange.deriv_ne_zero hch (endChart_mem H) (mem_chart_source ℂ q) hq
    have h1 := hnear q hq (hlt.trans (hrR.trans hRr))
    rw [component] at h1
    rw [sub_eq_zero]
    apply mul_left_cancel₀ hne
    rw [h1, rotationField, localField, if_pos hq, ← mul_assoc,
      ChartChange.deriv_mul_deriv (endChart_mem H) hch (endChart_mem H) hq (mem_chart_source ℂ q)
        hq, ChartChange.deriv_self hq, one_mul, bump_eq_one hrR hlt.le]
    simp
  obtain ⟨hbc, -⟩ := continuous_indicator_endChart H (continuous_bump (r / 2) r)
    (by linarith) fun z hz => bump_eq_zero (half_lt_self hr0) hz
  set η : H.Surface → ℝ := fun q =>
    1 - H.endChart.source.indicator (bump (r / 2) r ∘ H.endChart) q
  have hη : Continuous η := continuous_const.sub hbc
  have hfield : (fun q => (η q : ℂ) * (V q - rotationField H f r R q)) =
      fun q => V q - rotationField H f r R q := by
    funext q
    by_cases hq : q ∈ H.endChart.source
    · rcases lt_or_ge ‖H.endChart q‖ r with hlt | hge
      · simp [hinside q hq hlt]
      · simp [η, indicator_of_mem hq, bump_eq_zero (half_lt_self hr0) hge]
    · simp [η, indicator_of_notMem hq]
  have hpush := (isPush_rotation H hf hrR hR1).comp (hfield ▸ isPush_slow hΦ hη)
  refine ⟨⟨fun s q => Φ (s * η (rotation H f r R s q)) (rotation H f r R s q), ?_, f, hf, r / 6,
    ⟨by positivity, by linarith⟩, fun s hs q hq hlt => ?_⟩⟩
  · have hsum : rotationField H f r R + (fun q => V q - rotationField H f r R q) = V := by
      funext q
      simp
    exact hsum ▸ hpush
  · have hrot : rotation H f r R s q = H.endChart.symm (spun f s (H.endChart q)) := by
      rw [rotation, if_pos hq, bump_eq_one hrR (by linarith), mul_one, clamp_eq hs]
    have hnorm : ‖spun f s (H.endChart q)‖ ≤ r / 2 := by
      refine (norm_spun_le s _).trans ?_
      have h1 : Real.exp |s| < 3 := (Real.exp_le_exp.2 hs).trans_lt Real.exp_one_lt_three
      nlinarith [norm_nonneg (H.endChart q), Real.exp_pos |s|]
    have hmem : spun f s (H.endChart q) ∈ H.endChart.target := by
      rw [htgt, mem_ball_zero_iff]
      linarith
    have h0 : η (rotation H f r R s q) = 0 := by
      simp only [η, hrot, indicator_of_mem (H.endChart.map_target hmem), Function.comp_apply,
        H.endChart.right_inv hmem, bump_eq_one (half_lt_self hr0) hnorm, sub_self]
    simp only [h0, mul_zero, hΦ.apply_zero]
    exact hrot

/-! ### Separation -/

/-- Pushes to opposite sides of an arc through a point at which the field crosses it are disjoint
near the point. -/
theorem eventually_push_ne {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    {Φ : ℝ → S → S} {V : S → ℂ} (hΦ : IsPush Φ V) {p : S} {F : ℝ → ℂ} {v : ℂ}
    (hF : ContDiffAt ℝ 1 F 0) (hFv : HasDerivAt F v 0) (hV : (conj v * V p).im ≠ 0) {C : Set S}
    (hC : ∀ r > 0, ∀ᶠ x in 𝓝 p, x ∈ C → ∃ a, |a| < r ∧ chartAt ℂ p x = F a) :
    ∀ᶠ z : (ℝ × ℝ) × (S × S) in 𝓝 (((0 : ℝ), (0 : ℝ)), p, p),
      z.1.1 * z.1.2 ≤ 0 → (z.1.1 ≠ 0 ∨ z.1.2 ≠ 0) → z.2.1 ∈ C → z.2.2 ∈ C →
        Φ z.1.1 z.2.1 ≠ Φ z.1.2 z.2.2 := by
  set φ := chartAt ℂ p
  obtain ⟨W, G, hW, h0, -, hG, he, hv⟩ :=
    hΦ.exists_quotient φ (IsManifold.chart_mem_maximalAtlas p)
  set A := V p with hAdef
  set κ := |(conj v * A).im| with hκ
  have hκ0 : 0 < κ := abs_pos.2 hV
  have hn : 0 < ‖v‖ := norm_pos_iff.2 fun e => hV (by simp [e])
  set D := 2 * (‖A‖ + 1) / ‖v‖ with hD
  have hD0 : 0 ≤ D := by positivity
  set η := min (min 1 (‖v‖ / 2)) (κ / (2 * ‖v‖ * (D + 1))) with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hη2 : η ≤ ‖v‖ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hη3 : η * (2 * ‖v‖ * (D + 1)) ≤ κ := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have hmem : ((0 : ℝ), p) ∈ W := h0 p (mem_chart_source ℂ p)
  have hA : G (0, p) = A := (hv p (mem_chart_source ℂ p)).trans (component_chartAt V p)
  have hG' : ∀ᶠ x in 𝓝 ((0 : ℝ), p), x ∈ W ∧ ‖G x - A‖ ≤ η := by
    have h := ((hG.continuousAt (hW.mem_nhds hmem)).tendsto.sub_const A).norm
    rw [hA, sub_self, norm_zero] at h
    filter_upwards [hW.mem_nhds hmem, h.eventually (eventually_lt_nhds hη0)] with x h1 h2
    exact ⟨h1, h2.le⟩
  obtain ⟨r, hr, hlin⟩ := Metric.eventually_nhds_iff.1 (Asymptotics.isLittleO_iff.1
    ((hF.hasStrictDerivAt' hFv one_ne_zero).hasStrictFDerivAt.isLittleO) hη0)
  have hz : Continuous fun z : (ℝ × ℝ) × (S × S) => ((z.1.1, z.2.1), (z.1.2, z.2.2)) := by
    fun_prop
  have e := (hz.tendsto (((0 : ℝ), (0 : ℝ)), p, p)).eventually
    ((hG'.and ((continuous_snd.tendsto _).eventually (hC r hr))).prod_nhds
      (hG'.and ((continuous_snd.tendsto _).eventually (hC r hr))))
  filter_upwards [e] with ⟨⟨s, s'⟩, x, x'⟩ ⟨⟨⟨hz1, hG1⟩, hc1⟩, ⟨⟨hz2, hG2⟩, hc2⟩⟩ hsign hne
    hx hx' heq
  simp only at hz1 hz2 hG1 hG2 hc1 hc2 hsign hne heq
  obtain ⟨a, ha, hax⟩ := hc1 hx
  obtain ⟨b, hb, hbx⟩ := hc2 hx'
  have hlin' : ‖F a - F b - (a - b) • v‖ ≤ η * |a - b| := by
    simpa using hlin (y := (a, b)) (by simpa [Prod.dist_eq] using max_lt ha hb)
  set H1 := G (s, x)
  set H2 := G (s', x')
  have q1 : φ (Φ s' x') - F a = s • H1 := by rw [← heq, ← hax]; exact he _ hz1
  have q2 : φ (Φ s' x') - F b = s' • H2 := by rw [← hbx]; exact he _ hz2
  set δ := s' - s
  set Δ := a - b
  have hsum : |s| + |s'| = |δ| := by
    rcases le_total 0 s with hs | hs <;> rcases le_total 0 s' with hs' | hs'
    · rcases mul_eq_zero.1 (le_antisymm hsign (mul_nonneg hs hs')) with h | h <;> simp [δ, h]
    · rw [abs_of_nonneg hs, abs_of_nonpos hs', abs_of_nonpos (show δ ≤ 0 by linarith)]
      ring
    · rw [abs_of_nonpos hs, abs_of_nonneg hs', abs_of_nonneg (show 0 ≤ δ by linarith)]
      ring
    · rcases mul_eq_zero.1 (le_antisymm hsign (mul_nonneg_of_nonpos_of_nonpos hs hs')) with h | h
        <;> simp [δ, h]
  have hδ : 0 < |δ| := by
    rcases hne with h | h
    · linarith [abs_pos.2 h, abs_nonneg s']
    · linarith [abs_pos.2 h, abs_nonneg s]
  have hmain : ‖Δ • v - δ • A‖ ≤ η * |Δ| + η * |δ| := by
    have : Δ • v - δ • A = -(F a - F b - Δ • v) + (s' • (H2 - A) - s • (H1 - A)) := by
      rw [smul_sub, smul_sub, ← q1, ← q2]
      simp only [δ, sub_smul]
      abel
    rw [this, ← hsum, mul_add]
    refine (norm_add_le _ _).trans (add_le_add (by rwa [norm_neg])
      ((norm_sub_le _ _).trans ?_))
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, add_comm, mul_comm η, mul_comm η]
    gcongr
  have hΔ : |Δ| ≤ D * |δ| := by
    have h1 : ‖v‖ * |Δ| ≤ ‖A‖ * |δ| + (η * |Δ| + η * |δ|) := by
      have := norm_le_norm_add_norm_sub' (Δ • v) (δ • A)
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs] at this
      linarith
    rw [hD, div_mul_eq_mul_div, le_div_iff₀ hn]
    nlinarith [abs_nonneg Δ, abs_nonneg δ]
  have him : κ * |δ| ≤ ‖v‖ * (η * |Δ| + η * |δ|) := by
    have h1 : (conj v * (Δ • v - δ • A)).im = -(δ * (conj v * A).im) := by
      simp [Complex.mul_im]
      ring
    have h2 := (Complex.abs_im_le_norm (conj v * (Δ • v - δ • A))).trans_eq (norm_mul _ _)
    rw [h1, abs_neg, abs_mul, Complex.norm_conj, ← hκ] at h2
    rw [mul_comm κ]
    exact h2.trans (mul_le_mul_of_nonneg_left hmain (norm_nonneg _))
  nlinarith [mul_le_mul_of_nonneg_left hΔ (mul_nonneg hn.le hη0.le),
    mul_le_mul_of_nonneg_right hη3 hδ.le, mul_pos hκ0 hδ]

variable {H} {V : H.Surface → ℂ}

/-- Near the puncture the lower set is the rays in the directions of the ends of the arcs. -/
theorem eq_zero_or_exists_ray {q : H.Surface} (hs : q ∈ H.endChart.source) (hq : q ∈ H.alphaSet) :
    H.endChart q = 0 ∨ ∃ a, H.endChart q =
      (‖H.endChart q‖ : ℂ) * Complex.exp ((H.angle a : ℂ) * Complex.I) := by
  rcases hq with (hq | hq) | hq
  · left
    rw [show q = H.puncture from hq, H.endChart_spec.2.1]
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hq
    exact absurd hs (disjoint_left.1 (H.circle_spec.2.1 i).2 hi)
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hq
    rw [← H.endChart.left_inv hs] at hi
    exact ((H.arc_rays i _ (H.endChart_spec.2.2.1 ▸ H.endChart.map_source hs)).1 hi).imp_right
      fun ⟨a, _, ha⟩ => ⟨a, ha⟩

/-- Pushes for small times to opposite sides meet on the lower set at the puncture alone. -/
theorem RotatingPush.eventually_alpha_separated (P : RotatingPush H V) (hV : IsAngularField H V) :
    ∀ᶠ t : ℝ × ℝ in 𝓝 0, ∀ a ∈ H.alphaSet ×ˢ H.alphaSet, t.1 * t.2 ≤ 0 →
      (t.1 ≠ 0 ∨ t.2 ≠ 0) → P.map t.1 a.1 = P.map t.2 a.2 →
        a.1 = H.puncture ∧ a.2 = H.puncture := by
  have hcl : IsCompact H.alphaSet := (isClosed_alphaSet H).isCompact
  suffices h : ∀ a ∈ H.alphaSet ×ˢ H.alphaSet,
      ∀ᶠ z : (ℝ × ℝ) × (H.Surface × H.Surface) in 𝓝 (0, a), z.2.1 ∈ H.alphaSet →
        z.2.2 ∈ H.alphaSet → z.1.1 * z.1.2 ≤ 0 → (z.1.1 ≠ 0 ∨ z.1.2 ≠ 0) →
        P.map z.1.1 z.2.1 = P.map z.1.2 z.2.2 → z.2.1 = H.puncture ∧ z.2.2 = H.puncture by
    filter_upwards [(hcl.prod hcl).eventually_forall_of_forall_eventually
      (P := fun (t : ℝ × ℝ) (a : H.Surface × H.Surface) => a.1 ∈ H.alphaSet → a.2 ∈ H.alphaSet →
        t.1 * t.2 ≤ 0 → (t.1 ≠ 0 ∨ t.2 ≠ 0) → P.map t.1 a.1 = P.map t.2 a.2 →
          a.1 = H.puncture ∧ a.2 = H.puncture) h] with t ht a ha
    exact ht a ha ha.1 ha.2
  rintro ⟨x, x'⟩ ⟨hx, -⟩
  by_cases hne : x = x'
  swap
  · have h1 : Continuous fun z : (ℝ × ℝ) × (H.Surface × H.Surface) => P.map z.1.1 z.2.1 :=
      P.isPush.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
        (continuous_fst.comp continuous_snd))
    have h2 : Continuous fun z : (ℝ × ℝ) × (H.Surface × H.Surface) => P.map z.1.2 z.2.2 :=
      P.isPush.continuous.comp ((continuous_snd.comp continuous_fst).prodMk
        (continuous_snd.comp continuous_snd))
    filter_upwards [(isOpen_ne_fun h1 h2).mem_nhds
      (x := ((0 : ℝ × ℝ), x, x')) (by simpa [P.isPush.apply_zero] using hne)] with z hz
    exact fun _ _ _ _ e => absurd e hz
  subst hne
  by_cases hxp : x = H.puncture
  · subst hxp
    obtain ⟨hsrc, hctr, htgt, -, -⟩ := H.endChart_spec
    have hnear : ∀ᶠ q in 𝓝 H.puncture, q ∈ H.endChart.source ∧ ‖H.endChart q‖ < P.radius :=
      Filter.Eventually.and (H.endChart.open_source.mem_nhds hsrc)
        ((H.endChart.continuousAt hsrc).norm.eventually
          (eventually_lt_nhds (by simpa [hctr] using P.radius_pos.1)))
    have hgap : ∀ᶠ t : ℝ × ℝ in 𝓝 0, |t.1| < 1 ∧ |t.2| < 1 ∧
        ∀ a b, Complex.exp (((H.angle a - H.angle b : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((t.2 * endSign Z b - t.1 * endSign Z a : ℝ) : ℂ) * Complex.I) →
            a = b := by
      refine (Metric.eventually_nhds_iff.2 ⟨1, one_pos, fun t ht => ?_⟩).and
        ((Metric.eventually_nhds_iff.2 ⟨1, one_pos, fun t ht => ?_⟩).and
          (eventually_all.2 fun a => eventually_all.2 fun b => ?_))
      · rw [Prod.dist_eq, max_lt_iff] at ht
        simpa using ht.1
      · rw [Prod.dist_eq, max_lt_iff] at ht
        simpa using ht.2
      · by_cases hab : a = b
        · exact Eventually.of_forall fun _ _ => hab
        · have hap : Apart (H.angle b) (H.angle a) := by
            obtain ⟨ha1, ha2⟩ := H.angle_spec.2 a
            obtain ⟨hb1, hb2⟩ := H.angle_spec.2 b
            exact ⟨H.angle_spec.1.injective.ne hab, abs_lt.2 ⟨by linarith, by linarith⟩⟩
          filter_upwards [(isOpen_ne_fun
            (continuous_const (y := Complex.exp (((H.angle a - H.angle b : ℝ) : ℂ) * Complex.I)))
            (show Continuous fun t : ℝ × ℝ => Complex.exp
              (((t.2 * endSign Z b - t.1 * endSign Z a : ℝ) : ℂ) * Complex.I) by fun_prop)).mem_nhds
            (x := (0 : ℝ × ℝ)) (by simpa using hap.exp_ne_one)] with t ht e
          exact absurd e ht
    filter_upwards [(continuous_fst.tendsto _).eventually hgap,
      (continuous_snd.tendsto _).eventually (hnear.prod_nhds hnear)]
      with ⟨⟨s, s'⟩, y, y'⟩ ⟨hs, hs', hg⟩ ⟨⟨hy, hyr⟩, hy', hyr'⟩ hyA hyA' hsign hnz heq
    simp only at hs hs' hg hy hyr hy' hyr' hyA hyA' hsign hnz heq
    rw [P.rotates _ hs.le _ hy hyr, P.rotates _ hs'.le _ hy' hyr'] at heq
    have hm : ∀ {a : ℝ}, |a| ≤ 1 → ∀ {q : H.Surface}, ‖H.endChart q‖ < P.radius →
        spun P.profile a (H.endChart q) ∈ H.endChart.target := fun ha q hq => by
      rw [htgt, mem_ball_zero_iff]
      exact norm_spun_lt_one ha (hq.trans P.radius_pos.2).le
    have he := congrArg H.endChart heq
    rw [H.endChart.right_inv (hm hs.le hyr), H.endChart.right_inv (hm hs'.le hyr')] at he
    suffices h0 : H.endChart y = 0 by
      have h0' : H.endChart y' = 0 :=
        spun_eq_zero_iff.1 (he ▸ spun_eq_zero_iff.2 h0)
      exact ⟨H.endChart.injOn hy hsrc (h0.trans hctr.symm),
        H.endChart.injOn hy' hsrc (h0'.trans hctr.symm)⟩
    by_contra h0
    obtain ⟨a, ha⟩ := (eq_zero_or_exists_ray hy hyA).resolve_left h0
    obtain ⟨b, hb⟩ := (eq_zero_or_exists_ray hy' hyA').resolve_left fun h =>
      h0 (spun_eq_zero_iff.1 (he.trans (spun_eq_zero_iff.2 h)))
    obtain ⟨h1, h1'⟩ := spun_ray P.isEndProfile a ha s
    obtain ⟨h2, h2'⟩ := spun_ray P.isEndProfile b hb s'
    have hnorm : ‖H.endChart y'‖ = ‖H.endChart y‖ := by
      rw [← h1', ← h2', he]
    rw [h1, h2, hnorm, mul_right_inj' (by simpa using h0)] at he
    obtain rfl := hg a b (by
      rw [Complex.exp_eq_exp_iff_exists_int] at he ⊢
      obtain ⟨n, hn⟩ := he
      push_cast at hn
      exact ⟨n, by push_cast; linear_combination hn⟩)
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
    have him : (s - s') * endSign Z a = n * (2 * π) := by
      have := congrArg Complex.im hn
      simp at this
      linarith
    have hlt : |(n : ℝ)| < 1 := by
      obtain ⟨hs1, hs2⟩ := abs_lt.1 hs
      obtain ⟨hs1', hs2'⟩ := abs_lt.1 hs'
      rcases endSign_eq (Z := Z) a with e | e <;> rw [e] at him <;> push_cast at him <;>
        exact abs_lt.2 ⟨by nlinarith [Real.two_le_pi], by nlinarith [Real.two_le_pi]⟩
    obtain rfl : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
    rw [Int.cast_zero, zero_mul] at him
    have hss : s = s' := by
      rcases endSign_eq (Z := Z) a with e | e <;> rw [e] at him <;> push_cast at him <;> linarith
    subst hss
    exact hnz.elim (fun h => h (mul_self_eq_zero.1 (le_antisymm hsign (mul_self_nonneg s))))
      fun h => h (mul_self_eq_zero.1 (le_antisymm hsign (mul_self_nonneg s)))
  · obtain ⟨i, t, rfl⟩ := exists_alphaCurve H hx hxp
    obtain ⟨hemb, hsm⟩ := alphaCurve_spec H i
    obtain ⟨F, hF, hFv, -, hFC⟩ := exists_arc hemb (hsm t hxp).1
    have hcross : (conj (velocity (alphaCurve H i) t) * V (alphaCurve H i t)).im ≠ 0 := by
      rcases i with i | i
      · exact hV.cross_alpha i t
      · exact hV.cross_arc i t fun h => hxp (h ▸ (H.arc_spec.1 i).2.1)
    have hA := eventually_mem_range_alphaCurve H hxp (mem_range_self t)
    filter_upwards [eventually_push_ne P.isPush hF hFv hcross (C := H.alphaSet) fun r hr => by
      filter_upwards [hFC r hr, hA] with q hq hqA h using hq (hqA h)] with z hz h1 h2 h3 h4 h5
    exact absurd h5 (hz h3 h4 h1 h2)

/-- Pushes of the upper circles for small times to opposite sides are disjoint. -/
theorem RotatingPush.eventually_beta_separated (P : RotatingPush H V) (hV : IsAngularField H V) :
    ∀ᶠ t : ℝ × ℝ in 𝓝 0, ∀ a ∈ H.betaSet ×ˢ H.betaSet, t.1 * t.2 ≤ 0 →
      (t.1 ≠ 0 ∨ t.2 ≠ 0) → P.map t.1 a.1 ≠ P.map t.2 a.2 := by
  have hcl : IsCompact H.betaSet := (isClosed_betaSet H).isCompact
  suffices h : ∀ a ∈ H.betaSet ×ˢ H.betaSet,
      ∀ᶠ z : (ℝ × ℝ) × (H.Surface × H.Surface) in 𝓝 (0, a), z.2.1 ∈ H.betaSet →
        z.2.2 ∈ H.betaSet → z.1.1 * z.1.2 ≤ 0 → (z.1.1 ≠ 0 ∨ z.1.2 ≠ 0) →
        P.map z.1.1 z.2.1 ≠ P.map z.1.2 z.2.2 by
    filter_upwards [(hcl.prod hcl).eventually_forall_of_forall_eventually
      (P := fun (t : ℝ × ℝ) (a : H.Surface × H.Surface) => a.1 ∈ H.betaSet → a.2 ∈ H.betaSet →
        t.1 * t.2 ≤ 0 → (t.1 ≠ 0 ∨ t.2 ≠ 0) → P.map t.1 a.1 ≠ P.map t.2 a.2) h] with t ht a ha
    exact ht a ha ha.1 ha.2
  rintro ⟨x, x'⟩ ⟨hx, -⟩
  by_cases hne : x = x'
  swap
  · have h1 : Continuous fun z : (ℝ × ℝ) × (H.Surface × H.Surface) => P.map z.1.1 z.2.1 :=
      P.isPush.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
        (continuous_fst.comp continuous_snd))
    have h2 : Continuous fun z : (ℝ × ℝ) × (H.Surface × H.Surface) => P.map z.1.2 z.2.2 :=
      P.isPush.continuous.comp ((continuous_snd.comp continuous_fst).prodMk
        (continuous_snd.comp continuous_snd))
    filter_upwards [(isOpen_ne_fun h1 h2).mem_nhds
      (x := ((0 : ℝ × ℝ), x, x')) (by simpa [P.isPush.apply_zero] using hne)] with z hz
    exact fun _ _ _ _ => hz
  subst hne
  obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hx
  obtain ⟨F, hF, hFv, -, hFC⟩ :=
    exists_arc (H.circle_spec.1 j).1.isEmbedding ((H.circle_spec.1 j).1.contMDiff t)
  have hB := eventually_mem_range_beta H (p := H.beta j t) (j := j) (mem_range_self t)
  filter_upwards [eventually_push_ne P.isPush hF hFv (hV.cross_beta j t) (C := H.betaSet)
    fun r hr => by
      filter_upwards [hFC r hr, hB] with q hq hqB h using hq (hqB h)] with z hz h1 h2 h3 h4
  exact hz h3 h4 h1 h2

end BorderedFloer.Strips.Adjunction
