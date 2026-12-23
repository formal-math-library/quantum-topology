/-
Subharmonic functions on Riemann surfaces with boundary.
-/
import Canon.Lemmas.BareCurves.Sheets.Poisson
import Canon.Lemmas.RiemannSurface.BorderedInterior
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.InjectiveDeriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Subharmonic functions

A continuous function on a Riemann surface is subharmonic at a point if it is at most its mean on
small circles round the point, in every coordinate.  This notion is carried over by holomorphic
embeddings, and it gives the maximum principle.

## Main definitions

* `BareCurves.Sheets.IsSubmeanAt`: the inequality at a point of the plane.
* `BareCurves.Sheets.IsDisc`: holomorphic coordinates round an interior point.
* `BareCurves.Sheets.IsSubmean`: the inequality at a point of a surface.

## Main results

* `BareCurves.Sheets.le_poisson`: a subharmonic function is at most the harmonic function with the
  same boundary values.
* `BareCurves.Sheets.le_zero_of_isSubmean`: the maximum principle.
-/

open BorderedRiemannSurface EuclideanHalfSpace Filter Metric Real Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace BareCurves.Sheets

section Plane

variable {w w' : ℂ → ℝ} {z : ℂ}

/-- The function `w` is at most its mean on small circles round `z`. -/
def IsSubmeanAt (w : ℂ → ℝ) (z : ℂ) : Prop :=
  ∀ᶠ r in 𝓝[>] (0 : ℝ), w z ≤ circleAverage w z r

theorem eventually_circleIntegrable (hw : ∀ᶠ y in 𝓝 z, ContinuousAt w y) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), CircleIntegrable w z r := by
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff_ball.1 hw
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr
  exact ContinuousOn.circleIntegrable hr.1.le fun y hy =>
    (h y (by rw [mem_ball, mem_sphere.1 hy]; exact hr.2)).continuousWithinAt

theorem IsSubmeanAt.add (h : IsSubmeanAt w z) (h' : IsSubmeanAt w' z)
    (hw : ∀ᶠ y in 𝓝 z, ContinuousAt w y) (hw' : ∀ᶠ y in 𝓝 z, ContinuousAt w' y) :
    IsSubmeanAt (w + w') z := by
  filter_upwards [h, h', eventually_circleIntegrable hw, eventually_circleIntegrable hw'] with r h1
    h2 h3 h4
  rw [circleAverage_add h3 h4]
  exact add_le_add h1 h2

/-- A larger function with the same value at the point satisfies the inequality, too. -/
theorem IsSubmeanAt.of_le (h : IsSubmeanAt w z) (hw : ∀ᶠ y in 𝓝 z, ContinuousAt w y)
    (hw' : ∀ᶠ y in 𝓝 z, ContinuousAt w' y) (hle : ∀ᶠ y in 𝓝 z, w y ≤ w' y) (hz : w' z ≤ w z) :
    IsSubmeanAt w' z := by
  obtain ⟨ε, hε, h'⟩ := Metric.eventually_nhds_iff_ball.1 hle
  filter_upwards [h, eventually_circleIntegrable hw, eventually_circleIntegrable hw',
    Ioo_mem_nhdsGT hε] with r h1 h3 h4 hr
  refine hz.trans (h1.trans (circleAverage_mono h3 h4 fun y hy => h' y ?_))
  rw [mem_ball, mem_sphere.1 hy, abs_of_pos hr.1]
  exact hr.2

theorem IsSubmeanAt.congr (h : IsSubmeanAt w z) (h' : w =ᶠ[𝓝 z] w') : IsSubmeanAt w' z := by
  obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff_ball.1 h'
  filter_upwards [h, Ioo_mem_nhdsGT hε] with r h2 hr
  rw [← h'.self_of_nhds]
  refine h2.trans_eq (circleAverage_congr_sphere fun y hy => h1 y ?_)
  rw [mem_ball, mem_sphere.1 hy, abs_of_pos hr.1]
  exact hr.2

theorem isSubmeanAt_const (a : ℝ) : IsSubmeanAt (fun _ => a) z :=
  Eventually.of_forall fun r => (circleAverage_const a z r).ge

/-- The real part of a holomorphic function is equal to its means. -/
theorem isSubmeanAt_re {F : ℂ → ℂ} (hF : AnalyticAt ℂ F z) : IsSubmeanAt (fun y => (F y).re) z := by
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff_ball.1 hF.eventually_analyticAt
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr
  have h1 : DiffContOnCl ℂ F (ball z |r|) := by
    refine DifferentiableOn.diffContOnCl fun y hy => ?_
    rw [abs_of_pos hr.1] at hy
    have hy' : y ∈ ball z ε := closedBall_subset_ball hr.2 (closure_ball_subset_closedBall hy)
    exact (h y hy').differentiableAt.differentiableWithinAt
  have h2 : CircleIntegrable F z r := by
    refine ContinuousOn.circleIntegrable hr.1.le fun y hy => ?_
    have hy' : y ∈ ball z ε := by rw [mem_ball, mem_sphere.1 hy]; exact hr.2
    exact (h y hy').continuousAt.continuousWithinAt
  have h3 := Complex.reCLM.circleAverage_comp_comm h2
  rw [h1.circleAverage] at h3
  exact h3.ge

/-- **The strong maximum principle**, near a point. -/
theorem IsSubmeanAt.eventually_eq (h : IsSubmeanAt w z) (hw : ∀ᶠ y in 𝓝 z, ContinuousAt w y)
    (hle : ∀ᶠ y in 𝓝 z, w y ≤ w z) : ∀ᶠ y in 𝓝 z, w y = w z := by
  obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff_ball.1 (hw.and hle)
  obtain ⟨ε', hε', h2⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
  refine Metric.eventually_nhds_iff_ball.2 ⟨min ε ε', lt_min hε hε', fun y hy => ?_⟩
  rcases eq_or_ne y z with rfl | hyz
  · rfl
  by_contra hne
  set r := dist y z with hr
  have hr0 : 0 < r := dist_pos.2 hyz
  have hrε : r < ε := (mem_ball.1 hy).trans_le (min_le_left _ _)
  have h3 : w z ≤ circleAverage w z r := h2 ⟨hr0, (mem_ball.1 hy).trans_le (min_le_right _ _)⟩
  have h4 (θ : ℝ) : circleMap z r θ ∈ ball z ε := by
    rw [mem_ball, mem_sphere.1 (circleMap_mem_sphere z hr0.le θ)]
    exact hrε
  have hc : ContinuousOn (fun θ => w (circleMap z r θ)) (Icc 0 (2 * π)) := fun θ _ =>
    ((h1 _ (h4 θ)).1.comp (continuous_circleMap z r).continuousAt).continuousWithinAt
  obtain ⟨θ, hθ, hθy⟩ : ∃ θ ∈ Icc 0 (2 * π), circleMap z r θ = y := by
    have : y ∈ circleMap z r '' Ioc 0 (2 * π) := by
      rw [image_circleMap_Ioc, abs_of_pos hr0]
      exact hr.symm
    obtain ⟨θ, hθ, h5⟩ := this
    exact ⟨θ, Ioc_subset_Icc_self hθ, h5⟩
  have h5 := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt two_pi_pos hc
    (continuousOn_const (c := w z)) (fun θ _ => (h1 _ (h4 θ)).2)
    ⟨θ, hθ, by rw [hθy]; exact lt_of_le_of_ne ((h1 y (hθy ▸ h4 θ)).2) hne⟩
  have h6 : circleAverage w z r < circleAverage (fun _ => w z) z r := by
    rw [circleAverage_def, circleAverage_def, smul_eq_mul, smul_eq_mul]
    exact mul_lt_mul_of_pos_left h5 (by positivity)
  rw [circleAverage_const] at h6
  linarith

/-- **The maximum principle** on a disc. -/
theorem le_zero_of_isSubmeanAt {r : ℝ} (hw : ContinuousOn w (closedBall 0 r))
    (h0 : ∀ y ∈ sphere 0 r, w y ≤ 0) (h : ∀ y ∈ ball 0 r, 0 < w y → IsSubmeanAt w y)
    (hz : z ∈ closedBall 0 r) : w z ≤ 0 := by
  obtain ⟨y, hy, hmax⟩ := (isCompact_closedBall (0 : ℂ) r).exists_isMaxOn ⟨z, hz⟩ hw
  refine (hmax hz).trans ?_
  by_contra! hpos
  have hball {x : ℂ} (hx : x ∈ closedBall 0 r) (hxy : w x = w y) : x ∈ ball 0 r := by
    refine lt_of_le_of_ne (mem_closedBall.1 hx) fun h' => ?_
    have := h0 x h'
    linarith
  let K : Set ℂ := {x ∈ closedBall 0 r | w x = w y}
  have hK : IsClosed K := hw.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_singleton
  have hK' : IsOpen K := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨hx, hxy⟩
    have hxb := hball hx hxy
    have hn : ∀ᶠ y' in 𝓝 x, y' ∈ ball (0 : ℂ) r := isOpen_ball.mem_nhds hxb
    have h1 := (h x hxb (hxy ▸ hpos)).eventually_eq
      (hn.mono fun y' hy' => hw.continuousAt (mem_of_superset (isOpen_ball.mem_nhds hy')
        ball_subset_closedBall)) (hn.mono fun y' hy' => hxy ▸ hmax (ball_subset_closedBall hy'))
    filter_upwards [h1, hn] with y' h2 h3
    exact ⟨ball_subset_closedBall h3, h2.trans hxy⟩
  have h1 : K = univ := IsClopen.eq_univ ⟨hK, hK'⟩ ⟨y, hy, rfl⟩
  have h2 : (univ : Set ℂ) ⊆ closedBall 0 r := h1 ▸ fun x hx => hx.1
  have := h2 (mem_univ ((|r| + 1 : ℝ) : ℂ))
  rw [mem_closedBall_zero_iff, Complex.norm_real, norm_eq_abs,
    abs_of_pos (by positivity : 0 < |r| + 1)] at this
  linarith [le_abs_self r]

/-- A subharmonic function is at most **the harmonic function** with the same boundary values. -/
theorem le_poisson {r : ℝ} {φ : ℂ → ℝ} (hφ : ContinuousOn φ (sphere 0 r))
    (hw : ContinuousOn w (closedBall 0 r)) (h0 : ∀ y ∈ sphere 0 r, w y ≤ φ y)
    (h : ∀ y ∈ ball 0 r, poisson φ r y < w y → IsSubmeanAt w y) (hz : z ∈ closedBall 0 r) :
    w z ≤ poisson φ r z := by
  have hp := continuousOn_poisson hφ
  refine sub_nonpos.1 (le_zero_of_isSubmeanAt (w := fun y => w y - poisson φ r y) (hw.sub hp)
    (fun y hy => ?_) (fun y hy hy' => ?_) hz)
  · rw [poisson_of_mem_sphere hy]
    exact sub_nonpos.2 (h0 y hy)
  · obtain ⟨F, hF, hF'⟩ := exists_analyticOnNhd_poisson hφ
    have hn : ∀ᶠ y' in 𝓝 y, y' ∈ ball (0 : ℂ) r := isOpen_ball.mem_nhds hy
    have hn' {y' : ℂ} (h1 : y' ∈ ball (0 : ℂ) r) : closedBall (0 : ℂ) r ∈ 𝓝 y' :=
      mem_of_superset (isOpen_ball.mem_nhds h1) ball_subset_closedBall
    have h1 : IsSubmeanAt (fun y => (-F y).re) y := isSubmeanAt_re (hF y hy).neg
    have h2 := (h y hy (sub_pos.1 hy')).add h1 (hn.mono fun y' h3 => hw.continuousAt (hn' h3))
      (hn.mono fun y' h3 => Complex.continuous_re.continuousAt.comp (hF y' h3).neg.continuousAt)
    refine h2.of_le ?_ ?_ ?_ ?_
    · exact hn.mono fun y' h3 => (hw.continuousAt (hn' h3)).add
        (Complex.continuous_re.continuousAt.comp (hF y' h3).neg.continuousAt)
    · exact hn.mono fun y' h3 => (hw.sub hp).continuousAt (hn' h3)
    · exact hn.mono fun y' h3 => by simp [hF' y' h3, sub_eq_add_neg]
    · simp [hF' y hy, sub_eq_add_neg]

end Plane

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- Near `0` the map `γ` is a **holomorphic coordinate** inside the surface `S`. -/
def IsDisc (γ : ℂ → S) : Prop :=
  (∃ U ∈ 𝓝 (0 : ℂ), InjOn γ U) ∧ ∃ e ∈ atlas (EuclideanHalfSpace 2) S, ∃ g : ℂ → ℂ,
    AnalyticAt ℂ g 0 ∧ g 0 ∈ insideTarget e ∧ γ =ᶠ[𝓝 0] insideParam e ∘ g

/-- The function `s` on a surface is **subharmonic** at the point `p`: it is at most its mean on
small circles round `p`, in every coordinate. -/
def IsSubmean (s : S → ℝ) (p : S) : Prop :=
  ∀ γ : ℂ → S, IsDisc γ → γ 0 = p → IsSubmeanAt (s ∘ γ) 0

/-- A holomorphic coordinate is one at all points near `0`, and open there. -/
theorem IsDisc.eventually {γ : ℂ → S} (hγ : IsDisc γ) :
    ∀ᶠ z in 𝓝 (0 : ℂ), IsDisc (fun y => γ (z + y)) ∧ map γ (𝓝 z) = 𝓝 (γ z) := by
  obtain ⟨⟨U, hU, hinj⟩, e, he, g, hg, hg0, hγg⟩ := hγ
  have hU' : ∀ᶠ z in 𝓝 (0 : ℂ), U ∈ 𝓝 z := eventually_mem_nhds_iff.2 hU
  filter_upwards [hU', hg.eventually_analyticAt, hγg.eventually_nhds,
    hg.continuousAt.preimage_mem_nhds ((isOpen_insideTarget e).mem_nhds hg0)] with z h1 h2 h3 h4
  have hadd : Tendsto (fun y : ℂ => z + y) (𝓝 0) (𝓝 z) := by
    have : Continuous fun y : ℂ => z + y := by fun_prop
    simpa using this.tendsto 0
  refine ⟨⟨⟨_, hadd h1, fun x hx y hy hxy => add_left_cancel (hinj hx hy hxy)⟩, e, he,
    fun y => g (z + y), ?_, by simpa using h4, hadd.eventually h3⟩, ?_⟩
  · have h5 : AnalyticAt ℂ (fun y : ℂ => z + y) 0 := by fun_prop
    exact AnalyticAt.comp (g := g) (by simpa using h2) h5
  · have h5 : map g (𝓝 z) = 𝓝 (g z) := by
      refine le_antisymm h2.continuousAt ?_
      refine h2.eventually_constant_or_nhds_le_map_nhds.resolve_left fun h6 => ?_
      have := (h6.and (h3.and (h1 : ∀ᶠ y in 𝓝 z, y ∈ U)))
      have h7 : ∀ᶠ y in 𝓝 z, y = z := by
        have h8 := this.self_of_nhds
        filter_upwards [this] with y hy
        refine hinj hy.2.2 h8.2.2 ?_
        rw [hy.2.1, h8.2.1, Function.comp_apply, Function.comp_apply, hy.1]
      exact (NeBot.ne (inferInstance : (𝓝[≠] z).NeBot)) (by
        rw [← empty_mem_iff_bot, mem_nhdsWithin_iff_eventually]
        exact h7.mono fun y hy hy' => hy' hy)
    rw [Filter.map_congr h3, ← Filter.map_map, h5, map_insideParam_nhds h4,
      h3.self_of_nhds, Function.comp_apply]

theorem IsDisc.continuousAt {γ : ℂ → S} (hγ : IsDisc γ) : ∀ᶠ z in 𝓝 (0 : ℂ), ContinuousAt γ z :=
  hγ.eventually.mono fun _ h => h.2.le

/-- The change of coordinates is holomorphic. -/
theorem IsDisc.exists_analyticAt [BorderedRiemannSurface S] {γ δ : ℂ → S} (hγ : IsDisc γ)
    (hδ : IsDisc δ) (h : γ 0 = δ 0) :
    ∃ τ : ℂ → ℂ, AnalyticAt ℂ τ 0 ∧ τ 0 = 0 ∧ δ =ᶠ[𝓝 0] γ ∘ τ := by
  have hδc := hδ.continuousAt.self_of_nhds
  have hγc := hγ.continuousAt.self_of_nhds
  obtain ⟨⟨U, hU, hinj⟩, e, he, g, hg, hg0, hγg⟩ := hγ
  obtain ⟨-, e', he', g', hg', hg0', hδg⟩ := hδ
  have hs : γ 0 ∈ e.source := by
    rw [hγg.self_of_nhds]
    exact e.map_target hg0.2
  have hH : AnalyticAt ℂ (fun z => toComplex (e (δ z))) 0 := by
    have h1 := BorderedRiemannSurface.isHolomorphicInside e' he' e he
    have h2 : {z : ℂ | 0 < z.im ∧ ofComplex z ∈ (e'.symm ≫ₕ e).source} ∈ 𝓝 (g' 0) := by
      refine ((isOpen_lt continuous_const Complex.continuous_im).inter
        ((e'.symm ≫ₕ e).open_source.preimage continuous_ofComplex)).mem_nhds ⟨hg0'.1, ?_⟩
      rw [mem_preimage, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
      refine ⟨hg0'.2, ?_⟩
      rwa [h, hδg.self_of_nhds] at hs
    refine ((h1.analyticAt h2).comp hg').congr ?_
    filter_upwards [hδg] with z hz
    rw [hz]
    rfl
  have hd : deriv g 0 ≠ 0 := by
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
      ((hg.eventually_analyticAt.and hγg).and (hU : ∀ᶠ z in 𝓝 0, z ∈ U))
    refine StableMappingClass.Moduli.deriv_ne_zero_of_injOn isOpen_ball
      (fun z hz => (hball z hz).1.1.differentiableAt.differentiableWithinAt)
      (fun x hx y hy hxy => ?_) (mem_ball_self hε)
    refine hinj (hball x hx).2 (hball y hy).2 ?_
    rw [(hball x hx).1.2, (hball y hy).1.2, Function.comp_apply, Function.comp_apply, hxy]
  -- the local inverse of the coordinate
  have h1 : HasFDerivAt g
      (ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hd) : ℂ →L[ℂ] ℂ) 0 :=
    hg.differentiableAt.hasDerivAt.hasFDerivAt_equiv hd
  have h2 : ContDiffAt ℂ ω g 0 := hg.contDiffAt
  have hω : (ω : WithTop ℕ∞) ≠ 0 := by simp
  set k := h2.localInverse h1 hω
  have hk : AnalyticAt ℂ k (g 0) := (h2.to_localInverse h1 hω).analyticAt
  have hk0 : k (g 0) = 0 := h2.localInverse_apply_image h1 hω
  have hgk : ∀ᶠ y in 𝓝 (g 0), g (k y) = y := (h2.hasStrictFDerivAt' h1 hω).eventually_right_inverse
  have hH0 : toComplex (e (δ 0)) = g 0 := by
    rw [← h, hγg.self_of_nhds]
    exact toComplex_insideParam hg0
  have hH0' : Tendsto (fun z => toComplex (e (δ z))) (𝓝 0) (𝓝 (g 0)) := hH0 ▸ hH.continuousAt
  have hτ : AnalyticAt ℂ (fun z => k (toComplex (e (δ z)))) 0 :=
    AnalyticAt.comp (f := fun z => toComplex (e (δ z))) (g := k) (by rw [hH0]; exact hk) hH
  have hτ0 : k (toComplex (e (δ 0))) = 0 := by rw [hH0, hk0]
  refine ⟨_, hτ, hτ0, ?_⟩
  have h3 : Tendsto (fun z => k (toComplex (e (δ z)))) (𝓝 0) (𝓝 0) := by
    have := hτ.continuousAt
    rwa [ContinuousAt, hτ0] at this
  filter_upwards [hH0'.eventually hgk, h3.eventually hγg, hδc.eventually
    (e.open_source.mem_nhds (h ▸ hs))] with z h4 h5 h6
  rw [Function.comp_apply, h5, Function.comp_apply, h4, insideParam_toComplex h6]

variable {s s' : S → ℝ} {p : S}

theorem IsDisc.continuousAt_comp {γ : ℂ → S} (hγ : IsDisc γ)
    (hs : ∀ᶠ q in 𝓝 (γ 0), ContinuousAt s q) : ∀ᶠ z in 𝓝 (0 : ℂ), ContinuousAt (s ∘ γ) z := by
  filter_upwards [hγ.continuousAt, hγ.continuousAt.self_of_nhds.eventually hs] with z h1 h2
  exact h2.comp h1

theorem IsSubmean.add (h : IsSubmean s p) (h' : IsSubmean s' p)
    (hs : ∀ᶠ q in 𝓝 p, ContinuousAt s q) (hs' : ∀ᶠ q in 𝓝 p, ContinuousAt s' q) :
    IsSubmean (s + s') p := by
  rintro γ hγ rfl
  exact (h γ hγ rfl).add (h' γ hγ rfl) (hγ.continuousAt_comp hs) (hγ.continuousAt_comp hs')

theorem IsSubmean.of_le (h : IsSubmean s p) (hs : ∀ᶠ q in 𝓝 p, ContinuousAt s q)
    (hs' : ∀ᶠ q in 𝓝 p, ContinuousAt s' q) (hle : ∀ᶠ q in 𝓝 p, s q ≤ s' q) (hp : s' p ≤ s p) :
    IsSubmean s' p := by
  rintro γ hγ rfl
  exact (h γ hγ rfl).of_le (hγ.continuousAt_comp hs) (hγ.continuousAt_comp hs')
    (hγ.continuousAt.self_of_nhds.eventually hle) hp

theorem isSubmean_const (a : ℝ) : IsSubmean (fun _ : S => a) p := fun _ _ _ => isSubmeanAt_const a

/-- A function that has a minimum at the point is subharmonic there. -/
theorem isSubmean_of_forall_le (hs : ∀ᶠ q in 𝓝 p, ContinuousAt s q) (h : ∀ᶠ q in 𝓝 p, s p ≤ s q) :
    IsSubmean s p :=
  (isSubmean_const (s p)).of_le (Eventually.of_forall fun _ => continuousAt_const) hs h le_rfl

variable [BorderedRiemannSurface S]

/-- A function that is, in one coordinate, the real part of a holomorphic one is subharmonic. -/
theorem isSubmean_of_re {γ : ℂ → S} (hγ : IsDisc γ) {F : ℂ → ℂ} (hF : AnalyticAt ℂ F 0)
    (h : ∀ᶠ z in 𝓝 0, s (γ z) = (F z).re) : IsSubmean s (γ 0) := by
  intro δ hδ h0
  obtain ⟨τ, hτ, hτ0, hδτ⟩ := hγ.exists_analyticAt hδ h0.symm
  have h1 : Tendsto τ (𝓝 0) (𝓝 0) := by
    have := hτ.continuousAt
    rwa [ContinuousAt, hτ0] at this
  have h2 : AnalyticAt ℂ (F ∘ τ) 0 := AnalyticAt.comp (by rwa [hτ0]) hτ
  have h3 : ∀ᶠ z in 𝓝 (0 : ℂ), (s ∘ δ) z = ((F ∘ τ) z).re := by
    filter_upwards [hδτ, h1.eventually h] with z h4 h5
    rw [Function.comp_apply, h4]
    exact h5
  have h4 : ∀ᶠ z in 𝓝 (0 : ℂ), ContinuousAt (fun z => ((F ∘ τ) z).re) z :=
    h2.eventually_analyticAt.mono fun z hz =>
      Complex.continuous_re.continuousAt.comp hz.continuousAt
  exact (isSubmeanAt_re h2).of_le h4 ((h3.eventually_nhds.and h4).mono fun z hz =>
    hz.2.congr (hz.1.mono fun y hy => hy.symm)) (h3.mono fun z hz => hz.ge) h3.self_of_nhds.le

/-- The inverse of a chart is a coordinate round each interior point. -/
theorem isDisc_insideParam {e : OpenPartialHomeomorph S (EuclideanHalfSpace 2)}
    (he : e ∈ atlas (EuclideanHalfSpace 2) S) (hq : p ∈ e.source) (hp : p ∈ (𝓡∂ 2).interior S) :
    IsDisc fun y => insideParam e (toComplex (e p) + y) := by
  set c := toComplex (e p)
  have hc : c ∈ insideTarget e := toComplex_mem_insideTarget he hq hp
  have hadd : Continuous fun y : ℂ => c + y := by fun_prop
  have h0 : (fun y : ℂ => c + y) ⁻¹' insideTarget e ∈ 𝓝 0 :=
    hadd.continuousAt.preimage_mem_nhds ((isOpen_insideTarget e).mem_nhds (by simpa using hc))
  refine ⟨⟨_, h0, fun x hx y hy hxy => ?_⟩, e, he, fun y => c + y, by fun_prop, by simpa using hc,
    EventuallyEq.rfl⟩
  have := congrArg (fun q => toComplex (e q)) hxy
  simp only [toComplex_insideParam hx, toComplex_insideParam hy] at this
  exact add_left_cancel this

/-- Round each interior point there is a coordinate. -/
theorem exists_isDisc (hp : p ∈ (𝓡∂ 2).interior S) : ∃ γ : ℂ → S, IsDisc γ ∧ γ 0 = p :=
  have hq := mem_chart_source (EuclideanHalfSpace 2) p
  ⟨_, isDisc_insideParam (chart_mem_atlas _ p) hq hp, by rw [add_zero, insideParam_toComplex hq]⟩

/-- **The strong maximum principle**, near a point. -/
theorem IsSubmean.eventually_eq (h : IsSubmean s p) (hp : p ∈ (𝓡∂ 2).interior S)
    (hs : ∀ᶠ q in 𝓝 p, ContinuousAt s q) (hle : ∀ᶠ q in 𝓝 p, s q ≤ s p) :
    ∀ᶠ q in 𝓝 p, s q = s p := by
  obtain ⟨γ, hγ, rfl⟩ := exists_isDisc hp
  have h1 := (h γ hγ rfl).eventually_eq (hγ.continuousAt_comp hs)
    (hγ.continuousAt.self_of_nhds.eventually hle)
  rwa [← hγ.eventually.self_of_nhds.2, eventually_map]

/-- **The maximum principle.**  A continuous function on a compact surface that is subharmonic where
it is positive, and has a value that is not positive on each component, is never positive. -/
theorem le_zero_of_isSubmean [CompactSpace S] (hs : Continuous s)
    (h : ∀ p, 0 < s p → p ∈ (𝓡∂ 2).interior S ∧ IsSubmean s p)
    (h0 : ∀ p, ∃ q ∈ connectedComponent p, s q ≤ 0) (p : S) : s p ≤ 0 := by
  obtain ⟨y, -, hmax⟩ := isCompact_univ.exists_isMaxOn ⟨p, mem_univ p⟩ hs.continuousOn
  refine (hmax (mem_univ p)).trans ?_
  by_contra! hpos
  have hK : IsClopen {x | s x = s y} := by
    refine ⟨isClosed_eq hs continuous_const, isOpen_iff_mem_nhds.2 fun x (hx : s x = s y) => ?_⟩
    have h1 := h x (hx ▸ hpos)
    filter_upwards [h1.2.eventually_eq h1.1 (Eventually.of_forall fun q => hs.continuousAt)
      (Eventually.of_forall fun q => hx ▸ hmax (mem_univ q))] with q hq
    exact hq.trans hx
  obtain ⟨q, hq, hq'⟩ := h0 y
  have := hK.connectedComponent_subset rfl hq
  exact absurd (this : s q = s y) (by linarith : s q < s y).ne

end BareCurves.Sheets
