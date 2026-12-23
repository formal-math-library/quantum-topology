/-
Harmonic functions on Riemann surfaces, read in the preferred charts, and the comparison principle.
-/
import Canon.Geometry.Manifold.RiemannSurface
import Canon.Lemmas.FloerAnalysis.NICE.DiskDirichlet
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Harmonicity in charts and comparison

A real function on a Riemann surface is read in the preferred charts.  Harmonicity there does not
depend on the chart, local maxima are only attained by locally constant functions, and functions
which lie below every harmonic function that bounds them on the boundary of a domain obey the
comparison principle with functions supported from above by harmonic ones.
-/

open Complex InnerProductSpace Metric Topology Filter Set
open scoped Manifold ContDiff

namespace FloerAnalysis

/-- A harmonic function stays harmonic after composition with an analytic map. -/
theorem harmonicAt_comp_analyticAt {h : ℂ → ℝ} {T : ℂ → ℂ} {z : ℂ} (hh : HarmonicAt h (T z))
    (hT : AnalyticAt ℂ T z) : HarmonicAt (fun w => h (T w)) z := by
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 hh.eventually
  obtain ⟨F, hF, hFe⟩ := HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq
    (show HarmonicOnNhd h (ball (T z) ε) from fun y hy => hsub hy)
  refine (harmonicAt_congr_nhds ?_).1 ((hF _ (mem_ball_self hε)).fun_comp hT).harmonicAt_re
  filter_upwards [hT.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hε)] with w hw using hFe hw

/-- A harmonic function on the plane is constant near a point at which it has a local maximum. -/
theorem harmonicAt_eventuallyEq_of_isLocalMax {h : ℂ → ℝ} {z : ℂ} (hh : HarmonicAt h z)
    (hmax : IsLocalMax h z) : h =ᶠ[𝓝 z] fun _ => h z := by
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 hh.eventually
  obtain ⟨F, hF, hFe⟩ := HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq
    (show HarmonicOnNhd h (ball z ε) from fun y hy => hsub hy)
  have hb : ∀ᶠ w in 𝓝 z, w ∈ ball z ε := ball_mem_nhds z hε
  rcases (hF _ (mem_ball_self hε)).eventually_constant_or_nhds_le_map_nhds with hc | hle
  · filter_upwards [hc, hb] with w hw hwb
    rw [← hFe hwb, ← hFe (mem_ball_self hε)]
    exact congrArg Complex.re hw
  · exfalso
    have h1 : ∀ᶠ v in 𝓝 (F z), v.re ≤ (F z).re := by
      apply hle
      rw [Filter.mem_map]
      filter_upwards [hmax, hb] with w hw hwb
      have e1 : (F w).re = h w := hFe hwb
      have e2 : (F z).re = h z := hFe (mem_ball_self hε)
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, e1, e2, hw]
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 h1
    have := @hball (F z + (δ / 2 : ℝ)) (by
      simp [dist_eq_norm, abs_of_pos hδ, hδ])
    simp only [Set.mem_ofPred_eq, add_re, ofReal_re] at this
    linarith

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- The change between two preferred charts is analytic where it is defined. -/
theorem analyticAt_chartAt_comp_symm (x y : S) {z : ℂ} (hz : z ∈ (chartAt ℂ x).target)
    (hzy : (chartAt ℂ x).symm z ∈ (chartAt ℂ y).source) :
    AnalyticAt ℂ (fun w => chartAt ℂ y ((chartAt ℂ x).symm w)) z := by
  have h1 : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (fun w => chartAt ℂ y ((chartAt ℂ x).symm w))
      ((chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹' (chartAt ℂ y).source) :=
    contMDiffOn_chart.comp (contMDiffOn_chart_symm.mono inter_subset_left) inter_subset_right
  exact ((contMDiffOn_iff_contDiffOn.1 h1).contDiffAt
    (((chartAt ℂ x).isOpen_inter_preimage_symm (chartAt ℂ y).open_source).mem_nhds
      ⟨hz, hzy⟩)).analyticAt

/-- Bookkeeping for this folder: the function `h` is harmonic at every point of `W` when it is
read in the preferred chart there. -/
def HarmonicInCharts (h : S → ℝ) (W : Set S) : Prop :=
  ∀ x ∈ W, HarmonicAt (fun z => h ((chartAt ℂ x).symm z)) (chartAt ℂ x x)

variable {h u v : S → ℝ} {W : Set S} {x y : S}

omit [RiemannSurface S] in
/-- Harmonicity in charts passes to subsets. -/
theorem HarmonicInCharts.mono (hh : HarmonicInCharts h W) {W' : Set S} (hW : W' ⊆ W) :
    HarmonicInCharts h W' := fun x hx => hh x (hW hx)

omit [RiemannSurface S] in
/-- Harmonicity in charts depends on the function near the points only. -/
theorem HarmonicInCharts.congr (hh : HarmonicInCharts h W) (he : ∀ x ∈ W, u =ᶠ[𝓝 x] h) :
    HarmonicInCharts u W := by
  intro x hx
  refine (harmonicAt_congr_nhds ?_).1 (hh x hx)
  have h1 : Tendsto (chartAt ℂ x).symm (𝓝 (chartAt ℂ x x)) (𝓝 x) :=
    (chartAt ℂ x).tendsto_symm (mem_chart_source ℂ x)
  filter_upwards [h1.eventually (he x hx)] with z hz using hz.symm

/-- The function read in any preferred chart is harmonic. -/
theorem HarmonicInCharts.harmonicAt (hh : HarmonicInCharts h W) (y : S) {z : ℂ}
    (hz : z ∈ (chartAt ℂ y).target) (hzW : (chartAt ℂ y).symm z ∈ W) :
    HarmonicAt (fun w => h ((chartAt ℂ y).symm w)) z := by
  set x := (chartAt ℂ y).symm z with hx
  have hT := analyticAt_chartAt_comp_symm y x hz (mem_chart_source ℂ x)
  refine (harmonicAt_congr_nhds ?_).1
    (harmonicAt_comp_analyticAt (T := fun w => chartAt ℂ x ((chartAt ℂ y).symm w)) (hh x hzW) hT)
  have h1 : (chartAt ℂ y).target ∩ (chartAt ℂ y).symm ⁻¹' (chartAt ℂ x).source ∈ 𝓝 z :=
    ((chartAt ℂ y).isOpen_inter_preimage_symm (chartAt ℂ x).open_source).mem_nhds
      ⟨hz, mem_chart_source ℂ x⟩
  filter_upwards [h1] with w hw
  rw [(chartAt ℂ x).left_inv hw.2]

/-- Harmonicity in charts may be checked in any chart that contains the points. -/
theorem HarmonicInCharts.of_chart (hW : W ⊆ (chartAt ℂ y).source)
    (hh : ∀ x ∈ W, HarmonicAt (fun w => h ((chartAt ℂ y).symm w)) (chartAt ℂ y x)) :
    HarmonicInCharts h W := by
  intro x hx
  have hxt : chartAt ℂ x x ∈ (chartAt ℂ x).target := mem_chart_target ℂ x
  have hxx : (chartAt ℂ x).symm (chartAt ℂ x x) = x := (chartAt ℂ x).left_inv (mem_chart_source ℂ x)
  have hT := analyticAt_chartAt_comp_symm x y hxt (by rw [hxx]; exact hW hx)
  have h2 := harmonicAt_comp_analyticAt (T := fun w => chartAt ℂ y ((chartAt ℂ x).symm w))
    (h := fun w => h ((chartAt ℂ y).symm w)) (z := chartAt ℂ x x) (by simpa [hxx] using hh x hx) hT
  refine (harmonicAt_congr_nhds ?_).1 h2
  filter_upwards [(chartAt ℂ x).tendsto_symm (mem_chart_source ℂ x)
    ((chartAt ℂ y).open_source.mem_nhds (hW hx))] with w hw
  rw [(chartAt ℂ y).left_inv hw]

omit [RiemannSurface S] in
/-- Constants are harmonic in charts. -/
theorem harmonicInCharts_const (c : ℝ) : HarmonicInCharts (fun _ : S => c) W :=
  fun _ _ => harmonicAt_const c

omit [RiemannSurface S] in
/-- Sums of functions harmonic in charts are harmonic in charts. -/
theorem HarmonicInCharts.add (hu : HarmonicInCharts u W) (hv : HarmonicInCharts v W) :
    HarmonicInCharts (fun x => u x + v x) W := fun x hx => (hu x hx).add (hv x hx)

omit [RiemannSurface S] in
/-- Differences of functions harmonic in charts are harmonic in charts. -/
theorem HarmonicInCharts.sub (hu : HarmonicInCharts u W) (hv : HarmonicInCharts v W) :
    HarmonicInCharts (fun x => u x - v x) W := fun x hx => (hu x hx).sub (hv x hx)

omit [RiemannSurface S] in
/-- Multiples of functions harmonic in charts are harmonic in charts. -/
theorem HarmonicInCharts.const_mul (hu : HarmonicInCharts u W) (c : ℝ) :
    HarmonicInCharts (fun x => c * u x) W := fun x hx => by
  simpa [Pi.smul_def] using (hu x hx).const_smul (c := c)

omit [RiemannSurface S] in
/-- A function harmonic in charts is continuous at each point where it is harmonic. -/
theorem HarmonicInCharts.continuousAt (hh : HarmonicInCharts h W) (hx : x ∈ W) :
    ContinuousAt h x := by
  have h1 : ContinuousAt (fun w => h ((chartAt ℂ x).symm w)) (chartAt ℂ x x) :=
    (hh x hx).1.continuousAt
  refine (h1.comp ((chartAt ℂ x).continuousAt (mem_chart_source ℂ x))).congr ?_
  filter_upwards [(chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x)] with y hy
  simp [(chartAt ℂ x).left_inv hy]

omit [RiemannSurface S] in
/-- **Strong maximum principle**: a function harmonic in charts is constant near a local
maximum. -/
theorem HarmonicInCharts.eventuallyEq_of_isLocalMax (hh : HarmonicInCharts h W) (hx : x ∈ W)
    (hmax : IsLocalMax h x) : h =ᶠ[𝓝 x] fun _ => h x := by
  have hxx := (chartAt ℂ x).left_inv (mem_chart_source ℂ x)
  have h1 := (chartAt ℂ x).tendsto_symm (mem_chart_source ℂ x)
  have h2 : IsLocalMax (fun w => h ((chartAt ℂ x).symm w)) (chartAt ℂ x x) := by
    filter_upwards [h1.eventually hmax] with w hw
    rwa [hxx]
  have h3 := harmonicAt_eventuallyEq_of_isLocalMax (hh x hx) h2
  filter_upwards [((chartAt ℂ x).continuousAt (mem_chart_source ℂ x)).eventually h3,
    (chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x)] with y hy hys
  simpa [(chartAt ℂ x).left_inv hys, hxx] using hy

/-- Bookkeeping for this folder: on the open set `O` the continuous function `v` lies below every
function harmonic in charts on a relatively compact domain in `O` that bounds it on the
boundary. -/
def BelowHarmonic (O : Set S) (v : S → ℝ) : Prop :=
  ContinuousOn v O ∧ ∀ (V : Set S) (h : S → ℝ), IsOpen V → IsCompact (closure V) →
    closure V ⊆ O → ContinuousOn h (closure V) → HarmonicInCharts h V →
      (∀ x ∈ frontier V, v x ≤ h x) → ∀ x ∈ V, v x ≤ h x

omit [RiemannSurface S] in
/-- A closed disk in a chart around a point of an open set, inside the set. -/
theorem exists_closedBall_subset {O : Set S} (hO : IsOpen O) (hx : x ∈ O) :
    ∃ R > 0, closedBall (chartAt ℂ x x) R ⊆ (chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹' O := by
  obtain ⟨R, hR, hsub⟩ := nhds_basis_closedBall.mem_iff.1
    (((chartAt ℂ x).isOpen_inter_preimage_symm hO).mem_nhds
      (⟨mem_chart_target ℂ x, by simpa [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)] using hx⟩))
  exact ⟨R, hR, hsub⟩

/-- The image of a disk of a chart is open, its closure is the image of the closed disk and its
boundary lies in the image of the circle. -/
theorem chartDisk {y : S} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hsub : closedBall c R ⊆ (chartAt ℂ y).target) :
    IsOpen ((chartAt ℂ y).symm '' ball c R) ∧
      closure ((chartAt ℂ y).symm '' ball c R) = (chartAt ℂ y).symm '' closedBall c R ∧
      IsCompact ((chartAt ℂ y).symm '' closedBall c R) ∧
      frontier ((chartAt ℂ y).symm '' ball c R) ⊆ (chartAt ℂ y).symm '' sphere c R := by
  have ho : IsOpen ((chartAt ℂ y).symm '' ball c R) :=
    (chartAt ℂ y).isOpen_image_symm_of_subset_target isOpen_ball
      (ball_subset_closedBall.trans hsub)
  have hc : IsCompact ((chartAt ℂ y).symm '' closedBall c R) :=
    (isCompact_closedBall c R).image_of_continuousOn
      ((chartAt ℂ y).continuousOn_symm.mono hsub)
  have hcl : closure ((chartAt ℂ y).symm '' ball c R) = (chartAt ℂ y).symm '' closedBall c R := by
    refine (closure_minimal (image_mono ball_subset_closedBall) hc.isClosed).antisymm ?_
    have := ((chartAt ℂ y).continuousOn_symm.mono hsub)
    rw [← closure_ball c hR.ne'] at this ⊢
    exact this.image_closure
  refine ⟨ho, hcl, hc, ?_⟩
  rw [frontier, hcl, ho.interior_eq]
  rintro _ ⟨⟨z, hz, rfl⟩, hzn⟩
  refine ⟨z, ?_, rfl⟩
  rcases eq_or_lt_of_le (mem_closedBall.1 hz) with h | h
  · exact h
  · exact absurd ⟨z, h, rfl⟩ hzn

/-- The Dirichlet problem on a disk of a chart. -/
theorem exists_harmonicInCharts_chartDisk {y : S} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hsub : closedBall c R ⊆ (chartAt ℂ y).target) {v : S → ℝ}
    (hv : ContinuousOn v ((chartAt ℂ y).symm '' sphere c R)) :
    ∃ h : S → ℝ, ContinuousOn h ((chartAt ℂ y).symm '' closedBall c R) ∧
      HarmonicInCharts h ((chartAt ℂ y).symm '' ball c R) ∧
      EqOn h v ((chartAt ℂ y).symm '' sphere c R) := by
  obtain ⟨k, hkc, hkh, hke⟩ := exists_harmonicOnNhd_eqOn_sphere (c := c) hR
    (g := fun z => v ((chartAt ℂ y).symm z))
    (hv.comp ((chartAt ℂ y).continuousOn_symm.mono (sphere_subset_closedBall.trans hsub))
      (mapsTo_image _ _))
  have hmem : ∀ {s : Set ℂ}, s ⊆ closedBall c R →
      (chartAt ℂ y).symm '' s ⊆ (chartAt ℂ y).source := fun hs => by
    rintro _ ⟨z, hz, rfl⟩; exact (chartAt ℂ y).map_target (hsub (hs hz))
  refine ⟨fun x => k (chartAt ℂ y x), ?_, ?_, ?_⟩
  · refine hkc.comp ((chartAt ℂ y).continuousOn.mono (hmem subset_rfl)) ?_
    rintro _ ⟨z, hz, rfl⟩; rwa [(chartAt ℂ y).right_inv (hsub hz)]
  · refine HarmonicInCharts.of_chart (y := y) (hmem ball_subset_closedBall) ?_
    rintro _ ⟨z, hz, rfl⟩
    rw [(chartAt ℂ y).right_inv (hsub (ball_subset_closedBall hz))]
    refine (harmonicAt_congr_nhds ?_).1 (hkh z hz)
    filter_upwards [(chartAt ℂ y).open_target.mem_nhds (hsub (ball_subset_closedBall hz))] with w hw
    rw [(chartAt ℂ y).right_inv hw]
  · rintro _ ⟨z, hz, rfl⟩
    simp only [(chartAt ℂ y).right_inv (hsub (sphere_subset_closedBall hz))]
    exact hke hz

/-- A function below harmonic functions that touches a harmonic function from below agrees with
it nearby. -/
theorem BelowHarmonic.eventuallyEq_of_le {O : Set S} (hv : BelowHarmonic O v) (hO : IsOpen O)
    (hx : x ∈ O) (hu : ∀ᶠ y in 𝓝 x, HarmonicInCharts u {y}) (hle : ∀ᶠ y in 𝓝 x, v y ≤ u y)
    (heq : v x = u x) : v =ᶠ[𝓝 x] u := by
  obtain ⟨N, hN, hNo, hxN⟩ := _root_.eventually_nhds_iff.1 (hu.and hle)
  have huN : HarmonicInCharts u N := fun y hy => (hN y hy).1 y rfl
  obtain ⟨R, hR, hsub⟩ := exists_closedBall_subset (hO.inter hNo) ⟨hx, hxN⟩
  set φ := chartAt ℂ x with hφ
  have hxx : φ.symm (φ x) = x := φ.left_inv (mem_chart_source ℂ x)
  have key : ∀ r ∈ Ioo 0 R, ∀ z ∈ sphere (φ x) r, v (φ.symm z) = u (φ.symm z) := by
    intro r hr z hz
    have hsub' : closedBall (φ x) r ⊆ φ.target ∩ φ.symm ⁻¹' (O ∩ N) :=
      (closedBall_subset_closedBall hr.2.le).trans hsub
    have hO' : φ.symm '' closedBall (φ x) r ⊆ O ∩ N := by
      rintro _ ⟨w, hw, rfl⟩; exact (hsub' hw).2
    obtain ⟨ho, hcl, hcpt, hfr⟩ := chartDisk hr.1 (fun w hw => (hsub' hw).1)
    obtain ⟨k, hkc, hkh, hke⟩ := exists_harmonicInCharts_chartDisk hr.1
      (fun w hw => (hsub' hw).1)
      (hv.1.mono ((image_mono sphere_subset_closedBall).trans fun _ hw => (hO' hw).1))
    set D := φ.symm '' ball (φ x) r with hD
    have hxD : x ∈ D := ⟨φ x, mem_ball_self hr.1, hxx⟩
    have hvk : ∀ y ∈ D, v y ≤ k y :=
      hv.2 D k ho (hcl ▸ hcpt) (hcl ▸ fun w hw => (hO' hw).1) (hcl ▸ hkc) hkh
        fun w hw => (hke (hfr hw)).ge
    have huc : ContinuousOn u (φ.symm '' closedBall (φ x) r) := fun w hw =>
      (huN.continuousAt (hO' hw).2).continuousWithinAt
    have hd : HarmonicInCharts (fun y => k y - u y) D :=
      hkh.sub (huN.mono fun w hw => (hO' (image_mono ball_subset_closedBall hw)).2)
    have hdc : ContinuousOn (fun y => k y - u y) (φ.symm '' closedBall (φ x) r) := hkc.sub huc
    have hbd : ∀ y ∈ φ.symm '' sphere (φ x) r, k y - u y ≤ 0 := fun y hy => by
      have := (hN y (hO' (image_mono sphere_subset_closedBall hy)).2).2
      rw [hke hy]; linarith
    have hd' : ∀ w ∈ ball (φ x) r, HarmonicAt (fun w => k (φ.symm w) - u (φ.symm w)) w :=
      fun w hw => hd.harmonicAt x (hsub' (ball_subset_closedBall hw)).1 ⟨w, hw, rfl⟩
    have hdc' : ContinuousOn (fun w => k (φ.symm w) - u (φ.symm w)) (closedBall (φ x) r) :=
      hdc.comp (φ.continuousOn_symm.mono fun w hw => (hsub' hw).1) (mapsTo_image _ _)
    obtain ⟨m, hm, hmax⟩ := (isCompact_closedBall (φ x) r).exists_isMaxOn
      ⟨φ x, mem_closedBall_self hr.1.le⟩ hdc'
    have h0 : 0 ≤ k (φ.symm (φ x)) - u (φ.symm (φ x)) := by
      have := hvk x hxD; rw [hxx]; linarith
    have hxball := hmax (mem_closedBall_self hr.1.le)
    -- the difference is constant on the disk, hence zero on the circle
    obtain ⟨q, hq, hqmax⟩ : ∃ q ∈ ball (φ x) r,
        IsMaxOn (fun w => k (φ.symm w) - u (φ.symm w)) (closedBall (φ x) r) q := by
      rcases eq_or_lt_of_le (mem_closedBall.1 hm) with h | h
      · refine ⟨φ x, mem_ball_self hr.1, fun w hw => ?_⟩
        have := hbd _ ⟨m, h, rfl⟩
        have h' : k (φ.symm w) - u (φ.symm w) ≤ k (φ.symm m) - u (φ.symm m) := hmax hw
        show k (φ.symm w) - u (φ.symm w) ≤ k (φ.symm (φ x)) - u (φ.symm (φ x))
        linarith
      · exact ⟨m, h, hmax⟩
    have hA : EqOn (fun w => k (φ.symm w) - u (φ.symm w))
        (fun _ => k (φ.symm q) - u (φ.symm q)) (closedBall (φ x) r) := by
      set d := fun w => k (φ.symm w) - u (φ.symm w)
      have hAo : IsOpen {w ∈ ball (φ x) r | d w = d q} := by
        refine isOpen_iff_mem_nhds.2 fun w hw => ?_
        have hloc : IsLocalMax d w := by
          filter_upwards [isOpen_ball.mem_nhds hw.1] with w' hw'
          rw [hw.2]; exact hqmax (ball_subset_closedBall hw')
        filter_upwards [harmonicAt_eventuallyEq_of_isLocalMax (hd' w hw.1) hloc,
          isOpen_ball.mem_nhds hw.1] with w' h1 h2
        exact ⟨h2, h1.trans hw.2⟩
      have hBo : IsOpen {w ∈ ball (φ x) r | d w ≠ d q} :=
        (hdc'.mono ball_subset_closedBall).isOpen_inter_preimage isOpen_ball isOpen_compl_singleton
      have hall : ∀ w ∈ ball (φ x) r, d w = d q := by
        intro w hw
        by_contra hne
        obtain ⟨w', hw', hw'A, hw'B⟩ := (convex_ball (φ x) r).isPreconnected _ _ hAo hBo
          (fun w' hw' => (em (d w' = d q)).imp (fun h => ⟨hw', h⟩) (fun h => ⟨hw', h⟩))
          ⟨q, hq, hq, rfl⟩ ⟨w, hw, hw, hne⟩
        exact hw'B.2 hw'A.2
      have := closure_ball (φ x) hr.1.ne'
      intro w hw
      exact EqOn.of_subset_closure (s := ball (φ x) r) hall hdc' continuousOn_const
        ball_subset_closedBall this.ge hw
    have e1 := hA (mem_closedBall_self hr.1.le)
    have e2 := hA (sphere_subset_closedBall hz)
    have e3 := hbd _ ⟨z, hz, rfl⟩
    have e4 := hke ⟨z, hz, rfl⟩
    simp only at e1 e2
    linarith
  filter_upwards [(φ.continuousAt (mem_chart_source ℂ x)).preimage_mem_nhds
    (ball_mem_nhds (φ x) hR), φ.open_source.mem_nhds (mem_chart_source ℂ x)] with y hy hys
  rcases eq_or_ne y x with rfl | hne
  · exact heq
  · have hne' : φ y ≠ φ x := fun h => hne (φ.injOn hys (mem_chart_source ℂ x) h)
    have := key (dist (φ y) (φ x)) ⟨dist_pos.2 hne', hy⟩ (φ y) rfl
    rwa [φ.left_inv hys] at this

/-- Bookkeeping for this folder: near every point of `V` some harmonic function lies on one side
of `B` and touches it; this one is the side above. -/
def SupportedAbove (V : Set S) (B : S → ℝ) : Prop :=
  ∀ x ∈ V, ∃ u : S → ℝ, (∀ᶠ y in 𝓝 x, HarmonicInCharts u {y}) ∧ (∀ᶠ y in 𝓝 x, B y ≤ u y) ∧
    B x = u x

variable [PreconnectedSpace S]

omit [ChartedSpace ℂ S] [RiemannSurface S] in
/-- A continuous function on the closure of a relatively compact domain which is non-positive on
the boundary, and constant near each of its local maxima in the domain, is non-positive. -/
theorem nonpos_of_eventuallyEq_of_isLocalMax {V : Set S} {f : S → ℝ} (hV : IsOpen V)
    (hVc : IsCompact (closure V)) (hne : closure V ≠ univ) (hf : ContinuousOn f (closure V))
    (hfr : ∀ y ∈ frontier V, f y ≤ 0)
    (hloc : ∀ z ∈ V, IsLocalMax f z → f =ᶠ[𝓝 z] fun _ => f z) : ∀ y ∈ V, f y ≤ 0 := by
  intro y hy
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨m, hm, hmax⟩ := hVc.exists_isMaxOn ⟨y, subset_closure hy⟩ hf
  have hpos : 0 < f m := hlt.trans_le (hmax (subset_closure hy))
  set A := closure V ∩ f ⁻¹' {f m}
  have hAc : IsClosed A := hf.preimage_isClosed_of_isClosed isClosed_closure isClosed_singleton
  have hAV : A ⊆ V := by
    rintro z ⟨hz, hzM⟩
    by_contra hzV
    have := hfr z (by rw [frontier, hV.interior_eq]; exact ⟨hz, hzV⟩)
    simp only [mem_preimage, mem_singleton_iff] at hzM
    linarith
  have hAo : IsOpen A := by
    refine isOpen_iff_mem_nhds.2 fun z hz => ?_
    have hzM : f z = f m := hz.2
    have h : IsLocalMax f z := by
      filter_upwards [hV.mem_nhds (hAV hz)] with w hw
      rw [hzM]; exact hmax (subset_closure hw)
    filter_upwards [hloc z (hAV hz) h, hV.mem_nhds (hAV hz)] with w h1 h2
    exact ⟨subset_closure h2, h1.trans hzM⟩
  have hAu : A = univ := IsClopen.eq_univ ⟨hAc, hAo⟩ ⟨m, hm, rfl⟩
  exact hne (univ_subset_iff.1 (hAu ▸ inter_subset_left))

omit [RiemannSurface S] in
/-- **Maximum principle**: a function harmonic in charts on a relatively compact domain and
continuous on its closure is non-positive if it is so on the boundary. -/
theorem HarmonicInCharts.nonpos_of_frontier {V : Set S} {f : S → ℝ} (hf : HarmonicInCharts f V)
    (hV : IsOpen V) (hVc : IsCompact (closure V)) (hne : closure V ≠ univ)
    (hfc : ContinuousOn f (closure V)) (hfr : ∀ y ∈ frontier V, f y ≤ 0) : ∀ y ∈ V, f y ≤ 0 :=
  nonpos_of_eventuallyEq_of_isLocalMax hV hVc hne hfc hfr
    fun _ hz h => hf.eventuallyEq_of_isLocalMax hz h

/-- **Comparison**: a function below harmonic functions which is at most a function supported
from above by harmonic ones on the boundary of a relatively compact domain is at most that
function inside. -/
theorem BelowHarmonic.le_of_frontier {O V : Set S} {B : S → ℝ} (hv : BelowHarmonic O v)
    (hO : IsOpen O) (hV : IsOpen V) (hVc : IsCompact (closure V)) (hVO : closure V ⊆ O)
    (hne : closure V ≠ univ) (hB : SupportedAbove V B) (hBc : ContinuousOn B (closure V))
    (hfr : ∀ y ∈ frontier V, v y ≤ B y) : ∀ y ∈ V, v y ≤ B y := by
  refine fun y hy => sub_nonpos.1 (nonpos_of_eventuallyEq_of_isLocalMax hV hVc hne
    (f := fun z => v z - B z) ((hv.1.mono hVO).sub hBc) (fun z hz => sub_nonpos.2 (hfr z hz))
    (fun z hz hloc => ?_) y hy)
  obtain ⟨u, huh, huB, hue⟩ := hB z hz
  have hu' : ∀ᶠ w in 𝓝 z, HarmonicInCharts (fun w => u w + (v z - B z)) {w} :=
    huh.mono fun w hw => hw.add (harmonicInCharts_const _)
  have hle : ∀ᶠ w in 𝓝 z, v w ≤ u w + (v z - B z) := by
    filter_upwards [huB, hloc] with w h1 h2
    linarith
  filter_upwards [hv.eventuallyEq_of_le hO (hVO (subset_closure hz)) hu' hle (by linarith),
    huB, hloc] with w h1 h2 h3
  linarith

omit [RiemannSurface S] in
/-- A function supported from below by harmonic functions lies below harmonic functions. -/
theorem belowHarmonic_of_supported {O : Set S} (hne : O ≠ univ) (hc : ContinuousOn v O)
    (hs : SupportedAbove O fun y => -v y) : BelowHarmonic O v := by
  refine ⟨hc, fun V h hV hVc hVO hhc hh hfr y hy => ?_⟩
  refine sub_nonpos.1 (nonpos_of_eventuallyEq_of_isLocalMax hV hVc
    (fun e => hne (univ_subset_iff.1 (e ▸ hVO)))
    (f := fun z => v z - h z) ((hc.mono hVO).sub hhc) (fun z hz => sub_nonpos.2 (hfr z hz))
    (fun z hz hloc => ?_) y hy)
  obtain ⟨u, huh, huB, hue⟩ := hs z (hVO (subset_closure hz))
  obtain ⟨N, hN, hNo, hzN⟩ := _root_.eventually_nhds_iff.1 huh
  have hk : HarmonicInCharts (fun w => (-1) * u w - h w) (N ∩ V) :=
    (HarmonicInCharts.const_mul (fun w hw => hN w hw.1 w rfl) (-1)).sub
      (hh.mono inter_subset_right)
  have hloc' : IsLocalMax (fun w => (-1) * u w - h w) z := by
    filter_upwards [huB, hloc] with w h1 h2
    linarith
  filter_upwards [hk.eventuallyEq_of_isLocalMax ⟨hzN, hz⟩ hloc', huB, hloc] with w h1 h2 h3
  linarith

end FloerAnalysis
