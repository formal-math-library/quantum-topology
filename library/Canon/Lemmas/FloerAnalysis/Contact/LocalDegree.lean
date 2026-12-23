/-
The local degree of an injective map of the plane into a Riemann surface.
-/
import Canon.Lemmas.HeegaardFloer.Degree
import Canon.Lemmas.HeegaardFloer.MultiplicityUnique
import Canon.Lemmas.Topology.InvarianceOfDomainPlane
import Canon.Geometry.Manifold.RiemannSurface
import Mathlib.Geometry.Manifold.MFDeriv.Tangent

/-!
# The local degree of an injective map into a Riemann surface

An injective continuous map `G` of an open set of the plane into a Riemann surface winds, along a
small circle round a point `a` and read in the chart at `G a`, a number of times that does not
depend on the radius.  This number, the local degree, is the same at all points of a connected
open set, and a map which differs from a differentiable one of positive determinant by a change
of parameter has the winding of the change of parameter as its degree.

## Main definitions

* `FloerAnalysis.Contact.HasLocalDegree G a n`: the local degree of `G` at `a` is `n`.

## Main results

* `FloerAnalysis.Contact.exists_hasLocalDegree`, `FloerAnalysis.Contact.HasLocalDegree.unique`.
* `FloerAnalysis.Contact.hasLocalDegree_eq_of_isPreconnected`: constancy on connected open sets.
* `FloerAnalysis.Contact.hasLocalDegree_of_eq_comp`: the degree of a composite.
-/

open Set Filter Metric Complex HeegaardFloer HeegaardFloer.ModelDisk
open scoped Manifold Topology ComplexConjugate

noncomputable section

namespace FloerAnalysis.Contact

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The map `G` has *local degree* `n` at `a`: read in the chart at `G a`, it winds `n` times
round `G a` along every small circle about `a`. -/
def HasLocalDegree (G : ℂ → S) (a : ℂ) (n : ℤ) : Prop :=
  ∀ᶠ r : ℝ in 𝓝[>] 0,
    HasWinding (fun z => chartAt ℂ (G a) (G (a + r * z)) - chartAt ℂ (G a) (G a)) n

/-- A map has at most one local degree at a point. -/
theorem HasLocalDegree.unique {G : ℂ → S} {a : ℂ} {n m : ℤ} (hn : HasLocalDegree G a n)
    (hm : HasLocalDegree G a m) : n = m := by
  obtain ⟨r, hr, hr'⟩ := (Filter.Eventually.and hn hm).exists
  exact hr.unique hr'

/-- The local degree only depends on the map near the point. -/
theorem HasLocalDegree.congr {G H : ℂ → S} {a : ℂ} {n : ℤ} (hn : HasLocalDegree G a n)
    (h : G =ᶠ[𝓝 a] H) : HasLocalDegree H a n := by
  obtain ⟨R, hR, hGH⟩ := Metric.mem_nhds_iff.1 h
  filter_upwards [hn, Ioo_mem_nhdsGT hR] with r hr hrR
  refine hr.congr fun z hz => ?_
  have h1 : G (a + r * z) = H (a + r * z) := hGH (by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, hz, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hrR.1]
    exact hrR.2)
  rw [h.self_of_nhds, h1]

/-- The windings along two circles are equal when the segment of circles between them stays in
an open set on which the map is injective. -/
theorem hasWinding_of_segment {f : ℂ → ℂ} {U : Set ℂ} (hf : ContinuousOn f U) (hi : InjOn f U)
    {a b : ℂ} {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (hU : ∀ s ∈ Icc (0 : ℝ) 1,
      closedBall ((1 - s : ℝ) * a + (s : ℝ) * b) ((1 - s) * r + s * r') ⊆ U) {n : ℤ}
    (h : HasWinding (fun z => f (a + r * z) - f a) n) :
    HasWinding (fun z => f (b + r' * z) - f b) n := by
  set c : ℝ → ℂ := fun s => (1 - s : ℝ) * a + (s : ℝ) * b with hc
  set ρ : ℝ → ℝ := fun s => (1 - s) * r + s * r' with hρ
  have hρ0 : ∀ s ∈ Icc (0 : ℝ) 1, 0 < ρ s := fun s hs => by
    simp only [hρ]
    rcases hs.1.eq_or_lt with rfl | hs0
    · simpa using hr
    · nlinarith [mul_pos hs0 hr', hs.2]
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z : ℂ, ‖z‖ ≤ 1 → c s + ρ s * z ∈ U := fun s hs z hz =>
    hU s hs (by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (hρ0 s hs)]
      exact mul_le_of_le_one_right (hρ0 s hs).le hz)
  have hcent : ∀ s ∈ Icc (0 : ℝ) 1, c s ∈ U := fun s hs => by
    simpa using hmem s hs 0 (by simp)
  have hcc : Continuous c := by
    simp only [hc]
    fun_prop
  have hρc : Continuous ρ := by
    simp only [hρ]
    fun_prop
  have key := MultiplicityUnique.hasWinding_of_homotopy
    (F := fun s z => f (c s + ρ s * z) - f (c s)) (n := n) ?_ ?_ ?_
  · simpa [hc, hρ] using key
  · refine ContinuousOn.sub (hf.comp (f := fun p : ℝ × ℂ => c p.1 + ρ p.1 * p.2) ?_ ?_)
      (hf.comp (f := fun p : ℝ × ℂ => c p.1) (hcc.comp continuous_fst).continuousOn ?_)
    · exact ((hcc.comp continuous_fst).add
        ((continuous_ofReal.comp (hρc.comp continuous_fst)).mul continuous_snd)).continuousOn
    · exact fun p hp => hmem p.1 hp.1 p.2 (mem_sphere_zero_iff_norm.1 hp.2).le
    · exact fun p hp => hcent p.1 hp.1
  · intro s hs z hz heq
    have h1 := hi (hmem s hs z hz.le) (hcent s hs) (sub_eq_zero.1 heq)
    rw [add_eq_left, mul_eq_zero, Complex.ofReal_eq_zero] at h1
    rcases h1 with h1 | h1
    · exact (hρ0 s hs).ne' h1
    · simp [h1] at hz
  · simpa [hc, hρ] using h

/-- A map that vanishes at `0` and has a derivative of positive determinant there does not change
the winding of a small function. -/
theorem eventually_hasWinding_comp {T : ℂ → ℂ} {L : ℂ →L[ℝ] ℂ} (hT : HasFDerivAt T L 0)
    (hT0 : T 0 = 0) (hdet : 0 < L.det) {g : ℝ → ℂ → ℂ} {n : ℤ}
    (hg : ∀ᶠ r : ℝ in 𝓝[>] 0, ContinuousOn (g r) (sphere 0 1) ∧ HasWinding (g r) n)
    (hTg : ∀ᶠ r : ℝ in 𝓝[>] 0, ContinuousOn (fun z => T (g r z)) (sphere 0 1))
    (hlim : ∀ ε > (0 : ℝ), ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ z : ℂ, ‖z‖ = 1 → ‖g r z‖ < ε) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, HasWinding (fun z => T (g r z)) n := by
  set α := clmHol L with hα
  set β := clmAnti L with hβ
  have hαβ : ‖β‖ < ‖α‖ := by
    have h := clm_det L
    rw [normSq_eq_norm_sq, normSq_eq_norm_sq] at h
    nlinarith [norm_nonneg α, norm_nonneg β]
  have hα0 : α ≠ 0 := fun h => by
    rw [h, norm_zero] at hαβ
    exact absurd hαβ (norm_nonneg β).not_gt
  have hδ : 0 < (‖α‖ - ‖β‖) / 2 := half_pos (sub_pos.2 hαβ)
  obtain ⟨ε, hε, hsmall⟩ := Metric.eventually_nhds_iff.1
    (hT.isLittleO.def hδ)
  filter_upwards [hg, hTg, hlim ε hε] with r hr hr' hrs
  have hconst : HasWinding (fun z => α * g r z) n := by
    simpa using (hasWinding_const hα0).mul hr.2
  refine MultiplicityUnique.hasWinding_of_re_div_pos hconst (continuousOn_const.mul hr.1) hr'
    fun z hz => ?_
  have hw : g r z ≠ 0 := hr.2.ne_zero hz
  set w := g r z
  have herr := hsmall (show dist w 0 < ε by simpa using hrs z hz)
  simp only [sub_zero, hT0] at herr
  have h1 : ‖T w - α * w‖ < ‖α * w‖ := by
    rw [show T w - α * w = (T w - L w) + β * conj w by rw [clm_apply L w]; ring]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_mul, norm_mul, RCLike.norm_conj]
    nlinarith [norm_pos_iff.2 hw]
  have h2 : ‖T w / (α * w) - 1‖ < 1 := by
    rw [div_sub_one (mul_ne_zero hα0 hw), norm_div,
      div_lt_one (norm_pos_iff.2 (mul_ne_zero hα0 hw))]
    exact h1
  have h3 := (abs_re_le_norm (T w / (α * w) - 1)).trans_lt h2
  rw [sub_re, one_re] at h3
  linarith [(abs_lt.1 h3).1]

variable [RiemannSurface S]

/-- A change of charts of a Riemann surface has a real derivative of positive determinant. -/
theorem exists_hasFDerivAt_chartChange {p q : S} (hp : p ∈ (chartAt ℂ q).source) :
    ∃ L : ℂ →L[ℝ] ℂ, 0 < L.det ∧
      HasFDerivAt (fun w => chartAt ℂ p ((chartAt ℂ q).symm w)) L (chartAt ℂ q p) := by
  have hd := hasFDerivWithinAt_tangentCoordChange (I := 𝓘(ℂ)) (x := q) (y := p) (z := p)
    ⟨by simpa only [extChartAt_source] using hp, mem_extChartAt_source p⟩
  simp only [mfld_simps, hasFDerivWithinAt_univ] at hd
  set A : ℂ →L[ℂ] ℂ := tangentCoordChange 𝓘(ℂ) q p p with hA
  refine ⟨A.restrictScalars ℝ, ?_, hd.restrictScalars ℝ⟩
  have hlin : ∀ w : ℂ, A w = w * A 1 := fun w => by
    conv_lhs => rw [show w = w • (1 : ℂ) by rw [smul_eq_mul, mul_one]]
    rw [map_smul, smul_eq_mul]
  have hne : A 1 ≠ 0 := by
    intro h0
    have h1 := tangentCoordChange_comp (I := 𝓘(ℂ)) (w := p) (x := q) (y := p) (z := p)
      (v := (1 : ℂ)) (by
        simp only [extChartAt_source]
        exact ⟨⟨mem_chart_source ℂ _, hp⟩, mem_chart_source ℂ _⟩)
    rw [tangentCoordChange_self (mem_extChartAt_source p)] at h1
    have h2 : A (tangentCoordChange 𝓘(ℂ) p q p (1 : ℂ)) = (1 : ℂ) := h1
    rw [hlin, h0, mul_zero] at h2
    exact zero_ne_one h2
  have hanti : clmAnti (A.restrictScalars ℝ) = 0 := by
    simp only [clmAnti, ContinuousLinearMap.coe_restrictScalars']
    rw [hlin I, ← mul_assoc, I_mul_I]
    ring
  have hhol : clmHol (A.restrictScalars ℝ) = A 1 := by
    simp only [clmHol, ContinuousLinearMap.coe_restrictScalars']
    rw [hlin I, ← mul_assoc, I_mul_I]
    ring
  rw [clm_det, hanti, hhol, map_zero, sub_zero]
  exact normSq_pos.2 hne

omit [RiemannSurface S] in
/-- An injective continuous map of an open set of the plane into a surface has an open image. -/
theorem isOpen_image_plane {G : ℂ → S} {U : Set ℂ} (hU : IsOpen U) (hc : ContinuousOn G U)
    (hi : InjOn G U) : IsOpen (G '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨a, ha, rfl⟩
  set φ := chartAt ℂ (G a) with hφ
  set V := U ∩ G ⁻¹' φ.source with hV
  have hVo : IsOpen V := hc.isOpen_inter_preimage hU φ.open_source
  have hVc : ContinuousOn (φ ∘ G) V :=
    φ.continuousOn.comp (hc.mono inter_subset_left) fun z hz => hz.2
  have hVi : InjOn (φ ∘ G) V := fun z hz w hw h =>
    hi hz.1 hw.1 (φ.injOn hz.2 hw.2 h)
  have hopen := Complex.isOpen_image_of_continuousOn_of_injOn hVo hVc hVi
  have h2 : IsOpen (φ.symm '' ((φ ∘ G) '' V)) :=
    φ.isOpen_image_symm_of_subset_target hopen (by
      rintro _ ⟨z, hz, rfl⟩
      exact φ.map_source hz.2)
  refine mem_of_superset (h2.mem_nhds ⟨φ (G a), ⟨a, ⟨ha, mem_chart_source ℂ _⟩, rfl⟩,
    φ.left_inv (mem_chart_source ℂ _)⟩) ?_
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  exact ⟨z, hz.1, (φ.left_inv hz.2).symm⟩

omit [RiemannSurface S] [ChartedSpace ℂ S] in
/-- An injective continuous map has a winding along all small circles, the same for all. -/
theorem exists_hasWinding_chart {G : ℂ → S} {a : ℂ} {R : ℝ} (hR : 0 < R)
    (hc : ContinuousOn G (ball a R)) (hi : InjOn G (ball a R))
    {φ : OpenPartialHomeomorph S ℂ} (hsrc : MapsTo G (ball a R) φ.source) :
    ∃ n, ∀ r ∈ Ioo (0 : ℝ) R, HasWinding (fun z => φ (G (a + r * z)) - φ (G a)) n := by
  have hfc : ContinuousOn (fun z => φ (G z)) (ball a R) := φ.continuousOn.comp hc hsrc
  have hfi : InjOn (fun z => φ (G z)) (ball a R) := fun z hz w hw h =>
    hi hz hw (φ.injOn (hsrc hz) (hsrc hw) h)
  have hmem : ∀ {r : ℝ}, r ∈ Ioo (0 : ℝ) R → ∀ z : ℂ, ‖z‖ = 1 → a + r * z ∈ ball a R := by
    intro r hr z hz
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, hz, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr.1]
    exact hr.2
  have h0 : R / 2 ∈ Ioo (0 : ℝ) R := ⟨half_pos hR, half_lt_self hR⟩
  obtain ⟨n, hn⟩ := exists_hasWinding (g := fun z => φ (G (a + (R / 2 : ℝ) * z)) - φ (G a))
    ((hfc.comp (f := fun z => a + ((R / 2 : ℝ) : ℂ) * z) (by fun_prop)
      fun z hz => hmem h0 z (mem_sphere_zero_iff_norm.1 hz)).sub continuousOn_const)
    fun z hz he => by
      have := hfi (hmem h0 z hz) (mem_ball_self hR) (sub_eq_zero.1 he)
      rw [add_eq_left, mul_eq_zero, Complex.ofReal_eq_zero] at this
      rcases this with h | h
      · exact h0.1.ne' h
      · simp [h] at hz
  refine ⟨n, fun r hr => hasWinding_of_segment hfc hfi h0.1 hr.1 (fun s hs => ?_) hn⟩
  have e : ((1 - s : ℝ) : ℂ) * a + (s : ℝ) * a = a := by push_cast; ring
  rw [e]
  refine closedBall_subset_ball ?_
  rcases hs.1.eq_or_lt with rfl | hs0
  · linarith [h0.2]
  · nlinarith [mul_lt_mul_of_pos_left hr.2 hs0, h0.2, hs.2]

omit [RiemannSurface S] in
/-- An injective continuous map has a local degree. -/
theorem exists_hasLocalDegree {G : ℂ → S} {U : Set ℂ} (hU : IsOpen U) (hc : ContinuousOn G U)
    (hi : InjOn G U) {a : ℂ} (ha : a ∈ U) : ∃ n, HasLocalDegree G a n := by
  obtain ⟨R, hR, hsub⟩ := Metric.isOpen_iff.1
    (hc.isOpen_inter_preimage hU (chartAt ℂ (G a)).open_source) a ⟨ha, mem_chart_source ℂ _⟩
  obtain ⟨n, hn⟩ := exists_hasWinding_chart hR (hc.mono fun z hz => (hsub hz).1)
    (hi.mono fun z hz => (hsub hz).1) (φ := chartAt ℂ (G a)) fun z hz => (hsub hz).2
  exact ⟨n, mem_of_superset (Ioo_mem_nhdsGT hR) hn⟩

omit [RiemannSurface S] in
/-- The circles of small radius about a point shrink to it under a continuous map. -/
theorem eventually_norm_sub_lt {f : ℂ → ℂ} {a : ℂ} (hf : ContinuousAt f a) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ z : ℂ, ‖z‖ = 1 → ‖f (a + r * z) - f a‖ < ε := by
  obtain ⟨δ, hδ, hδf⟩ := Metric.continuousAt_iff.1 hf ε hε
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr z hz
  have h := hδf (x := a + r * z) (by
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul, hz, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr.1]
    exact hr.2)
  rwa [dist_eq_norm] at h

/-- The winding in any chart of the surface is the local degree. -/
theorem hasLocalDegree_of_chartAt {G : ℂ → S} {a : ℂ} {q : S}
    (hq : G a ∈ (chartAt ℂ q).source) (hc : ∀ᶠ z in 𝓝 a, ContinuousAt G z) {n : ℤ}
    (h : ∀ᶠ r : ℝ in 𝓝[>] 0,
      HasWinding (fun z => chartAt ℂ q (G (a + r * z)) - chartAt ℂ q (G a)) n) :
    HasLocalDegree G a n := by
  set ψ := chartAt ℂ q with hψ
  set φ := chartAt ℂ (G a) with hφ
  obtain ⟨L, hL, hd⟩ := exists_hasFDerivAt_chartChange hq
  set T : ℂ → ℂ := fun w => φ (ψ.symm (ψ (G a) + w)) - φ (G a) with hT
  have hTd : HasFDerivAt T L 0 := by
    have h1 : HasFDerivAt (fun w : ℂ => ψ (G a) + w) (ContinuousLinearMap.id ℝ ℂ) 0 :=
      (hasFDerivAt_id (𝕜 := ℝ) (0 : ℂ)).const_add _
    have h2 : HasFDerivAt (fun w => φ (ψ.symm w)) L (ψ (G a) + 0) := by rwa [add_zero]
    exact (h2.comp (0 : ℂ) h1).sub_const (φ (G a))
  have hT0 : T 0 = 0 := by simp [hT, ψ.left_inv hq]
  have hev : ∀ᶠ z in 𝓝 a, ContinuousAt G z ∧ G z ∈ ψ.source ∧ G z ∈ φ.source :=
    hc.and ((hc.self_of_nhds.eventually_mem (ψ.open_source.mem_nhds hq)).and
      (hc.self_of_nhds.eventually_mem (φ.open_source.mem_nhds (mem_chart_source ℂ _))))
  obtain ⟨R, hR, hRev⟩ := Metric.eventually_nhds_iff.1 hev
  have hm : ∀ r ∈ Ioo (0 : ℝ) R, ∀ z : ℂ, ‖z‖ = 1 → dist (a + r * z) a < R := by
    intro r hr z hz
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul, hz, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr.1]
    exact hr.2
  have hcont : ∀ (θ : OpenPartialHomeomorph S ℂ),
      (∀ z, dist z a < R → G z ∈ θ.source) → ∀ r ∈ Ioo (0 : ℝ) R,
        ContinuousOn (fun z => θ (G (a + r * z)) - θ (G a)) (sphere 0 1) := by
    intro θ hθ r hr z hz
    have hz' := hm r hr z (mem_sphere_zero_iff_norm.1 hz)
    have h1 : ContinuousAt (fun z : ℂ => G (a + r * z)) z :=
      (hRev hz').1.comp (f := fun z : ℂ => a + r * z) (by fun_prop)
    exact (((θ.continuousAt (hθ _ hz')).comp (f := fun z : ℂ => G (a + r * z)) h1).sub
      continuousAt_const).continuousWithinAt
  have key := eventually_hasWinding_comp hTd hT0 hL
    (g := fun r z => ψ (G (a + r * z)) - ψ (G a)) (n := n) ?_ ?_ ?_
  · filter_upwards [key, Ioo_mem_nhdsGT hR] with r hr hrR
    refine hr.congr fun z hz => ?_
    simp only [hT, add_sub_cancel]
    rw [ψ.left_inv (hRev (hm r hrR z hz)).2.1]
  · filter_upwards [h, Ioo_mem_nhdsGT hR] with r hr hrR
    exact ⟨hcont ψ (fun z hz => (hRev hz).2.1) r hrR, hr⟩
  · filter_upwards [Ioo_mem_nhdsGT hR] with r hrR
    refine (hcont φ (fun z hz => (hRev hz).2.2) r hrR).congr fun z hz => ?_
    simp only [hT, add_sub_cancel]
    rw [ψ.left_inv (hRev (hm r hrR z (mem_sphere_zero_iff_norm.1 hz))).2.1]
  · exact fun ε hε => eventually_norm_sub_lt
      (f := fun z => ψ (G z)) ((ψ.continuousAt hq).comp hc.self_of_nhds) hε

/-- The local degree is constant on connected open sets on which the map is injective. -/
theorem hasLocalDegree_eq_of_isPreconnected {G : ℂ → S} {U : Set ℂ} (hU : IsOpen U)
    (hUc : IsPreconnected U) (hc : ContinuousOn G U) (hi : InjOn G U) {a b : ℂ} (ha : a ∈ U)
    (hb : b ∈ U) {n m : ℤ} (hn : HasLocalDegree G a n) (hm : HasLocalDegree G b m) : n = m := by
  have : PreconnectedSpace U := Subtype.preconnectedSpace hUc
  choose N hN using fun x : U => exists_hasLocalDegree hU hc hi x.2
  suffices hloc : IsLocallyConstant N by
    have h := hloc.apply_eq_of_preconnectedSpace ⟨a, ha⟩ ⟨b, hb⟩
    rwa [(hN ⟨a, ha⟩).unique hn, (hN ⟨b, hb⟩).unique hm] at h
  rw [IsLocallyConstant.iff_eventually_eq]
  rintro ⟨x, hx⟩
  set φ := chartAt ℂ (G x) with hφ
  obtain ⟨R, hR, hsub⟩ := Metric.isOpen_iff.1
    (hc.isOpen_inter_preimage hU φ.open_source) x ⟨hx, mem_chart_source ℂ _⟩
  have hsubU : ball x R ⊆ U := fun z hz => (hsub hz).1
  have hfc : ContinuousOn (fun z => φ (G z)) (ball x R) :=
    φ.continuousOn.comp (hc.mono hsubU) fun z hz => (hsub hz).2
  have hfi : InjOn (fun z => φ (G z)) (ball x R) := fun z hz w hw h =>
    hi (hsubU hz) (hsubU hw) (φ.injOn (hsub hz).2 (hsub hw).2 h)
  obtain ⟨r₀, hr₀, hr₀R⟩ := ((hN ⟨x, hx⟩).and (Ioo_mem_nhdsGT hR)).exists
  have hval : ∀ᶠ y : U in 𝓝 (⟨x, hx⟩ : U), (y : ℂ) ∈ ball x (R / 2) :=
    continuous_subtype_val.continuousAt.eventually_mem
      (isOpen_ball.mem_nhds (mem_ball_self (half_pos hR)))
  filter_upwards [hval] with ⟨y, hy⟩ hy'
  refine (hN ⟨y, hy⟩).unique (hasLocalDegree_of_chartAt (q := G x) (hsub
    (ball_subset_ball (half_le_self hR.le) hy')).2 ?_ ?_)
  · filter_upwards [hU.mem_nhds hy] with z hz
    exact hc.continuousAt (hU.mem_nhds hz)
  · filter_upwards [Ioo_mem_nhdsGT (half_pos hR)] with r hr
    refine hasWinding_of_segment hfc hfi hr₀R.1 hr.1 (fun s hs => ?_) hr₀
    refine closedBall_subset_ball' ?_
    rw [dist_eq_norm, show ((1 - s : ℝ) : ℂ) * x + (s : ℝ) * y - x = (s : ℝ) * (y - x) by
      push_cast; ring, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
    have hy2 : ‖y - x‖ < R / 2 := by rw [← dist_eq_norm]; exact hy'
    rcases hs.1.eq_or_lt with rfl | hs0
    · simpa using hr₀R.2
    · nlinarith [mul_lt_mul_of_pos_left hy2 hs0, mul_lt_mul_of_pos_left hr.2 hs0, hr₀R.2, hs.2]

omit [RiemannSurface S] in
/-- If near `a` the map `G` is `γ ∘ h`, where `γ` has, in the chart at `G a`, a derivative of
positive determinant at `0`, then the winding of `h` is the local degree of `G`. -/
theorem hasLocalDegree_of_eq_comp {G γ : ℂ → S} {h : ℂ → ℂ} {a : ℂ} {L : ℂ →L[ℝ] ℂ}
    (hd : HasFDerivAt (fun w => chartAt ℂ (G a) (γ w)) L 0) (hL : 0 < L.det) (hh0 : h a = 0)
    (hc : ∀ᶠ z in 𝓝 a, ContinuousAt G z ∧ ContinuousAt h z ∧ G z = γ (h z)) {n : ℤ}
    (hn : ∀ᶠ r : ℝ in 𝓝[>] 0, HasWinding (fun z => h (a + r * z)) n) :
    HasLocalDegree G a n := by
  set φ := chartAt ℂ (G a) with hφ
  have hev := hc.and ((hc.self_of_nhds.1.eventually_mem
    (φ.open_source.mem_nhds (mem_chart_source ℂ (G a)))))
  obtain ⟨R, hR, hRev⟩ := Metric.eventually_nhds_iff.1 hev
  have hm : ∀ r ∈ Ioo (0 : ℝ) R, ∀ z : ℂ, ‖z‖ = 1 → dist (a + r * z) a < R := by
    intro r hr z hz
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul, hz, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr.1]
    exact hr.2
  set T : ℂ → ℂ := fun w => φ (γ w) - φ (G a) with hT
  have hT0 : T 0 = 0 := by
    have h1 := hc.self_of_nhds.2.2
    rw [hh0] at h1
    simp [hT, ← h1]
  have hTG : ∀ r ∈ Ioo (0 : ℝ) R, ∀ z : ℂ, ‖z‖ = 1 →
      T (h (a + r * z)) = φ (G (a + r * z)) - φ (G a) := fun r hr z hz => by
    simp only [hT]
    rw [← (hRev (hm r hr z hz)).1.2.2]
  have key := eventually_hasWinding_comp (T := T) (hd.sub_const _) hT0 hL
    (g := fun r z => h (a + r * z)) (n := n) ?_ ?_ ?_
  · filter_upwards [key, Ioo_mem_nhdsGT hR] with r hr hrR
    exact hr.congr fun z hz => hTG r hrR z hz
  · filter_upwards [hn, Ioo_mem_nhdsGT hR] with r hr hrR
    exact ⟨fun z hz => ((hRev (hm r hrR z (mem_sphere_zero_iff_norm.1 hz))).1.2.1.comp
      (f := fun z : ℂ => a + r * z) (by fun_prop)).continuousWithinAt, hr⟩
  · filter_upwards [Ioo_mem_nhdsGT hR] with r hrR
    refine ContinuousOn.congr (f := fun z => φ (G (a + r * z)) - φ (G a)) ?_
      fun z hz => hTG r hrR z (mem_sphere_zero_iff_norm.1 hz)
    intro z hz
    have hz' := hm r hrR z (mem_sphere_zero_iff_norm.1 hz)
    have h1 : ContinuousAt (fun z : ℂ => G (a + r * z)) z :=
      (hRev hz').1.1.comp (f := fun z : ℂ => a + r * z) (by fun_prop)
    exact (((φ.continuousAt (hRev hz').2).comp (f := fun z : ℂ => G (a + r * z)) h1).sub
      continuousAt_const).continuousWithinAt
  · intro ε hε
    simpa [hh0] using eventually_norm_sub_lt hc.self_of_nhds.2.1 hε

end FloerAnalysis.Contact
