/-
Strips beside the edges of two crossing curve families.
-/
import Canon.Lemmas.FloerAnalysis.NICE.CellsEdge

/-!
# Strips beside edges

Beside an edge runs a strip off the curves: the edge itself pushed off to the left, from the
corner of the dart that runs along it to the next corner of the region.  It is built chart by
chart; within one chart in which the curve is an axis, two arcs on one side are joined convexly,
and the side of an arc does not depend on the chart.

## Main results

* `FloerAnalysis.Cells.CurvePair.exists_edgeStrip`: the strip.
-/

noncomputable section

open Set Filter Metric Topology HeegaardFloer HeegaardFloer.CurveFamily
open scoped ComplexConjugate

namespace FloerAnalysis.Cells.CurvePair

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  (P : CurvePair S d)

/-- A positive chart in which the curve `i` of the family `c` is the axis of direction `axis`, with
a convex window in which the points off the axis are the points off the curves. -/
structure AxisChart (c : Bool) (i : Fin d) where
  /-- The chart. -/
  chart : OpenPartialHomeomorph S ℂ
  /-- The direction of the axis. -/
  axis : ℂ
  /-- The angle at the origin. -/
  base : ℝ
  /-- The speed along the axis. -/
  speed : ℝ
  /-- The window. -/
  window : Set ℂ
  isPositive : IsPositive chart
  target_eq : chart.target = ball 0 1
  norm_axis : ‖axis‖ = 1
  speed_ne : speed ≠ 0
  symm_axis : ∀ s : ℝ, |s| < 1 → chart.symm ((s : ℂ) * axis) = P.path c i (base + speed * s)
  isOpen_window : IsOpen window
  convex_window : Convex ℝ window
  window_subset : window ⊆ ball 0 1
  off_iff : ∀ z ∈ window, (chart.symm z ∈ P.off ↔ (conj axis * z).im ≠ 0)

variable {P} {c : Bool} {i : Fin d}

/-- The signed distance of a point of the plane to the axis, positive on the side `v`. -/
def AxisChart.height (K : P.AxisChart c i) (v : Bool) (z : ℂ) : ℝ :=
  sgn v * K.speed⁻¹ * (conj K.axis * z).im

namespace AxisChart

variable (K : P.AxisChart c i) (v : Bool)

omit [RiemannSurface S] in
/-- Off the axis is off the curves. -/
theorem mem_off {z : ℂ} (hz : z ∈ K.window) (h : 0 < K.height v z) : K.chart.symm z ∈ P.off :=
  (K.off_iff z hz).2 fun h0 => by simp [height, h0] at h

omit [RiemannSurface S] in
/-- The height is linear. -/
theorem height_combination (a b : ℝ) (z w : ℂ) :
    K.height v ((a : ℂ) * z + (b : ℂ) * w) = a * K.height v z + b * K.height v w := by
  simp only [height, mul_add, Complex.add_im, mul_left_comm (conj K.axis), Complex.im_ofReal_mul]
  ring

omit [RiemannSurface S] in
/-- The axis has height zero. -/
theorem height_axis (s : ℝ) : K.height v ((s : ℂ) * K.axis) = 0 := by
  have : conj K.axis * K.axis = (1 : ℂ) := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, K.norm_axis]; simp
  simp [height, mul_left_comm (conj K.axis), this]

end AxisChart

/-- An arc that leaves the point `q` of the curve into the side `v`: near the start it is in the
upper half of the window of every chart with `q` on the axis of the window. -/
def IsSideArc (c : Bool) (i : Fin d) (v : Bool) (q : S) (γ : ℝ → S) : Prop :=
  Tendsto γ (𝓝[>] 0) (𝓝 q) ∧ ∀ K : P.AxisChart c i, ∀ s : ℝ,
    (s : ℂ) * K.axis ∈ K.window → K.chart.symm ((s : ℂ) * K.axis) = q →
      ∀ᶠ ε in 𝓝[>] 0, γ ε ∈ K.chart.source ∧ K.chart (γ ε) ∈ K.window ∧
        0 < K.height v (K.chart (γ ε))

/-- **The side does not depend on the chart.**  An arc in the upper half of one chart is a side
arc. -/
theorem isSideArc_of_chart (K : P.AxisChart c i) {v : Bool} {s : ℝ}
    (hs : (s : ℂ) * K.axis ∈ K.window) {Z : ℝ → ℂ}
    (hZ : Tendsto Z (𝓝[>] 0) (𝓝 ((s : ℂ) * K.axis)))
    (hh : ∀ᶠ ε in 𝓝[>] 0, 0 < K.height v (Z ε)) :
    P.IsSideArc c i v (K.chart.symm ((s : ℂ) * K.axis)) fun ε => K.chart.symm (Z ε) := by
  have hwin : ∀ (K : P.AxisChart c i) {s : ℝ}, (s : ℂ) * K.axis ∈ K.window → |s| < 1 := by
    intro K s hs
    have := K.window_subset hs
    rwa [mem_ball_zero_iff, norm_mul, K.norm_axis, mul_one, Complex.norm_real] at this
  have htgt : (s : ℂ) * K.axis ∈ K.chart.target := K.target_eq ▸ K.window_subset hs
  refine ⟨(K.chart.continuousAt_symm htgt).tendsto.comp hZ, fun K' s' hs' hq => ?_⟩
  have htgt' : (s' : ℂ) * K'.axis ∈ K'.chart.target := K'.target_eq ▸ K'.window_subset hs'
  set q := K.chart.symm ((s : ℂ) * K.axis)
  have hqs : q ∈ K'.chart.source := hq ▸ K'.chart.map_target htgt'
  have hqv : K'.chart q = (s' : ℂ) * K'.axis := by rw [← hq, K'.chart.right_inv htgt']
  -- a small half ball goes into one half
  have hnhd : ∀ᶠ z in 𝓝 ((s : ℂ) * K.axis), z ∈ K.window ∧ K.chart.symm z ∈ K'.chart.source ∧
      K'.chart (K.chart.symm z) ∈ K'.window := by
    have hc := K.chart.continuousAt_symm htgt
    refine (K.isOpen_window.eventually_mem hs).and (Filter.Eventually.and
      (hc.preimage_mem_nhds (K'.chart.open_source.mem_nhds hqs)) ?_)
    exact ((K'.chart.continuousAt hqs).comp hc).preimage_mem_nhds
      (K'.isOpen_window.mem_nhds (hqv ▸ hs' : K'.chart q ∈ K'.window))
  obtain ⟨δ, hδ, hsub⟩ := Metric.eventually_nhds_iff_ball.1 hnhd
  set H := {z ∈ ball ((s : ℂ) * K.axis) δ | 0 < K.height v z}
  have hH : IsPreconnected H := by
    refine ((convex_ball _ _).inter ?_).isPreconnected
    exact convex_halfSpace_gt (f := K.height v)
      ⟨fun x y => by simp [AxisChart.height, mul_add],
        fun a x => by simp [AxisChart.height, Complex.real_smul, mul_left_comm (conj K.axis)]; ring⟩
      (0 : ℝ)
  set f : ℂ → ℝ := fun z => K'.height v (K'.chart (K.chart.symm z))
  have hfc : ContinuousOn f H := by
    refine ((by fun_prop : Continuous fun w : ℂ => sgn v * K'.speed⁻¹ * (conj K'.axis * w).im)
      ).comp_continuousOn (K'.chart.continuousOn.comp (K.chart.continuousOn_symm.mono fun z hz =>
        K.target_eq ▸ K.window_subset (hsub z hz.1).1) fun z hz => (hsub z hz.1).2.1)
  have hf0 : ∀ z ∈ H, f z ≠ 0 := by
    intro z hz h0
    obtain ⟨hzw, hz', hzw'⟩ := hsub z hz.1
    have hoff := K.mem_off v hzw hz.2
    rw [← K'.chart.left_inv hz', K'.off_iff _ hzw'] at hoff
    refine hoff ?_
    simpa [f, AxisChart.height, sgn_ne_zero, K'.speed_ne] using h0
  -- one point of it is in the upper half: a side point
  obtain ⟨i₀, h₀⟩ : i = i ∧ Circle.exp (K.base + K.speed * s) =
      Circle.exp (K'.base + K'.speed * s') := P.eq_of_path_eq (c := c)
    (by rw [← K.symm_axis s (hwin K hs), ← K'.symm_axis s' (hwin K' hs')]; exact hq.symm)
  have e1 := P.eventually_side_of_axis K.isPositive K.target_eq K.norm_axis K.speed_ne K.symm_axis
    (hwin K hs) v
  have e2 := P.eventually_side_of_axis K'.isPositive K'.target_eq K'.norm_axis K'.speed_ne
    K'.symm_axis (hwin K' hs') v
  have hside : sidePoint (P.curve c i) (K.base + K.speed * s) =
      sidePoint (P.curve c i) (K'.base + K'.speed * s') := by
    funext ε
    simp only [sidePoint, h₀]
  have hlim := P.tendsto_sidePoint c i (K.base + K.speed * s) v
  rw [← K.symm_axis s (hwin K hs)] at hlim
  have hball : ∀ᶠ ε in 𝓝[>] 0, sidePoint (P.curve c i) (K.base + K.speed * s) (sgn v * ε) ∈
      K.chart.source ∩ K.chart ⁻¹' ball ((s : ℂ) * K.axis) δ :=
    hlim.eventually (inter_mem (K.chart.open_source.mem_nhds (K.chart.map_target htgt))
      ((K.chart.continuousAt (K.chart.map_target htgt)).preimage_mem_nhds
        (by rw [K.chart.right_inv htgt]; exact ball_mem_nhds _ hδ)))
  obtain ⟨ε, ⟨⟨z, hz, hzq, hzp⟩, z', hz', hzq', hzp'⟩, hb⟩ := ((e1.and e2).and hball).exists
  have hzH : z ∈ H := by
    refine ⟨?_, hzp⟩
    have h := hb.2
    rwa [← hzq, mem_preimage, K.chart.right_inv (K.target_eq ▸ hz)] at h
  have hfz : 0 < f z := by
    have : K'.chart (K.chart.symm z) = z' := by
      rw [hzq, hside, ← hzq', K'.chart.right_inv (K'.target_eq ▸ hz')]
    simpa [f, this, AxisChart.height] using hzp'
  filter_upwards [hh, hZ.eventually (ball_mem_nhds _ hδ)] with η hη hηb
  refine ⟨(hsub _ hηb).2.1, (hsub _ hηb).2.2, ?_⟩
  have hmem : Z η ∈ H := ⟨hηb, hη⟩
  exact pos_of_mul_pos_left (CornerChart.mul_pos_of_isPreconnected hH hfc hf0 hmem hzH) hfz.le

variable (P)

/-- A strip of width `η` beside the edge of `e` up to the time `t`, on the left of `e`. -/
structure IsStrip (e : P.Dart) (t η : ℝ) (h : ℝ → ℝ → S) : Prop where
  width_pos : 0 < η
  continuousOn : ContinuousOn (Function.uncurry h) (Icc 0 t ×ˢ Icc 0 η)
  bottom : ∀ τ ∈ Icc 0 t, h τ 0 = P.edgePath e τ
  mem_off : ∀ τ ∈ Icc 0 t, ∀ s ∈ Ioc 0 η, h τ s ∈ P.off
  mem_quarter : ∀ s ∈ Ioc 0 η, h 0 s ∈ P.quarter e
  side : ∀ τ ∈ Icc 0 t, τ ∈ Ioo (0 : ℝ) 1 →
    P.IsSideArc (P.family e) (P.curveIndex e) (P.forward e) (P.edgePath e τ) (h τ)

variable {P} {e : P.Dart} {η : ℝ} {h : ℝ → ℝ → S}

/-- A strip restricts to a shorter one. -/
theorem IsStrip.mono {t t' : ℝ} (H : P.IsStrip e t η h) (ht : t' ≤ t) : P.IsStrip e t' η h :=
  ⟨H.width_pos, H.continuousOn.mono (prod_mono (Icc_subset_Icc_right ht) subset_rfl),
    fun τ hτ => H.bottom τ (Icc_subset_Icc_right ht hτ),
    fun τ hτ => H.mem_off τ (Icc_subset_Icc_right ht hτ), H.mem_quarter,
    fun τ hτ => H.side τ (Icc_subset_Icc_right ht hτ)⟩

omit [RiemannSurface S] in
/-- A convex combination of coordinates tends to the combination of the limits. -/
theorem tendsto_combination {Z : ℝ → ℂ} {x y w : ℂ} (hZ : Tendsto Z (𝓝[>] 0) (𝓝 x)) (l : ℝ) :
    Tendsto (fun s : ℝ => ((1 - l : ℝ) : ℂ) * Z s + (l : ℂ) * (y + (s : ℂ) * w)) (𝓝[>] 0)
      (𝓝 (((1 - l : ℝ) : ℂ) * x + (l : ℂ) * y)) := by
  refine (hZ.const_mul _).add (Tendsto.const_mul _ ?_)
  exact tendsto_nhdsWithin_of_tendsto_nhds
    (Continuous.tendsto' (by fun_prop) 0 y (by simp))

/-- **A strip extends within a chart.** -/
theorem IsStrip.extend {a b : ℝ} (H : P.IsStrip e a η h) (ha : a ∈ Ioo (0 : ℝ) 1)
    (hab : a < b) (hb : b ≤ 1) (K : P.AxisChart (P.family e) (P.curveIndex e)) {σ : ℝ → ℝ}
    (hσ : ∀ τ, σ τ = (1 - (τ - a) / (b - a)) * σ a + (τ - a) / (b - a) * σ b)
    (hedge : ∀ τ ∈ Icc a b, P.edgePath e τ = K.chart.symm ((σ τ : ℂ) * K.axis))
    (hwin : ∀ τ ∈ Icc a b, τ < 1 → (σ τ : ℂ) * K.axis ∈ K.window) (hball : |σ b| < 1) {w : ℂ}
    (hw : ∀ᶠ s : ℝ in 𝓝[>] 0, (σ b : ℂ) * K.axis + (s : ℂ) * w ∈ K.window)
    (hh : 0 < K.height (P.forward e) w) :
    ∃ η' h', P.IsStrip e b η' h' ∧
      ∀ s ∈ Ioc 0 η', h' b s = K.chart.symm ((σ b : ℂ) * K.axis + (s : ℂ) * w) := by
  set v := P.forward e
  have hlen : 0 < b - a := by linarith
  have haI : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hwa := hwin a haI ha.2
  have hside := (H.side a ⟨ha.1.le, le_rfl⟩ ha).2 K (σ a) hwa (hedge a haI).symm
  -- the width
  obtain ⟨η', ⟨hη', hηη⟩, hsmall⟩ : ∃ η' ∈ Ioc 0 η, ∀ s ∈ Ioc 0 η',
      (h a s ∈ K.chart.source ∧ K.chart (h a s) ∈ K.window ∧
        0 < K.height v (K.chart (h a s))) ∧
      (σ b : ℂ) * K.axis + (s : ℂ) * w ∈ K.window := by
    obtain ⟨r, hr, hr'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (hside.and hw)
    exact ⟨min r η, ⟨lt_min hr H.width_pos, min_le_right _ _⟩,
      fun s hs => hr' ⟨hs.1, hs.2.trans (min_le_left _ _)⟩⟩
  set lam : ℝ → ℝ := fun τ => (τ - a) / (b - a)
  have hlam : ∀ τ ∈ Icc a b, lam τ ∈ Icc (0 : ℝ) 1 := fun τ hτ =>
    ⟨div_nonneg (by linarith [hτ.1]) hlen.le, (div_le_one hlen).2 (by linarith [hτ.2])⟩
  set G : ℝ → ℝ → ℂ := fun τ s => ((1 - lam τ : ℝ) : ℂ) * K.chart (h a s) +
    (lam τ : ℂ) * ((σ b : ℂ) * K.axis + (s : ℂ) * w)
  have hchart0 : h a 0 ∈ K.chart.source ∧ K.chart (h a 0) = (σ a : ℂ) * K.axis := by
    rw [H.bottom a ⟨ha.1.le, le_rfl⟩, hedge a haI]
    have htgt : (σ a : ℂ) * K.axis ∈ K.chart.target := K.target_eq ▸ K.window_subset hwa
    exact ⟨K.chart.map_target htgt, K.chart.right_inv htgt⟩
  have hG0 : ∀ τ, G τ 0 = (σ τ : ℂ) * K.axis := fun τ => by
    show ((1 - lam τ : ℝ) : ℂ) * K.chart (h a 0) + _ = _
    rw [hchart0.2, hσ τ]
    simp only [lam]
    push_cast
    ring
  have hGwin : ∀ τ ∈ Icc a b, ∀ s ∈ Ioc 0 η', G τ s ∈ K.window ∧ 0 < K.height v (G τ s) := by
    intro τ hτ s hs
    obtain ⟨⟨-, hz, hzp⟩, hy⟩ := hsmall s hs
    obtain ⟨l0, l1⟩ := hlam τ hτ
    refine ⟨?_, ?_⟩
    · have h1 := K.convex_window hz hy (by linarith : 0 ≤ 1 - lam τ) l0 (by ring)
      rw [Complex.real_smul, Complex.real_smul] at h1
      exact h1
    · have hy' : K.height v ((σ b : ℂ) * K.axis + (s : ℂ) * w) = s * K.height v w := by
        have h1 := K.height_combination v 1 s ((σ b : ℂ) * K.axis) w
        rw [Complex.ofReal_one, one_mul, K.height_axis] at h1
        linarith
      simp only [G]
      rw [K.height_combination, hy']
      rcases l1.eq_or_lt with h1 | h1
      · rw [h1, sub_self, zero_mul, zero_add, one_mul]
        exact mul_pos hs.1 hh
      · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) hzp)
          (mul_nonneg l0 (mul_pos hs.1 hh).le)
  have hGtgt : ∀ τ ∈ Icc a b, ∀ s ∈ Icc 0 η', G τ s ∈ K.chart.target := by
    intro τ hτ s hs
    rw [K.target_eq]
    rcases hs.1.eq_or_lt with rfl | hs'
    · rcases hτ.2.trans hb |>.lt_or_eq with hτ1 | hτ1
      · exact hG0 τ ▸ K.window_subset (hwin τ hτ hτ1)
      · rw [hG0, show τ = b by linarith [hτ.2], mem_ball_zero_iff, norm_mul, K.norm_axis, mul_one,
          Complex.norm_real, Real.norm_eq_abs]
        exact hball
    · exact K.window_subset (hGwin τ hτ s ⟨hs', hs.2⟩).1
  have hsrc : ∀ s ∈ Icc 0 η', h a s ∈ K.chart.source := fun s hs => by
    rcases hs.1.eq_or_lt with rfl | hs'
    · exact hchart0.1
    · exact (hsmall s ⟨hs', hs.2⟩).1.1
  have hGc : ContinuousOn (Function.uncurry G) (Icc a b ×ˢ Icc 0 η') := by
    have h1 : ContinuousOn (fun s => K.chart (h a s)) (Icc 0 η') :=
      K.chart.continuousOn.comp (H.continuousOn.comp (f := fun s => (a, s)) (by fun_prop)
        fun s hs => ⟨⟨ha.1.le, le_rfl⟩, hs.1, hs.2.trans hηη⟩) hsrc
    have h2 : Continuous fun p : ℝ × ℝ => ((1 - lam p.1 : ℝ) : ℂ) := by fun_prop
    have h3 : Continuous fun p : ℝ × ℝ =>
        (lam p.1 : ℂ) * ((σ b : ℂ) * K.axis + (p.2 : ℂ) * w) := by fun_prop
    exact (h2.continuousOn.mul (h1.comp continuousOn_snd fun p hp => hp.2)).add h3.continuousOn
  set h' : ℝ → ℝ → S := fun τ s => if τ ≤ a then h τ s else K.chart.symm (G τ s)
  have hh' : ∀ τ ∈ Icc a b, ∀ s ∈ Icc 0 η', h' τ s = K.chart.symm (G τ s) := by
    intro τ hτ s hs
    simp only [h']
    split_ifs with hle
    · obtain rfl : τ = a := le_antisymm hle hτ.1
      simp [G, lam, K.chart.left_inv (hsrc s hs)]
    · rfl
  refine ⟨η', h', ⟨hη', ?_, fun τ hτ => ?_, fun τ hτ s hs => ?_, fun s hs => ?_,
    fun τ hτ hτI => ?_⟩, fun s hs => ?_⟩
  · have hcl : Icc (0 : ℝ) b ×ˢ Icc (0 : ℝ) η' =
        (Icc 0 a ×ˢ Icc 0 η') ∪ (Icc a b ×ˢ Icc 0 η') := by
      rw [← union_prod, Icc_union_Icc_eq_Icc ha.1.le hab.le]
    rw [hcl]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_Icc.prod isClosed_Icc)
      (isClosed_Icc.prod isClosed_Icc)
    · refine (H.continuousOn.mono (prod_mono subset_rfl (Icc_subset_Icc_right hηη))).congr ?_
      rintro ⟨τ, s⟩ hp
      simp [h', Function.uncurry, hp.1.2]
    · refine (K.chart.continuousOn_symm.comp hGc fun p hp => hGtgt p.1 hp.1 p.2 hp.2).congr ?_
      rintro ⟨τ, s⟩ hp
      exact hh' τ hp.1 s hp.2
  · rcases le_total τ a with h1 | h1
    · simp only [h', if_pos h1]
      exact H.bottom τ ⟨hτ.1, h1⟩
    · rw [hh' τ ⟨h1, hτ.2⟩ 0 ⟨le_rfl, hη'.le⟩, hG0]
      exact (hedge τ ⟨h1, hτ.2⟩).symm
  · rcases le_total τ a with h1 | h1
    · simp only [h', if_pos h1]
      exact H.mem_off τ ⟨hτ.1, h1⟩ s ⟨hs.1, hs.2.trans hηη⟩
    · rw [hh' τ ⟨h1, hτ.2⟩ s (Ioc_subset_Icc_self hs)]
      exact K.mem_off v (hGwin τ ⟨h1, hτ.2⟩ s hs).1 (hGwin τ ⟨h1, hτ.2⟩ s hs).2
  · simp only [h', if_pos ha.1.le]
    exact H.mem_quarter s ⟨hs.1, hs.2.trans hηη⟩
  · rcases le_or_gt τ a with h1 | h1
    · have he : h' τ = h τ := funext fun s => if_pos h1
      exact he ▸ H.side τ ⟨hτ.1, h1⟩ hτI
    · have he : h' τ = fun s => K.chart.symm (G τ s) := funext fun s => if_neg (not_le.2 h1)
      have hτ' : τ ∈ Icc a b := ⟨h1.le, hτ.2⟩
      rw [he, hedge τ hτ']
      refine isSideArc_of_chart K (hwin τ hτ' hτI.2) ?_ ?_
      · have hlim : Tendsto (fun s => K.chart (h a s)) (𝓝[>] 0) (𝓝 (K.chart (h a 0))) := by
          refine ((K.chart.continuousAt hchart0.1).tendsto.comp ?_)
          have := (H.side a ⟨ha.1.le, le_rfl⟩ ha).1
          rwa [← H.bottom a ⟨ha.1.le, le_rfl⟩] at this
        have h2 := tendsto_combination (y := (σ b : ℂ) * K.axis) (w := w) hlim (lam τ)
        rw [hchart0.2] at h2
        rwa [show ((1 - lam τ : ℝ) : ℂ) * ((σ a : ℂ) * K.axis) +
          (lam τ : ℂ) * ((σ b : ℂ) * K.axis) = (σ τ : ℂ) * K.axis by
            rw [hσ τ]; simp only [lam]; push_cast; ring] at h2
      · exact eventually_of_mem (Ioc_mem_nhdsGT hη') fun s hs => (hGwin τ hτ' s hs).2
  · rw [hh' b ⟨hab.le, le_rfl⟩ s (Ioc_subset_Icc_self hs)]
    have : lam b = 1 := div_self hlen.ne'
    simp [G, this]

variable (P)

/-- The window of a frame along one of its axes. -/
def frameAxis (e : P.Dart) : P.AxisChart (P.family e) (P.curveIndex e) where
  chart := (P.frame e.1).chart
  axis := dir e.2
  base := P.angleOf e
  speed := (P.frame e.1).radius * sgn (P.forward e)
  window := ball 0 1 ∩ {z | 0 < (conj (dir e.2) * z).re}
  isPositive := (P.frame e.1).isPositive
  target_eq := (P.frame e.1).target_eq
  norm_axis := by simp [dir]
  speed_ne := mul_ne_zero (P.frame e.1).radius_pos.ne' (sgn_ne_zero _)
  symm_axis s hs := ((P.frame e.1).symm_dir e.2 s hs).trans (by rw [mul_assoc]; rfl)
  isOpen_window := isOpen_ball.inter (isOpen_lt continuous_const (by fun_prop))
  convex_window := (convex_ball _ _).inter (convex_halfSpace_gt
    (f := fun z => (conj (dir e.2) * z).re)
    ⟨fun x y => by simp [mul_add],
      fun a x => by simp [Complex.real_smul, mul_left_comm (conj (dir e.2))]⟩ (0 : ℝ))
  window_subset := inter_subset_left
  off_iff z hz := by
    obtain ⟨h1, h2⟩ := (P.frame e.1).mem_union_iff z hz.1
    rw [P.mem_off_iff, Bool.forall_bool, h1, h2]
    have hre : 0 < (conj (dir e.2) * z).re := hz.2
    rcases Manifold3.quarter_cases e.2 with hj | hj | hj | hj <;> rw [hj] at hre ⊢ <;>
      simp [dir, show (1 : ZMod 4).val = 1 from rfl, show (2 : ZMod 4).val = 2 from rfl,
        show (3 : ZMod 4).val = 3 from rfl, pow_succ] at hre ⊢ <;>
      intro _ h0 <;> linarith

/-- Points of the edge in its frame. -/
theorem edgePath_frameAxis (e : P.Dart) {τ : ℝ} (h0 : 0 ≤ τ)
    (hτ : P.len e * τ < (P.frame e.1).radius) :
    P.edgePath e τ = (P.frame e.1).chart.symm
      (((P.len e * τ / (P.frame e.1).radius : ℝ) : ℂ) * dir e.2) := by
  have hR := (P.frame e.1).radius_pos
  have habs : |P.len e * τ / (P.frame e.1).radius| < 1 := by
    rw [abs_of_nonneg (div_nonneg (mul_nonneg (P.len_spec e).1.le h0) hR.le), div_lt_one hR]
    exact hτ
  rw [(P.frame e.1).symm_dir e.2 _ habs]
  show P.path _ _ (P.angleOf e + sgn (P.forward e) * (P.len e * τ)) = P.path _ _
    (P.angleOf e + (P.frame e.1).radius *
      (sgn (P.forward e) * (P.len e * τ / (P.frame e.1).radius)))
  congr 1
  field_simp

omit [RiemannSurface S] in
/-- The points `σ u + s u (1 ± i)` in the coordinates along `u`. -/
theorem conj_mul_shift {u : ℂ} (hu : ‖u‖ = 1) (σ s : ℝ) (k : ℂ) :
    conj u * ((σ : ℂ) * u + (s : ℂ) * (u * k)) = σ + s * k := by
  have : conj u * u = (1 : ℂ) := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hu]; simp
  linear_combination ((σ : ℂ) + s * k) * this

/-- A strip starts at the crossing of the dart. -/
theorem exists_isStrip_start (e : P.Dart) :
    ∃ t ∈ Ioo (0 : ℝ) 1, ∃ η h, P.IsStrip e t η h := by
  have hR := (P.frame e.1).radius_pos
  have hl := (P.len_spec e).1
  set R := (P.frame e.1).radius
  set K := P.frameAxis e
  set t := min (1 / 2) (R / (4 * P.len e))
  have ht : t ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min (by norm_num) (by positivity), (min_le_left _ _).trans_lt (by norm_num)⟩
  have hσ : ∀ τ ∈ Icc 0 t, 0 ≤ P.len e * τ / R ∧ P.len e * τ / R ≤ 1 / 4 := fun τ hτ => by
    have h1 := hτ.2.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    refine ⟨div_nonneg (mul_nonneg hl.le hτ.1) hR.le, ?_⟩
    rw [div_le_iff₀ hR]
    linarith
  set G : ℝ → ℝ → ℂ := fun τ s =>
    ((P.len e * τ / R : ℝ) : ℂ) * dir e.2 + (s : ℂ) * (dir e.2 * (1 + Complex.I))
  have hdir : ‖dir e.2‖ = 1 := by simp [dir]
  have hball : ∀ τ ∈ Icc 0 t, ∀ s ∈ Icc (0 : ℝ) (1 / 4), G τ s ∈ ball (0 : ℂ) 1 := by
    intro τ hτ s hs
    rw [mem_ball_zero_iff]
    refine (norm_add_le _ _).trans_lt ?_
    have h2 : ‖(1 : ℂ) + Complex.I‖ ≤ 2 := (norm_add_le _ _).trans (by simp; norm_num)
    simp only [norm_mul, hdir, Complex.norm_real, Real.norm_of_nonneg (hσ τ hτ).1,
      Real.norm_of_nonneg hs.1, mul_one, one_mul]
    nlinarith [(hσ τ hτ).2, hs.1, hs.2]
  have hwin : ∀ τ ∈ Icc 0 t, ∀ s ∈ Ioc (0 : ℝ) (1 / 4),
      G τ s ∈ K.window ∧ 0 < K.height (P.forward e) (G τ s) := fun τ hτ s hs => by
    have hb := hball τ hτ s (Ioc_subset_Icc_self hs)
    refine ⟨⟨hb, ?_⟩, ?_⟩
    · show 0 < (conj (dir e.2) * G τ s).re
      rw [conj_mul_shift hdir]
      simpa using add_pos_of_nonneg_of_pos (hσ τ hτ).1 hs.1
    · show 0 < sgn _ * (R * sgn _)⁻¹ * (conj (dir e.2) * G τ s).im
      rw [conj_mul_shift hdir]
      cases P.forward e <;> simp [hs.1, hR]
  refine ⟨t, ht, 1 / 4, fun τ s => K.chart.symm (G τ s), by norm_num, ?_, fun τ hτ => ?_,
    fun τ hτ s hs => K.mem_off _ (hwin τ hτ s hs).1 (hwin τ hτ s hs).2, fun s hs => ?_,
    fun τ hτ hτI => ?_⟩
  · exact K.chart.continuousOn_symm.comp (by fun_prop) fun p hp =>
      K.target_eq ▸ hball p.1 hp.1 p.2 hp.2
  · rw [P.edgePath_frameAxis e hτ.1 (by
      have := (hσ τ hτ).2
      rw [div_le_iff₀ hR] at this
      linarith)]
    simp [G, K, frameAxis, R]
  · refine ⟨G 0 s, ?_, rfl⟩
    rw [mem_sector_iff_dir]
    refine ⟨hball 0 ⟨le_rfl, ht.1.le⟩ s (Ioc_subset_Icc_self hs), ?_, ?_⟩ <;>
      rw [conj_mul_shift hdir] <;> simp [hs.1]
  · have hτ' : P.len e * τ < R := by
      have := (hσ τ hτ).2
      rw [div_le_iff₀ hR] at this
      linarith
    rw [P.edgePath_frameAxis e hτI.1.le hτ']
    have hpos : 0 < P.len e * τ / R := div_pos (mul_pos hl hτI.1) hR
    refine isSideArc_of_chart K ⟨?_, ?_⟩ ?_ ?_
    · simpa [G, K, frameAxis] using hball τ hτ 0 ⟨le_rfl, by norm_num⟩
    · show 0 < (conj (dir e.2) * _).re
      have h := conj_mul_shift hdir (P.len e * τ / R) 0 0
      simp only [Complex.ofReal_zero, mul_zero, add_zero] at h
      show 0 < (conj (dir e.2) * (((P.len e * τ / R : ℝ) : ℂ) * dir e.2)).re
      rw [h, Complex.ofReal_re]
      exact hpos
    · exact tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) 0 _ (by
        simp [G, K, frameAxis, R]))
    · exact eventually_of_mem (Ioc_mem_nhdsGT (by norm_num)) fun s hs => (hwin τ hτ s hs).2

/-- A strip reaches every time short of the end. -/
theorem exists_isStrip (e : P.Dart) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ η h, P.IsStrip e t η h := by
  set T := {τ : Ioo (0 : ℝ) 1 | ∃ η h, P.IsStrip e τ η h}
  have hl := (P.len_spec e).1
  have hloc : ∀ τ₀ : Ioo (0 : ℝ) 1, ∀ᶠ τ : Ioo (0 : ℝ) 1 in 𝓝 τ₀, ∀ τ' : Ioo (0 : ℝ) 1,
      dist (τ' : ℝ) τ₀ ≤ dist (τ : ℝ) τ₀ → (τ ∈ T → τ' ∈ T) ∧ (τ' ∈ T → τ ∈ T) := by
    intro τ₀
    obtain ⟨χ, ρ, hρ, hχ, htgt, -, hax, hmem⟩ := P.exists_edge_chart
      (mt P.path_mem_crossings_iff.2 (P.edgePath_not_mem_crossings e τ₀.2))
    let K : P.AxisChart (P.family e) (P.curveIndex e) :=
      { chart := χ, axis := 1
        base := P.angleOf e + sgn (P.forward e) * (P.len e * τ₀)
        speed := ρ, window := ball 0 1, isPositive := hχ, target_eq := htgt
        norm_axis := norm_one, speed_ne := hρ.ne'
        symm_axis := fun s hs => by rw [mul_one]; exact hax s hs
        isOpen_window := isOpen_ball, convex_window := convex_ball _ _
        window_subset := subset_rfl
        off_iff := fun z hz => by
          obtain ⟨h1, h2⟩ := hmem z hz
          rw [P.mem_off_iff, map_one, one_mul, Bool.forall_bool]
          cases hf : P.family e <;> rw [hf] at h1 h2 <;> simp_all }
    set σ : ℝ → ℝ := fun τ => sgn (P.forward e) * (P.len e * (τ - τ₀)) / ρ with hσdef
    have hσ : ∀ τ, dist τ (τ₀ : ℝ) < ρ / P.len e → |σ τ| < 1 := fun τ hτ => by
      rw [Real.dist_eq, lt_div_iff₀ hl] at hτ
      rw [hσdef]
      simp only [abs_div, abs_mul, abs_of_pos hl, abs_of_pos hρ, div_lt_one hρ]
      cases P.forward e <;> simp <;> linarith
    have hedge : ∀ τ, dist τ (τ₀ : ℝ) < ρ / P.len e →
        P.edgePath e τ = K.chart.symm ((σ τ : ℂ) * K.axis) := fun τ hτ => by
      rw [K.symm_axis _ (hσ τ hτ)]
      show P.path _ _ _ = P.path _ _ _
      congr 1
      simp only [K, hσdef]
      field_simp
      ring
    have key : ∀ a b : Ioo (0 : ℝ) 1, dist (a : ℝ) τ₀ < ρ / P.len e →
        dist (b : ℝ) τ₀ < ρ / P.len e → a ∈ T → b ∈ T := by
      intro a b ha hb hT
      obtain ⟨η, h, H⟩ := hT
      rcases le_or_gt (b : ℝ) a with hle | hlt
      · exact ⟨η, h, H.mono hle⟩
      have hmid : ∀ τ ∈ Icc (a : ℝ) b, dist τ (τ₀ : ℝ) < ρ / P.len e := fun τ hτ => by
        rw [Real.dist_eq, abs_lt] at ha hb ⊢
        exact ⟨by linarith [hτ.1, ha.1], by linarith [hτ.2, hb.2]⟩
      have hwin : ∀ τ ∈ Icc (a : ℝ) b, τ < 1 → (σ τ : ℂ) * K.axis ∈ K.window := fun τ hτ _ => by
        simpa [K] using hσ τ (hmid τ hτ)
      set w : ℂ := (sgn (P.forward e) : ℂ) * Complex.I
      obtain ⟨η', h', H', -⟩ := H.extend a.2 hlt b.2.2.le K (σ := σ) (w := w)
        (fun τ => by
          have : (b : ℝ) - a ≠ 0 := by linarith
          simp only [hσdef]
          field_simp
          ring)
        (fun τ hτ => hedge τ (hmid τ hτ)) hwin (hσ b hb)
        (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) 0
          ((σ b : ℂ) * K.axis) (by simp)) |>.eventually
            (K.isOpen_window.mem_nhds (hwin b ⟨hlt.le, le_rfl⟩ b.2.2)))
        (by cases h : P.forward e <;> simp [AxisChart.height, K, w, h, hρ])
      exact ⟨η', h', H'⟩
    filter_upwards [Metric.ball_mem_nhds τ₀ (div_pos hρ hl)] with τ hτ τ' hτ'
    exact ⟨key τ τ' hτ (hτ'.trans_lt hτ), key τ' τ (hτ'.trans_lt hτ) hτ⟩
  have hlc : IsLocallyConstant fun τ => τ ∈ T := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun τ₀ => ?_
    filter_upwards [hloc τ₀] with τ hτ
    obtain ⟨h1, h2⟩ := hτ τ₀ (by simp)
    exact propext ⟨h1, h2⟩
  obtain ⟨t₀, ht₀, hs⟩ := P.exists_isStrip_start e
  have : PreconnectedSpace (Ioo (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Ioo
  exact (hlc.apply_eq_of_preconnectedSpace (⟨t₀, ht₀⟩ : Ioo (0 : ℝ) 1) ⟨t, ht⟩).mp hs

/-- **Strips beside edges.**  A map of the square whose bottom is the edge of a dart and whose
rest is off the curves, from the corner of the dart to the next corner of the region. -/
theorem exists_edgeStrip (e : P.Dart) :
    ∃ h : ℝ → ℝ → S, ContinuousOn (Function.uncurry h) (Icc 0 1 ×ˢ Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, h t 0 = P.edgePath e t) ∧
      ∀ s ∈ Ioc (0 : ℝ) 1, h 0 s ∈ P.quarter e ∧ h 1 s ∈ P.quarter (P.dartMap.next e) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, h t s ∈ P.off := by
  obtain ⟨hfam, hv, hidx, -⟩ := P.flipDart_spec e
  have hR := (P.frame (P.flipDart e).1).radius_pos
  have hl := (P.len_spec (P.flipDart e)).1
  set R := (P.frame (P.flipDart e).1).radius
  set L := P.len (P.flipDart e)
  set f := P.flipDart e with hf
  let K : P.AxisChart (P.family e) (P.curveIndex e) :=
    { P.frameAxis f with
      symm_axis := fun s hs => by
        rw [← hfam, ← hidx]
        exact (P.frameAxis f).symm_axis s hs }
  set a := max (1 / 2) (1 - R / (4 * L))
  have ha : a ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _),
      max_lt (by norm_num) (by linarith [div_pos hR (by positivity : (0 : ℝ) < 4 * L)])⟩
  obtain ⟨η, h, H⟩ := P.exists_isStrip e ha
  set σ : ℝ → ℝ := fun τ => L * (1 - τ) / R with hσdef
  have hσ : ∀ τ ∈ Icc a 1, 0 ≤ σ τ ∧ σ τ ≤ 1 / 4 := fun τ hτ => by
    have h1 : R / (4 * L) ≥ 1 - τ := by linarith [hτ.1, le_max_right (1 / 2) (1 - R / (4 * L))]
    rw [ge_iff_le, le_div_iff₀ (by positivity)] at h1
    refine ⟨div_nonneg (mul_nonneg hl.le (by linarith [hτ.2])) hR.le, ?_⟩
    rw [hσdef, div_le_iff₀ hR]
    linarith
  have hdir : ‖dir f.2‖ = 1 := by simp [dir]
  set w := dir f.2 * (1 - Complex.I)
  have hwn : ‖w‖ ≤ 2 := by
    simp only [w, norm_mul, hdir, one_mul]
    exact (norm_sub_le _ _).trans (by simp; norm_num)
  have hgood : ∀ s ∈ Ioc (0 : ℝ) (1 / 4), ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 4 →
      (x : ℂ) * dir f.2 + (s : ℂ) * w ∈ K.window := fun s hs x hx hx' => by
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff]
      refine (norm_add_le _ _).trans_lt ?_
      simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx, Real.norm_of_nonneg hs.1.le,
        hdir, mul_one]
      nlinarith [hs.1, hs.2]
    · show 0 < (conj (dir f.2) * _).re
      rw [conj_mul_shift hdir]
      simpa using add_pos_of_nonneg_of_pos hx hs.1
  obtain ⟨η', h', H', hend⟩ := H.extend ha ha.2 le_rfl K (σ := σ) (w := w)
    (fun τ => by
      have : (1 : ℝ) - a ≠ 0 := by linarith [ha.2]
      simp only [hσdef]
      field_simp
      ring)
    (fun τ hτ => by
      have h1 : L * (1 - τ) < R := by
        have := (hσ τ hτ).2
        rw [hσdef, div_le_iff₀ hR] at this
        linarith
      have := P.edgePath_frameAxis f (τ := 1 - τ) (by linarith [hτ.2]) h1
      rwa [hf, P.edgePath_flipDart, sub_sub_cancel] at this)
    (fun τ hτ h1 => by
      refine ⟨?_, ?_⟩
      · show (σ τ : ℂ) * dir f.2 ∈ ball 0 1
        rw [mem_ball_zero_iff, norm_mul, hdir, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (hσ τ hτ).1]
        linarith [(hσ τ hτ).2]
      · show 0 < (conj (dir f.2) * ((σ τ : ℂ) * dir f.2)).re
        have h := conj_mul_shift hdir (σ τ) 0 0
        simp only [Complex.ofReal_zero, mul_zero, add_zero] at h
        rw [h, Complex.ofReal_re]
        exact div_pos (mul_pos hl (by linarith)) hR)
    (by simp [hσdef]) (eventually_of_mem (Ioc_mem_nhdsGT (by norm_num))
      fun s hs => hgood s hs (σ 1) (hσ 1 ⟨ha.2.le, le_rfl⟩).1 (hσ 1 ⟨ha.2.le, le_rfl⟩).2)
    (by
      show 0 < sgn (P.forward e) * (R * sgn (P.forward f))⁻¹ * (conj (dir f.2) * w).im
      have h := conj_mul_shift hdir 0 1 (1 - Complex.I)
      simp only [Complex.ofReal_zero, zero_mul, zero_add, Complex.ofReal_one, one_mul] at h
      rw [h, hv]
      cases P.forward e <;> simp [hR])
  set η'' := min η' (1 / 4)
  have hη'' : 0 < η'' := lt_min H'.width_pos (by norm_num)
  refine ⟨fun t s => h' t (η'' * s), H'.continuousOn.comp (f := fun p : ℝ × ℝ => (p.1, η'' * p.2))
    (by fun_prop) fun p hp => ⟨hp.1, mul_nonneg hη''.le hp.2.1,
      (mul_le_of_le_one_right hη''.le hp.2.2).trans (min_le_left _ _)⟩,
    fun t ht => by simpa using H'.bottom t ht, fun s hs => ?_⟩
  have hs' : η'' * s ∈ Ioc 0 η' :=
    ⟨mul_pos hη'' hs.1, (mul_le_of_le_one_right hη''.le hs.2).trans (min_le_left _ _)⟩
  refine ⟨H'.mem_quarter _ hs', ?_, fun t ht => H'.mem_off t ht _ hs'⟩
  have hq : η'' * s ∈ Ioc (0 : ℝ) (1 / 4) :=
    ⟨hs'.1, (mul_le_of_le_one_right hη''.le hs.2).trans (min_le_right _ _)⟩
  show h' 1 (η'' * s) ∈ _
  rw [hend _ hs', P.dartMap_next]
  refine ⟨_, ?_, rfl⟩
  rw [mem_sector_iff_dir]
  refine ⟨K.window_subset (hgood _ hq (σ 1) (hσ 1 ⟨ha.2.le, le_rfl⟩).1
    (hσ 1 ⟨ha.2.le, le_rfl⟩).2), ?_⟩
  have hd : dir f.2 = Complex.I * dir (f.2 - 1) := by rw [← dir_add_one, sub_add_cancel]
  have hval : conj (dir (f.2 - 1)) * ((σ 1 : ℂ) * dir f.2 + ((η'' * s : ℝ) : ℂ) * w) =
      Complex.I * ((σ 1 : ℂ) + ((η'' * s : ℝ) : ℂ) * (1 - Complex.I)) := by
    have h1 : conj (dir (f.2 - 1)) * dir (f.2 - 1) = (1 : ℂ) := conj_dir_mul_dir _
    simp only [w, hd]
    linear_combination
      Complex.I * ((σ 1 : ℂ) + ((η'' * s : ℝ) : ℂ) * (1 - Complex.I)) * h1
  rw [show K.axis = dir f.2 from rfl, ← hf, hval]
  simp [hσdef, hq.1]

end FloerAnalysis.Cells.CurvePair
