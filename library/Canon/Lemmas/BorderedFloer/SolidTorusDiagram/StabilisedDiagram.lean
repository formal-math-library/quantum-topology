/-
A diagram of the solid torus with an α-circle.
-/
import Canon.Lemmas.BorderedFloer.SolidTorusDiagram.StabilisedSurface

/-!
# The stabilised diagram of the solid torus

The drilled inner solid torus and the collar with the tunnel meet in a surface of genus two.  On it
lie one α-circle, around the wall of the tunnel, the two loops, and two β-circles.  The chart at the
crossing of the loops is the old one.

## Main definitions

* `BorderedFloer.BorderedDiagramTest.stabilisedChart`: the chart at the crossing of the loops.

## Main results

* `BorderedFloer.BorderedDiagramTest.stabilisedAlpha_spec`,
  `BorderedFloer.BorderedDiagramTest.stabilisedBeta_spec`,
  `BorderedFloer.BorderedDiagramTest.stabilisedLoop_spec`: the curves are embedded.
* `BorderedFloer.BorderedDiagramTest.stabilised_connected`: they do not separate the surface without
  a disc.
-/

open Set Topology Metric

namespace BorderedFloer.BorderedDiagramTest

open SolidTorus

noncomputable section

/-! ### The chart at the crossing of the loops -/

/-- The old chart keeps away from the tunnel and the β-circles. -/
theorem near_crossing {x : surface} (h : x ∈ (chart 0).source) :
    0 ≤ abscissa x ∧ 0 < (x.1.2 : ℂ).re := by
  obtain ⟨w, rfl, -⟩ := exists_torusMap x
  obtain ⟨i, j, h1, h2⟩ := exists_int_of_mem_source h
  have hcos : ∀ (t : ℝ) (n : ℤ), |t - n| < 1 / 4 → 0 < (Circle.exp (2 * Real.pi * t) : ℂ).re :=
    fun t n ht => by
    rw [abs_lt] at ht
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, ← Real.cos_sub_int_mul_two_pi _ n]
    exact Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  rw [abs_lt] at h1 h2
  refine ⟨abscissa_nonneg ?_, hcos _ (j - i) (abs_lt.2 ⟨?_, ?_⟩)⟩
  · have := hcos w.re i (abs_lt.2 ⟨by linarith, by linarith⟩)
    simpa [torusMap, polar] using this.le
  · push_cast; linarith
  · push_cast; linarith

theorem exists_stabilisedChart : ∃ e : OpenPartialHomeomorph stabilisedSurface ℂ,
    e.target = ball 0 1 ∧
    (∀ z ∈ ball (0 : ℂ) 1,
      ((e.symm z : stabilisedSurface) : Space) = ((chart 0).symm z : surface)) ∧
    ((↑) '' e.source : Set Space) = (↑) '' (chart 0).source := by
  refine exists_chart_of_inter_eq (W := {p | 1 / 4 < ‖ringCoord p - 1‖})
    (isOpen_lt continuous_const (continuous_ringCoord.sub continuous_const).norm) ?_ (chart 0)
    (fun x hx => ?_) ⟨_, (chart 0).map_target (mem_ball_self one_pos)⟩
  · ext p
    exact and_congr_left fun hp => (mem_stabilisedSurface_far hp).symm
  · by_contra h
    have := (near_tunnel ((not_lt.1 h).trans_lt (by norm_num))).1
    linarith [(near_crossing hx).1]

/-- The chart at the crossing of the loops. -/
def stabilisedChart : OpenPartialHomeomorph stabilisedSurface ℂ := exists_stabilisedChart.choose

theorem stabilisedChart_spec : stabilisedChart.target = ball 0 1 ∧
    (∀ z ∈ ball (0 : ℂ) 1,
      ((stabilisedChart.symm z : stabilisedSurface) : Space) = ((chart 0).symm z : surface)) ∧
    ∀ x ∈ stabilisedChart.source, 0 ≤ abscissa x ∧ 0 < (x.1.2 : ℂ).re := by
  obtain ⟨h1, h2, h3⟩ := exists_stabilisedChart.choose_spec
  refine ⟨h1, h2, fun x hx => ?_⟩
  obtain ⟨y, hy, hyx⟩ := h3.subset ⟨x, hx, rfl⟩
  exact hyx ▸ near_crossing hy

/-- The loops cross in the centre of the chart. -/
theorem isCrossingChart_stabilisedChart : Manifold3.IsCrossingChart stabilisedSurface
    (range (solidLoop 0)) (range (solidLoop 1)) (solidLoop 0 1) stabilisedChart := by
  obtain ⟨h1, h2, -⟩ := stabilisedChart_spec
  obtain ⟨-, h3, h4⟩ := isCrossingChart_zero
  refine ⟨h1, (h2 0 (mem_ball_self one_pos)).trans h3, fun z hz => ?_⟩
  rw [h2 z hz]
  exact h4 z hz

/-- The loops end along the positive axes. -/
theorem stabilised_ends : ∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) ε,
    (∃ r ∈ Ioo (0 : ℝ) 1, solidLoop 0 (Circle.exp (2 * Real.pi * -t)) =
      ((stabilisedChart.symm (r : ℂ) : stabilisedSurface) : Space)) ∧
    ∃ r ∈ Ioo (0 : ℝ) 1, solidLoop 1 (Circle.exp (2 * Real.pi * -t)) =
      ((stabilisedChart.symm (r * Complex.I) : stabilisedSurface) : Space) := by
  refine ⟨1 / 16, by norm_num, fun t ht => ?_⟩
  have hr : 16 * t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hn : ‖((16 * t : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hr.1.le]
    exact hr.2
  have h := solidLoop_exp (-t)
  rw [show -16 * -t = 16 * t by ring] at h
  refine ⟨⟨16 * t, hr, h.1.trans (stabilisedChart_spec.2.1 _ (mem_ball_zero_iff.2 hn)).symm⟩,
    16 * t, hr, h.2.trans (stabilisedChart_spec.2.1 _ (mem_ball_zero_iff.2 ?_)).symm⟩
  rwa [norm_mul, Complex.norm_I, mul_one]

/-- The loops are simple curves on the surface, off the α-circle. -/
theorem stabilisedLoop_spec (s : Fin 2) : IsEmbedding (solidLoop s) ∧
    range (solidLoop s) ⊆ stabilisedSurface ∧
    ∀ i, Disjoint (range (stabilisedAlpha i)) (range (solidLoop s)) := by
  have h := solidLoop_spec.1 s
  refine ⟨h.1, range_subset_iff.2 fun u => (mem_stabilisedSurface_far ?_).2 (h.2 ⟨u, rfl⟩),
    fun i => disjoint_right.2 ?_⟩
  · linarith [far_solidLoop s u]
  · rintro _ ⟨u, rfl⟩ h'
    linarith [far_solidLoop s u, ((mem_range_alpha _).1 (mem_iUnion.2 ⟨i, h'⟩)).1]

/-- The rim of an embedded disc is an embedded circle. -/
theorem isEmbedding_rim {F : closedBall (0 : ℂ) 1 → Space} (hF : IsEmbedding F) {f : Circle → Space}
    (h : ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = f u) : IsEmbedding f := by
  have h1 : IsEmbedding fun u : Circle => (u : ℂ) := IsEmbedding.subtypeVal
  have h2 := hF.comp (h1.codRestrict (closedBall 0 1)
    fun u => mem_closedBall_zero_iff.2 (Circle.norm_coe u).le)
  convert h2 using 1
  exact funext fun u => (h _ u rfl).symm

/-- The α-circle is embedded in the surface, off the chart. -/
theorem stabilisedAlpha_spec (i : Fin 1) : IsEmbedding (stabilisedAlpha i) ∧
    range (stabilisedAlpha i) ⊆ stabilisedSurface \ (↑) '' stabilisedChart.source := by
  obtain ⟨h1, h2, -, h3, h4⟩ := tunnelDisc_spec
  refine ⟨isEmbedding_rim h1 (h4 i), range_subset_iff.2 fun u => ?_⟩
  have hu := Circle.norm_coe u
  rw [← h4 i ⟨u, mem_closedBall_zero_iff.2 hu.le⟩ u rfl]
  refine ⟨⟨h2 ⟨_, rfl⟩, (h3 _).2 hu⟩, ?_⟩
  rintro ⟨x, hx, hxu⟩
  have h5 := (near_tunnel (p := x) (by rw [hxu, norm_tunnelDisc, hu]; norm_num)).1
  linarith [(stabilisedChart_spec.2.2 x hx).1]

/-- The β-circles are embedded in the surface, off the chart, and disjoint. -/
theorem stabilisedBeta_spec : (∀ j, IsEmbedding (stabilisedBeta j) ∧
      range (stabilisedBeta j) ⊆ stabilisedSurface \ (↑) '' stabilisedChart.source) ∧
    Pairwise fun j j' => Disjoint (range (stabilisedBeta j)) (range (stabilisedBeta j')) := by
  have h01 : Disjoint (range (stabilisedBeta 0)) (range (stabilisedBeta 1)) :=
    disjoint_left.2 fun p h h' => by
      have h1 := ((mem_range_beta_zero p).1 h).2
      rw [((mem_range_beta_one p).1 h').2.1] at h1
      have h2 := congrArg (fun z : Circle => (z : ℂ).re) h1
      norm_num at h2
  refine ⟨fun j => ?_, fun j j' h => ?_⟩
  · obtain ⟨F, h1, -, -, h2⟩ := stabilised_upper_bounds j
    refine ⟨isEmbedding_rim h1 h2, fun p hp => ?_⟩
    obtain ⟨h3, h4⟩ := (mem_stabilisedB p).1 (mem_iUnion.2 ⟨j, hp⟩)
    refine ⟨h3, ?_⟩
    rintro ⟨x, hx, rfl⟩
    obtain ⟨h5, h6⟩ := stabilisedChart_spec.2.2 x hx
    rcases h4 with h4 | ⟨-, h4⟩
    · rw [h4] at h6
      norm_num at h6
    · linarith
  · fin_cases j <;> fin_cases j' <;> first | exact (h rfl).elim | exact h01 | exact h01.symm

/-- Neither the β-circles nor the α-circle and the loops separate the surface without the disc. -/
theorem stabilised_connected :
    IsConnected ((stabilisedSurface \
      (fun x => ((stabilisedChart.symm x : stabilisedSurface) : Space)) '' ball 0 (1 / 2)) \
        stabilisedB) ∧
    IsConnected ((stabilisedSurface \
      (fun x => ((stabilisedChart.symm x : stabilisedSurface) : Space)) '' ball 0 (1 / 2)) \
        stabilisedA) := by
  obtain ⟨h1, h2, h3⟩ := stabilisedChart_spec
  refine ⟨isConnected_sdiff_halfDisc h1 isConnected_sdiff_stabilisedB
      (Or.inl ⟨?_, fun x hx h => ?_⟩),
    isConnected_sdiff_halfDisc h1 isConnected_sdiff_stabilisedA (Or.inr ?_)⟩
  · exact isClosed_iUnion_of_finite fun j =>
      (isCompact_range (stabilisedBeta_spec.1 j).1.continuous).isClosed
  · obtain ⟨j, hj⟩ := mem_iUnion.1 h
    exact ((stabilisedBeta_spec.1 j).2 hj).2 ⟨x, hx, rfl⟩
  · intro z hz
    obtain ⟨h4, h5⟩ := isCrossingChart_stabilisedChart.2.2 z hz
    have h6 := (h3 _ (stabilisedChart.map_target (h1.ge hz))).1
    rw [← h4, ← h5, mem_stabilisedA, or_iff_right fun h => ?_, Fin.exists_fin_two]
    linarith [(near_tunnel (h.1.trans_lt (by norm_num))).1]

end

end BorderedFloer.BorderedDiagramTest
