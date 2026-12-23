/-
The parts of a surface cut along some of the curves of a crossing pair.
-/
import Canon.Lemmas.FloerAnalysis.NICE.CellsRegionBoundary
import Canon.Lemmas.FloerAnalysis.NICE.ModelEmbedded
import Canon.Lemmas.Sutured.Decomposition.Layout

/-!
# Parts of a surface cut along curves of a pair

A part of the surface cut along some curves that comes close to one point of such a curve comes
close to all of it, as long as no other of these curves is in the way.  A set of corners that is
closed along the regions and across the edges and crossings that are off the cut fills the parts
it meets.

## Main results

* `Sutured.Nice.range_subset_closure`: the part comes close to the whole curve.
* `Sutured.Nice.subset_closure_of_closed`: the corners fill the part.
-/

noncomputable section

open Set Filter Metric Topology HeegaardFloer HeegaardFloer.CurveFamily
open FloerAnalysis.Cells FloerAnalysis.Cells.CurvePair

namespace Sutured.Nice

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  (P : CurvePair S d)

/-- A chart about a point of a family in which the family is a line. -/
theorem exists_line_chart (c : Bool) (i : Fin d) (θ : ℝ) :
    ∃ (χ : OpenPartialHomeomorph S ℂ) (L : ℂ →L[ℝ] ℝ) (w : ℂ),
      χ.target = ball 0 1 ∧ χ.symm 0 = P.path c i θ ∧ L w = 1 ∧
        ∀ z ∈ ball (0 : ℂ) 1, χ.symm z ∈ P.union c ↔ L z = 0 := by
  by_cases h : P.path c i θ ∈ P.crossings
  · set F := P.frame ⟨_, h⟩
    cases c
    · exact ⟨F.chart, Complex.imCLM, Complex.I, F.target_eq, F.symm_zero, by simp,
        fun z hz => (F.mem_union_iff z hz).1⟩
    · exact ⟨F.chart, Complex.reCLM, 1, F.target_eq, F.symm_zero, by simp,
        fun z hz => (F.mem_union_iff z hz).2⟩
  · obtain ⟨χ, ρ, -, -, htgt, h0, -, hmem⟩ :=
      P.exists_edge_chart (mt P.path_mem_crossings_iff.2 h)
    exact ⟨χ, Complex.imCLM, Complex.I, htgt, h0, by simp, fun z hz => (hmem z hz).1⟩

/-- Inside any neighbourhood a point of a curve has one in which the curve has two connected
sides, each coming close to every point of the curve there. -/
theorem exists_two_sides (c : Bool) (i : Fin d) (θ : ℝ) {N : Set S}
    (hN : N ∈ 𝓝 (P.path c i θ)) :
    ∃ W : Set S, IsOpen W ∧ P.path c i θ ∈ W ∧ ∃ H : Bool → Set S,
      (∀ v, IsPreconnected (H v) ∧ H v ⊆ N ∧ Disjoint (H v) (range (P.curve c i)) ∧
        W ∩ range (P.curve c i) ⊆ closure (H v)) ∧
      W \ range (P.curve c i) ⊆ H true ∪ H false := by
  obtain ⟨χ, L, w, htgt, h0, hw, hline⟩ := exists_line_chart P c i θ
  obtain ⟨N', hN', harc⟩ := P.exists_nhd_arc c i θ one_pos
  have h00 : (0 : ℂ) ∈ χ.target := htgt ▸ mem_ball_self one_pos
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 (inter_mem (χ.open_target.mem_nhds h00)
    ((χ.continuousAt_symm h00).preimage_mem_nhds (h0.symm ▸ inter_mem hN hN')))
  have hball : ∀ z ∈ ball (0 : ℂ) r, (χ.symm z ∈ range (P.curve c i) ↔ L z = 0) := fun z hz => by
    obtain ⟨hzt, -, hzN'⟩ := hsub hz
    rw [← hline z (htgt ▸ hzt)]
    refine ⟨fun ⟨t, ht⟩ => mem_iUnion.2 ⟨i, t, ht⟩, fun hu => ?_⟩
    obtain ⟨u, -, hu'⟩ := harc _ ⟨hzN', hu⟩
    exact ⟨_, hu'.symm⟩
  refine ⟨χ.symm '' ball 0 r,
    χ.isOpen_image_symm_of_subset_target isOpen_ball fun z hz => (hsub hz).1,
    ⟨0, mem_ball_self hr, h0⟩,
    fun v => χ.symm '' {z | z ∈ ball (0 : ℂ) r ∧ 0 < sgn v * L z}, fun v => ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · refine Convex.isPreconnected ?_ |>.image _ (χ.continuousOn_symm.mono fun z hz => (hsub hz.1).1)
    exact (convex_ball 0 r).inter (convex_halfSpace_gt
      (f := fun z => sgn v * L z)
      ⟨fun a b => by simp [mul_add],
        fun a b => by rw [map_smul, smul_eq_mul, smul_eq_mul, mul_left_comm]⟩ 0)
  · rintro _ ⟨z, hz, rfl⟩
    exact (hsub hz.1).2.1
  · rw [disjoint_left]
    rintro _ ⟨z, ⟨hz, hpos⟩, rfl⟩ h
    rw [(hball z hz).1 h, mul_zero] at hpos
    exact lt_irrefl _ hpos
  · rintro _ ⟨⟨z, hz, rfl⟩, hzr⟩
    have hz0 := (hball z hz).1 hzr
    refine mem_closure_image ((χ.continuousAt_symm (hsub hz).1)) ?_
    have hlim : Tendsto (fun t : ℝ => z + (t * sgn v : ℝ) • w) (𝓝[>] 0) (𝓝 z) :=
      tendsto_nhdsWithin_of_tendsto_nhds
        ((by fun_prop : Continuous fun t : ℝ => z + (t * sgn v : ℝ) • w).tendsto' 0 z (by simp))
    refine mem_closure_of_tendsto hlim ?_
    filter_upwards [hlim.eventually (isOpen_ball.mem_nhds hz),
      eventually_mem_nhdsWithin] with t ht htp
    refine ⟨ht, ?_⟩
    rw [map_add, map_smul, hz0, hw, zero_add, smul_eq_mul, mul_one, mul_left_comm, sgn_mul_self,
      mul_one]
    exact htp
  · rintro _ ⟨⟨z, hz, rfl⟩, hzr⟩
    have hne : L z ≠ 0 := fun h => hzr ((hball z hz).2 h)
    obtain ⟨v, hv⟩ := exists_sgn_mul_pos hne
    cases v
    exacts [Or.inr ⟨z, ⟨hz, hv⟩, rfl⟩, Or.inl ⟨z, ⟨hz, hv⟩, rfl⟩]

/-- A part of the complement of a cut that comes close to a curve of the cut comes close to all
of it, if near the points where it does the cut is this curve alone. -/
theorem range_subset_closure {O : Set S} {q : S} {c : Bool} {i : Fin d}
    (hO : Disjoint O (range (P.curve c i)))
    (hnear : ∀ θ, P.path c i θ ∈ closure (connectedComponentIn O q) →
      ∀ᶠ r in 𝓝 (P.path c i θ), r ∉ range (P.curve c i) → r ∈ O)
    {θ : ℝ} (hθ : P.path c i θ ∈ closure (connectedComponentIn O q)) :
    range (P.curve c i) ⊆ closure (connectedComponentIn O q) := by
  set K := connectedComponentIn O q
  have hclopen : IsClopen (P.path c i ⁻¹' closure K) := by
    refine ⟨isClosed_closure.preimage (P.continuous_path c i), ?_⟩
    rw [isOpen_iff_mem_nhds]
    intro φ hφ
    obtain ⟨W, hW, hφW, H, hH, hcov⟩ := exists_two_sides P c i φ (hnear φ hφ)
    obtain ⟨r, hrW, hrK⟩ := mem_closure_iff.1 hφ W hW hφW
    have hr : r ∉ range (P.curve c i) :=
      disjoint_left.1 hO (connectedComponentIn_subset _ _ hrK)
    obtain ⟨v, hv⟩ : ∃ v, r ∈ H v := (hcov ⟨hrW, hr⟩).elim (⟨true, ·⟩) (⟨false, ·⟩)
    obtain ⟨hpre, hN, hdis, hcl⟩ := hH v
    have hHK : H v ⊆ K := by
      have h := hpre.subset_connectedComponentIn hv fun x hx => hN hx (disjoint_left.1 hdis hx)
      rwa [← connectedComponentIn_eq hrK] at h
    filter_upwards [(P.continuous_path c i).continuousAt.preimage_mem_nhds (hW.mem_nhds hφW)]
      with ψ hψ
    exact closure_mono hHK (hcl ⟨hψ, mem_range_self _⟩)
  have huniv := hclopen.eq_univ ⟨θ, hθ⟩
  rintro _ ⟨t, rfl⟩
  obtain ⟨φ, rfl⟩ := Circle.exp_surjective t
  exact huniv.ge (mem_univ φ)

/-- Every point is close to the regions of the points off the curves near it. -/
theorem eventually_mem_closure_regionOf (y : S) :
    ∀ᶠ q in 𝓝 y, q ∈ P.off → y ∈ closure (P.regionOf q) := by
  by_cases hoff : y ∈ P.off
  · filter_upwards [(P.isOpen_regionOf y).mem_nhds (mem_connectedComponentIn hoff)] with q hq _
    rw [CurvePair.regionOf, ← connectedComponentIn_eq hq]
    exact subset_closure (mem_connectedComponentIn hoff)
  · obtain ⟨T⟩ := P.nonempty_star (y := y) (by
      rw [P.mem_off_iff, not_forall] at hoff
      obtain ⟨c, hc⟩ := hoff
      cases c
      exacts [Or.inl (not_not.1 hc), Or.inr (not_not.1 hc)])
    filter_upwards [T.chart.open_source.mem_nhds T.mem_source] with q hq hqo
    have hz : T.chart q ∈ ball (0 : ℂ) 1 := T.target_eq ▸ T.chart.map_source hq
    obtain ⟨p, hp, hzp⟩ := (T.mem_off_iff _ hz).1 (by rwa [T.chart.left_inv hq])
    have hH : T.chart.symm '' p.1 ⊆ P.off := by
      rintro _ ⟨w, hw, rfl⟩
      exact (T.mem_off_iff w (T.subset_ball p hp hw)).2 ⟨p, hp, hw⟩
    have hpre := (T.convex_fst p hp).isPreconnected.image _
      (T.chart.continuousOn_symm.mono fun w hw => T.mem_target (T.subset_ball p hp hw))
    refine closure_mono (hpre.subset_connectedComponentIn
      ⟨_, hzp, T.chart.left_inv hq⟩ hH) ?_
    exact mem_of_eq_of_mem T.symm_zero.symm (mem_closure_image
      (T.chart.continuousAt_symm (T.mem_target (mem_ball_self one_pos))) (T.zero_mem_closure p hp))

/-- A crossing is close to the region of each of its corners. -/
theorem mem_closure_cornerRegion (e : P.Dart) : (e.1 : S) ∈ closure (P.cornerRegion e) := by
  set F := P.frame e.1
  refine closure_mono (P.quarter_subset_cornerRegion e) ?_
  refine mem_of_eq_of_mem F.symm_zero.symm
    (mem_closure_image (F.chart.continuousAt_symm (by simp [F.target_eq])) ?_)
  set m := (1 + Complex.I) / 2 * dir e.2 with hm'
  have hm : m ∈ sector e.2 := FloerAnalysis.CornerChart.middle_mem_sector e.2
  have hlim : Tendsto (fun t : ℝ => (t : ℂ) * m) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds
      ((by fun_prop : Continuous fun t : ℝ => (t : ℂ) * m).tendsto' 0 0 (by simp))
  refine mem_closure_of_tendsto hlim ?_
  obtain ⟨hb, hre, him⟩ := mem_sector_iff_dir.1 hm
  filter_upwards [hlim.eventually (isOpen_ball.mem_nhds (mem_ball_self one_pos)),
    eventually_mem_nhdsWithin] with t ht htp
  refine mem_sector_iff_dir.2 ⟨ht, ?_, ?_⟩
  · rw [mul_left_comm, Complex.re_ofReal_mul]; exact mul_pos htp hre
  · rw [mul_left_comm, Complex.im_ofReal_mul]; exact mul_pos htp him

variable [CompactSpace S] {T : Set P.Dart} {O : Set S}

/-- A set of disc corners, closed along the regions and across the edges and crossings in `O`,
fills each part of `O` that it meets. -/
theorem subset_closure_of_closed
    (hdisc : ∀ e ∈ T, Nonempty (P.cornerRegion e ≃ₜ ball (0 : ℂ) 1))
    (hface : ∀ e ∈ T, ∀ a ∈ P.face e, a ∈ T)
    (hedge : ∀ e ∈ T, ∀ c i θ v, P.Covers e c i θ v → P.path c i θ ∈ O → P.flipDart e ∈ T)
    (hvert : ∀ e ∈ T, (e.1 : S) ∈ O → ∀ j, (e.1, j) ∈ T)
    {e : P.Dart} (he : e ∈ T) (heO : P.cornerPoint e ∈ O) :
    connectedComponentIn O (P.cornerPoint e) ⊆ ⋃ a ∈ T, closure (P.cornerRegion a) := by
  classical
  set C := ⋃ a ∈ T, closure (P.cornerRegion a)
  have hC : IsClosed C := (Set.toFinite T).isClosed_biUnion fun _ _ => isClosed_closure
  have hsub : ∀ a ∈ T, P.cornerRegion a ⊆ C :=
    fun a ha => subset_closure.trans (subset_biUnion_of_mem (u := fun a => closure _) ha)
  have hint : ∀ y ∈ O, y ∈ C → ∀ᶠ r in 𝓝 y, r ∈ C := by
    intro y hyO hy
    obtain ⟨a, ha, hya⟩ := mem_iUnion₂.1 hy
    by_cases hoff : y ∈ P.off
    · by_cases hin : y ∈ P.cornerRegion a
      · filter_upwards [(P.isOpen_regionOf _).mem_nhds hin] with r hr using hsub a ha hr
      · rcases P.mem_union_of_mem_closure_regionOf hya hin with h | h
        exacts [absurd h (P.mem_off_iff.1 hoff false), absurd h (P.mem_off_iff.1 hoff true)]
    · -- near the point it is enough to cover the points off the curves
      suffices h : ∀ᶠ r in 𝓝 y, r ∈ P.off → r ∈ C by
        obtain ⟨W, hW, hWo, hyW⟩ := eventually_nhds_iff.1 h
        filter_upwards [hWo.mem_nhds hyW] with r hr
        exact closure_minimal (fun x hx => hW x hx.1 hx.2) hC
          (P.dense_off.open_subset_closure_inter hWo hr)
      have hfr : y ∈ frontier (P.cornerRegion a) := by
        rw [CurvePair.cornerRegion, (P.isOpen_regionOf _).frontier_eq]
        exact ⟨hya, fun h => hoff (connectedComponentIn_subset _ _ h)⟩
      by_cases hcr : y ∈ P.crossings
      · obtain ⟨j, hj⟩ := P.exists_corner_of_mem_frontier (p := ⟨y, hcr⟩) hya
        have hjT : (⟨y, hcr⟩, j) ∈ T :=
          hface a ha _ (P.sameCycle_of_isDisc (x := P.cornerPoint a) (hdisc a ha) rfl hj)
        set F := P.frame ⟨y, hcr⟩
        have hN : F.chart.symm '' ball 0 1 ∈ 𝓝 y :=
          (F.chart.isOpen_image_symm_of_subset_target isOpen_ball F.target_eq.ge).mem_nhds
            ⟨0, mem_ball_self one_pos, F.symm_zero⟩
        filter_upwards [hN] with r ⟨z, hz, hzr⟩ hro
        subst hzr
        rw [P.mem_off_iff, Bool.forall_bool] at hro
        obtain ⟨k, hk⟩ := Manifold3.exists_mem_sector (mem_ball_zero_iff.1 hz)
          (fun h => hro.2 ((F.mem_union_iff z hz).2.2 h))
          (fun h => hro.1 ((F.mem_union_iff z hz).1.2 h))
        exact hsub _ (hvert _ hjT hyO k) (P.quarter_subset_cornerRegion (_, k) ⟨z, hk, rfl⟩)
      · obtain ⟨c, hyc⟩ : ∃ c, y ∈ P.union c := by
          rw [P.mem_off_iff, not_forall] at hoff
          exact hoff.imp fun _ => not_not.1
        obtain ⟨i, θ, rfl⟩ := P.exists_path_eq hyc
        obtain ⟨v, -, b, hb, hcov⟩ := P.exists_side_of_mem_frontier (hdisc a ha) hcr hfr
        have hbT := hface a ha b hb
        have hb'T := hedge b hbT c i θ v hcov hyO
        filter_upwards [hcov.eventually_regionOf_eq hcr] with r hr hro
        have hmem : r ∈ P.regionOf r := mem_connectedComponentIn hro
        rcases hr hro with h | h
        exacts [hsub b hbT (h ▸ hmem), hsub _ hb'T (h ▸ hmem)]
  refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset isOpen_interior
    ⟨_, mem_connectedComponentIn heO, mem_interior_iff_mem_nhds.2 (hint _ heO
      (hsub e he (mem_connectedComponentIn (P.cornerPoint_mem_off e))))⟩ ?_
    |>.trans interior_subset
  rintro y ⟨hy, hyK⟩
  exact mem_interior_iff_mem_nhds.2 (hint y (connectedComponentIn_subset _ _ hyK)
    (closure_minimal interior_subset hC hy))

end Sutured.Nice
