/-
The figure of a ribbon graph in a bordism is determined outside a finite set.
-/
import Canon.Lemmas.CGP.CylinderFigure
import Canon.Lemmas.CGP.GraphCollar
import Canon.Lemmas.CGP.DiffeomorphicEquivalence

/-!
# The figure of a graph is determined outside finitely many points

The ribbons of a ribbon graph are smooth: at each point their direction and their framing are
limits of those at the nearby points.  So two ribbon graphs in a bordism which have the same
points and whose figures agree outside a finite set of points have the
same ribbons with the same colours, directions and framings everywhere.  This applies to the
seam of a gluing, which the graph meets in finitely many marked points only.

## Main results

* `CGP.CobordismGraph.figure_fst_subset`: an inclusion of figures outside a finite set of common
  points holds everywhere.
* `CGP.CobordismGraph.figure_fst_eq_of_finite`: the coloured points of the figure are
  determined outside a finite set.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open BordismB QuantumGroup.UnrolledSl2 RibbonGraphB Set Filter Manifold

noncomputable section

namespace CGP

namespace CobordismGraph

/-- Limits of the coefficients in the frames of two ribbons. -/
private theorem exists_coefficients {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a b c : ℕ → ℝ} {u m : ℕ → E} {u₀ m₀ L M : E} {o : ℝ} (ho : |o| = 1)
    (ha : ∀ᶠ n in atTop, 0 < a n) (hb : ∀ᶠ n in atTop, 0 < b n)
    (hu : Tendsto u atTop (𝓝 u₀)) (hm : Tendsto m atTop (𝓝 m₀))
    (hL : Tendsto (fun n => (a n * o) • u n) atTop (𝓝 L))
    (hM : Tendsto (fun n => b n • m n + c n • u n) atTop (𝓝 M))
    (hum : LinearIndependent ℝ ![u₀, m₀]) (hLM : LinearIndependent ℝ ![L, M]) :
    ∃ a₀ > (0 : ℝ), ∃ b₀ > (0 : ℝ), ∃ c₀ : ℝ, L = (a₀ * o) • u₀ ∧ M = b₀ • m₀ + c₀ • u₀ := by
  have hum' := LinearIndependent.pair_iff.1 hum
  have hLM' := LinearIndependent.pair_iff.1 hLM
  have hu0 : u₀ ≠ 0 := fun h => one_ne_zero (hum' 1 0 (by simp [h])).1
  have hL0 : L ≠ 0 := fun h => one_ne_zero (hLM' 1 0 (by simp [h])).1
  -- the coefficient of the velocity
  have ha_eq : ∀ᶠ n in atTop, a n = ‖(a n * o) • u n‖ / ‖u n‖ := by
    filter_upwards [ha, hu.eventually_ne hu0] with n hn hun
    rw [norm_smul, Real.norm_eq_abs, abs_mul, ho, mul_one, abs_of_pos hn,
      mul_div_assoc, div_self (norm_ne_zero_iff.2 hun), mul_one]
  have ha₀ : Tendsto a atTop (𝓝 (‖L‖ / ‖u₀‖)) :=
    (hL.norm.div hu.norm (norm_ne_zero_iff.2 hu0)).congr'
      (ha_eq.mono fun n hn => hn.symm)
  set a₀ := ‖L‖ / ‖u₀‖ with ha₀def
  have ha₀pos : 0 < a₀ := div_pos (norm_pos_iff.2 hL0) (norm_pos_iff.2 hu0)
  have hLeq : L = (a₀ * o) • u₀ :=
    tendsto_nhds_unique hL ((ha₀.mul tendsto_const_nhds).smul hu)
  -- the coefficients of the framing
  let w : ℕ → E := fun n => ⟪u n, u n⟫ • m n - ⟪m n, u n⟫ • u n
  set w₀ : E := ⟪u₀, u₀⟫ • m₀ - ⟪m₀, u₀⟫ • u₀ with hw₀
  have hw : Tendsto w atTop (𝓝 w₀) :=
    ((hu.inner hu).smul hm).sub ((hm.inner hu).smul hu)
  have hperp : ∀ x y : E, ⟪x, ⟪x, x⟫ • y - ⟪y, x⟫ • x⟫ = 0 := fun x y => by
    rw [inner_sub_right, inner_smul_right, inner_smul_right, real_inner_comm x y]
    ring
  have huu : ⟪u₀, u₀⟫ ≠ 0 := inner_self_eq_zero.not.2 hu0
  have hw0 : w₀ ≠ 0 := fun h => huu (by
    have h' : (-⟪m₀, u₀⟫) • u₀ + ⟪u₀, u₀⟫ • m₀ = 0 := by
      rw [← h, hw₀]
      module
    exact (hum' _ _ h').2)
  have hmw : ⟪m₀, w₀⟫ ≠ 0 := by
    intro h
    refine hw0 (inner_self_eq_zero.1 (?_ : ⟪w₀, w₀⟫ = 0))
    nth_rewrite 1 [hw₀]
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, h,
      show ⟪u₀, w₀⟫ = 0 from hperp u₀ m₀]
    ring
  have hb_eq : ∀ᶠ n in atTop,
      ⟪b n • m n + c n • u n, w n⟫ / ⟪m n, w n⟫ = b n := by
    filter_upwards [(hm.inner hw).eventually_ne hmw] with n hn
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
      show ⟪u n, w n⟫ = 0 from hperp _ _, mul_zero, add_zero, mul_div_assoc, div_self hn,
      mul_one]
  have hb₀ : Tendsto b atTop (𝓝 (⟪M, w₀⟫ / ⟪m₀, w₀⟫)) :=
    ((hM.inner hw).div (hm.inner hw) hmw).congr' hb_eq
  set b₀ := ⟪M, w₀⟫ / ⟪m₀, w₀⟫
  have hc_eq : ∀ᶠ n in atTop,
      (⟪b n • m n + c n • u n, u n⟫ - b n * ⟪m n, u n⟫) / ⟪u n, u n⟫ = c n := by
    filter_upwards [(hu.inner hu).eventually_ne huu] with n hn
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, add_sub_cancel_left,
      mul_div_assoc, div_self hn, mul_one]
  have hc₀ : Tendsto c atTop (𝓝 ((⟪M, u₀⟫ - b₀ * ⟪m₀, u₀⟫) / ⟪u₀, u₀⟫)) :=
    (((hM.inner hu).sub (hb₀.mul (hm.inner hu))).div (hu.inner hu) huu).congr' hc_eq
  set c₀ := (⟪M, u₀⟫ - b₀ * ⟪m₀, u₀⟫) / ⟪u₀, u₀⟫
  have hMeq : M = b₀ • m₀ + c₀ • u₀ :=
    tendsto_nhds_unique hM ((hb₀.smul hm).add (hc₀.smul hu))
  have hb₀nn : 0 ≤ b₀ := ge_of_tendsto hb₀ (hb.mono fun n hn => hn.le)
  refine ⟨a₀, ha₀pos, b₀, hb₀nn.lt_of_ne fun h => ?_, c₀, hLeq, hMeq⟩
  have h' : c₀ • L + (-(a₀ * o)) • M = 0 := by
    rw [hLeq, hMeq, ← h]
    module
  refine mul_ne_zero ha₀pos.ne' (fun h0 => ?_) (neg_eq_zero.1 (hLM' _ _ h').2)
  simp [h0] at ho

variable {r : ℕ} [NeZero r] {S S' : DecoratedSurface r} {W : BordismB S.surface S'.surface}

/-- The embedding of a graph takes no point of the neighbourhood of the drawing to the incoming
end. -/
theorem chart_ne_inEnd (T : CobordismGraph (S := S) (S' := S') W) (h : T.nhd.Nonempty)
    {z : ℝ × ℝ × ℝ} (hz : z ∈ T.nhd) (y : S.surface.carrier) :
    T.chart h z ≠ W.inEnd y := by
  intro heq
  have hint : (𝓡∂ (2 + 1)).IsInteriorPoint (T.chart h z) :=
    MDifferentiableAt.isInteriorPoint_of_surjective_mfderiv
      (((T.contMDiffOn_chart h).contMDiffAt (T.isOpen_nhd.mem_nhds hz)).mdifferentiableAt
        (by simp))
      (T.bijective_mfderiv_chart h hz).surjective BoundarylessManifold.isInteriorPoint
  have hbd : T.chart h z ∈ (𝓡∂ (2 + 1)).boundary W.carrier := by
    rw [← W.range_boundaryMap]
    exact ⟨Sum.inl y, heq.symm⟩
  exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 hint hbd

/-- The coloured points of the figure of a graph. -/
private theorem mem_figure_fst (T : CobordismGraph (S := S) (S' := S') W)
    {z : Σ x : W.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x ×
      WeightModuleB r} :
    z ∈ T.figure.1 ↔ ∃ h, ∃ ρ, ∃ s ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
      T.diagram.strand ρ s ∈ openCube ∧
      z = ⟨T.chart h (T.diagram.strand ρ s),
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart h) (T.diagram.strand ρ s)
          ((a * outward (T.diagram.graph.dir ρ)) • deriv (T.diagram.strand ρ) s),
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart h) (T.diagram.strand ρ s)
          (b • T.diagram.framing ρ s + c • deriv (T.diagram.strand ρ) s),
        T.diagram.colouring.ribbon ρ⟩ := by
  have hfig1 : T.figure.1 = ⋃ h, (ManifoldFigure.ofChart (T.chart h)
      ({z ∈ T.diagram.figure.1 | z.1 ∈ openCube}, T.diagram.figure.2)).1 := by
    show (⨆ h, ManifoldFigure.ofChart (T.chart h)
      ({z ∈ T.diagram.figure.1 | z.1 ∈ openCube}, T.diagram.figure.2)).1 = _
    rw [Prod.fst_iSup, Set.iSup_eq_iUnion]
  rw [hfig1, mem_iUnion]
  refine exists_congr fun h => ⟨?_, ?_⟩
  · rintro ⟨z₀, ⟨⟨ρ, s, hs, a, ha, b, hb, c, rfl⟩, hcube⟩, rfl⟩
    exact ⟨ρ, s, hs, a, ha, b, hb, c, hcube, rfl⟩
  · rintro ⟨ρ, s, hs, a, ha, b, hb, c, hcube, rfl⟩
    exact ⟨_, ⟨⟨ρ, s, hs, a, ha, b, hb, c, rfl⟩, hcube⟩, rfl⟩

/-- The embedding read in the chart at a point. -/
private theorem chart_read (T : CobordismGraph (S := S) (S' := S') W) (h : T.nhd.Nonempty)
    {x : W.carrier} {z : ℝ × ℝ × ℝ} (hz : z ∈ T.nhd)
    (hzx : T.chart h z ∈ (chartAt (EuclideanHalfSpace (2 + 1)) x).source) :
    ContDiffAt ℝ ∞ (extChartAt (𝓡∂ (2 + 1)) x ∘ T.chart h) z ∧ ∀ v,
      fderiv ℝ (extChartAt (𝓡∂ (2 + 1)) x ∘ T.chart h) z v =
        mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 1))) (extChartAt (𝓡∂ (2 + 1)) x)
          (T.chart h z) (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart h) z v) := by
  have h1 := (T.contMDiffOn_chart h).contMDiffAt (T.isOpen_nhd.mem_nhds hz)
  have h2 : ContMDiffAt (𝓡∂ (2 + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 1))) ∞
      (extChartAt (𝓡∂ (2 + 1)) x) (T.chart h z) := contMDiffAt_extChartAt' hzx
  refine ⟨contMDiffAt_iff_contDiffAt.1 (h2.comp z h1), fun v => ?_⟩
  rw [← mfderiv_eq_fderiv, mfderiv_comp z (h2.mdifferentiableAt (by simp))
    (h1.mdifferentiableAt (by simp))]
  rfl

/-- The coloured points of the figure of `T` are among those of `T'`, when the points of `T` in a
finite set are points of `T'` and outside this set the figure of `T` is in that of `T'`. -/
theorem figure_fst_subset (T T' : CobordismGraph (S := S) (S' := S') W)
    {F : Set W.carrier} (hF : F.Finite) (hsupp : T.support ∩ F ⊆ T'.support)
    (hfig : {z ∈ T.figure.1 | z.1 ∉ F} ⊆ T'.figure.1) : T.figure.1 ⊆ T'.figure.1 := by
  intro z hz
  by_cases hzF : z.1 ∉ F
  · exact hfig ⟨hz, hzF⟩
  replace hzF := not_not.1 hzF
  obtain ⟨h, ρ, s, hs, a, ha, b, hb, c, hcube, rfl⟩ := T.mem_figure_fst.1 hz
  set q := T.diagram.strand ρ s with hq
  set x := T.chart h q with hx
  have hqN : q ∈ T.nhd :=
    T.support_subset_nhd ⟨Or.inl (mem_iUnion.2 ⟨ρ, s, hs, rfl⟩), hcube⟩
  have hxs : x ∈ T.support := Or.inl (Or.inl (mem_iUnion.2
    ⟨h, q, ⟨Or.inl (mem_iUnion.2 ⟨ρ, s, hs, rfl⟩), hcube⟩, rfl⟩))
  -- the point on the other graph
  obtain ⟨h', q', ⟨hq's, hq'c⟩, hq'x⟩ : ∃ h' q',
      q' ∈ T'.diagram.support ∩ openCube ∧ T'.chart h' q' = x := by
    rcases hsupp ⟨hxs, hzF⟩ with (h0 | ⟨y, -, hy⟩) | ⟨y, -, hy⟩
    · simpa [mem_iUnion] using h0
    · exact absurd hy.symm (T.chart_ne_inEnd h hqN y)
    · exact absurd hy.symm (T.chart_ne_outEnd h hqN y)
  have hq'N : q' ∈ T'.nhd := T'.support_subset_nhd ⟨hq's, hq'c⟩
  -- the charts read in the chart at `x`
  set e := extChartAt (𝓡∂ (2 + 1)) x with he
  have hxsrc : x ∈ (chartAt (EuclideanHalfSpace (2 + 1)) x).source :=
    mem_chart_source _ x
  have hinje : Function.Injective (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 1)))
      e x) := (isInvertible_mfderiv_extChartAt (mem_extChartAt_source x)).injective
  obtain ⟨hΦ, hdΦ⟩ := T.chart_read h hqN (x := x) hxsrc
  obtain ⟨hΦ', hdΦ'⟩ := T'.chart_read h' hq'N (x := x) (hq'x ▸ hxsrc)
  have hΦinj : Function.Injective (fderiv ℝ (e ∘ T.chart h) q) := fun v w hvw => by
    rw [hdΦ, hdΦ] at hvw
    exact (T.bijective_mfderiv_chart h hqN).injective (hinje hvw)
  have hΦ'inj : Function.Injective (fderiv ℝ (e ∘ T'.chart h') q') := fun v w hvw => by
    rw [hdΦ', hdΦ', hq'x] at hvw
    exact (T'.bijective_mfderiv_chart h' hq'N).injective (hinje hvw)
  have hΦ'surj : (fderiv ℝ (e ∘ T'.chart h') q').range = ⊤ := by
    refine LinearMap.range_eq_top.2 ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      ?_).1 hΦ'inj)
    simp
  -- parameters near `s`
  let δ : ℕ → ℝ := fun n => ((n : ℝ) + 2)⁻¹
  have hδ : ∀ n, 0 < δ n ∧ δ n < 1 := fun n =>
    ⟨by positivity, inv_lt_one_of_one_lt₀ (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])⟩
  have hδ0 : Tendsto δ atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let t : ℕ → ℝ := fun n => if s < 1 then s + (1 - s) * δ n else 1 - δ n
  have ht : ∀ n, t n ∈ Icc (0 : ℝ) 1 ∧ t n ≠ s := fun n => by
    obtain ⟨h1, h2⟩ := hδ n
    simp only [t]
    split_ifs with hs1
    · exact ⟨⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩, by nlinarith⟩
    · have : s = 1 := le_antisymm hs.2 (not_lt.1 hs1)
      exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  have htlim : Tendsto t atTop (𝓝 s) := by
    simp only [t]
    split_ifs with hs1
    · simpa using tendsto_const_nhds.add (hδ0.const_mul (1 - s))
    · have : s = 1 := le_antisymm hs.2 (not_lt.1 hs1)
      simpa [this] using tendsto_const_nhds.sub hδ0
  have hqlim : Tendsto (fun n => T.diagram.strand ρ (t n)) atTop (𝓝 q) :=
    ((T.diagram.strand_contDiff ρ).continuous.tendsto s).comp htlim
  have hcube' : ∀ᶠ n in atTop, T.diagram.strand ρ (t n) ∈ openCube :=
    hqlim (((isOpen_Ioo.prod isOpen_Ioo).preimage (continuous_fst.prodMk
      (continuous_fst.comp continuous_snd))).inter
      (isOpen_Ioo.preimage (continuous_snd.comp continuous_snd)) |>.mem_nhds hcube)
  have hN : ∀ᶠ n in atTop, T.diagram.strand ρ (t n) ∈ T.nhd :=
    hqlim (T.isOpen_nhd.mem_nhds hqN)
  have hxlim : Tendsto (fun n => T.chart h (T.diagram.strand ρ (t n))) atTop (𝓝 x) :=
    ((T.contMDiffOn_chart h).contMDiffAt (T.isOpen_nhd.mem_nhds hqN)).continuousAt.tendsto.comp
      hqlim
  have hoff : ∀ᶠ n in atTop, T.chart h (T.diagram.strand ρ (t n)) ∉ F := by
    have hclose : ∀ᶠ n in atTop, |t n - s| < 1 := by
      have := (htlim.sub_const s).abs
      rw [sub_self, abs_zero] at this
      exact this (Iio_mem_nhds one_pos)
    filter_upwards [hxlim ((hF.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds
      (fun h0 => h0.2 rfl) : (F \ {x})ᶜ ∈ 𝓝 x), hN, hclose] with n hn hnN hn1 hnF
    have hxn : T.chart h (T.diagram.strand ρ (t n)) = x := by
      by_contra hne
      exact hn ⟨hnF, hne⟩
    obtain ⟨-, heq | ⟨-, habs⟩⟩ := T.diagram.strand_injective ρ ρ (t n) s (ht n).1 hs
      (T.injOn_chart h hnN hqN hxn)
    · exact (ht n).2 heq
    · linarith
  -- the corresponding points of the other graph
  have hsome : ∀ᶠ n in atTop, ∃ (k : Fin T'.diagram.graph.ribbons × ℝ) (a' b' c' : ℝ),
      k.2 ∈ Icc (0 : ℝ) 1 ∧ 0 < a' ∧ 0 < b' ∧ T'.diagram.strand k.1 k.2 ∈ openCube ∧
      (⟨T.chart h (T.diagram.strand ρ (t n)),
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart h) (T.diagram.strand ρ (t n))
          ((a * outward (T.diagram.graph.dir ρ)) • deriv (T.diagram.strand ρ) (t n)),
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart h) (T.diagram.strand ρ (t n))
          (b • T.diagram.framing ρ (t n) + c • deriv (T.diagram.strand ρ) (t n)),
        T.diagram.colouring.ribbon ρ⟩ : Σ x : W.carrier, TangentSpace (𝓡∂ (2 + 1)) x ×
          TangentSpace (𝓡∂ (2 + 1)) x × WeightModuleB r) =
      ⟨T'.chart h' (T'.diagram.strand k.1 k.2),
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T'.chart h') (T'.diagram.strand k.1 k.2)
          ((a' * outward (T'.diagram.graph.dir k.1)) • deriv (T'.diagram.strand k.1) k.2),
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T'.chart h') (T'.diagram.strand k.1 k.2)
          (b' • T'.diagram.framing k.1 k.2 + c' • deriv (T'.diagram.strand k.1) k.2),
        T'.diagram.colouring.ribbon k.1⟩ := by
    filter_upwards [hcube', hoff] with n hc hF'
    obtain ⟨h'', ρ', s', hs', a', ha', b', hb', c', hc', he'⟩ := T'.mem_figure_fst.1 (hfig
      ⟨T.mem_figure_fst.2 ⟨h, ρ, t n, (ht n).1, a, ha, b, hb, c, hc, rfl⟩, hF'⟩)
    exact ⟨(ρ', s'), a', b', c', hs', ha', hb', hc', he'⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hsome
  choose k a' b' c' hk ha' hb' hkc hz' using fun n => hN₀ (n + N₀) (Nat.le_add_left _ _)
  obtain ⟨⟨ρ₀, s₀⟩, hmem₀, σ, hσ, hklim⟩ :=
    ((isCompact_univ (X := Fin T'.diagram.graph.ribbons)).prod
      (isCompact_Icc (a := (0 : ℝ)) (b := 1))).tendsto_subseq (x := k)
      fun n => ⟨trivial, hk n⟩
  -- pass to the subsequence
  set T₀ : ℕ → ℝ := fun n => t (σ n + N₀) with hT₀
  have hshift : Tendsto (fun n => σ n + N₀) atTop atTop :=
    (tendsto_add_atTop_nat N₀).comp hσ.tendsto_atTop
  have hρ₀ : ∀ᶠ n in atTop, (k (σ n)).1 = ρ₀ :=
    ((continuous_fst.tendsto _).comp hklim).eventually
      (mem_of_superset ((isOpen_discrete {ρ₀}).mem_nhds rfl) fun _ hy => hy :
        ∀ᶠ y in 𝓝 ρ₀, y = ρ₀)
  have hq₀ : Tendsto (fun n => T'.diagram.strand ρ₀ (k (σ n)).2) atTop
      (𝓝 (T'.diagram.strand ρ₀ s₀)) :=
    ((T'.diagram.strand_contDiff ρ₀).continuous.tendsto s₀).comp
      ((continuous_snd.tendsto _).comp hklim)
  have hxk : ∀ n, T'.chart h' (T'.diagram.strand (k n).1 (k n).2) =
      T.chart h (T.diagram.strand ρ (t (n + N₀))) := fun n => (congrArg Sigma.fst (hz' n)).symm
  -- the preimages tend to `q'`
  have hq'lim : Tendsto (fun n => T'.diagram.strand ρ₀ (k (σ n)).2) atTop (𝓝 q') := by
    intro V hV
    have hc' := ((T'.contMDiffOn_chart h').contMDiffAt
      (T'.isOpen_nhd.mem_nhds hq'N)).continuousAt
    have hsrc' : T'.chart h' ⁻¹' e.source ∈ 𝓝 q' := hc'.preimage_mem_nhds
      ((isOpen_extChartAt_source x).mem_nhds (by rw [hq'x]; exact mem_extChartAt_source x))
    have hVN : V ∩ (T'.nhd ∩ T'.chart h' ⁻¹' e.source) ∈ 𝓝 q' :=
      inter_mem hV (inter_mem (T'.isOpen_nhd.mem_nhds hq'N) hsrc')
    have himg : (e ∘ T'.chart h') '' (V ∩ (T'.nhd ∩ T'.chart h' ⁻¹' e.source)) ∈ 𝓝 (e x) := by
      have hst := (hΦ'.hasStrictFDerivAt (by simp)).map_nhds_eq_of_surj hΦ'surj
      rw [show e x = (e ∘ T'.chart h') q' by rw [Function.comp_apply, hq'x], ← hst]
      exact image_mem_map hVN
    have hex : Tendsto (fun n => e (T.chart h (T.diagram.strand ρ (T₀ n)))) atTop (𝓝 (e x)) :=
      ((continuousAt_extChartAt x).tendsto.comp hxlim).comp hshift
    have hsrc : ∀ᶠ n in atTop, T.chart h (T.diagram.strand ρ (T₀ n)) ∈ e.source :=
      (hxlim.comp hshift) ((isOpen_extChartAt_source x).mem_nhds (mem_extChartAt_source x))
    rw [mem_map]
    filter_upwards [hex himg, hsrc, hρ₀] with n ⟨q'', ⟨hV'', hN'', hs''⟩, he''⟩ hsn hρn
    have hkN : T'.diagram.strand (k (σ n)).1 (k (σ n)).2 ∈ T'.nhd :=
      T'.support_subset_nhd ⟨Or.inl (mem_iUnion.2 ⟨_, _, hk _, rfl⟩), hkc _⟩
    have h2 : T'.chart h' q'' = T.chart h (T.diagram.strand ρ (T₀ n)) :=
      e.injOn hs'' hsn he''
    rw [mem_preimage, ← hρn, ← T'.injOn_chart h' hN'' hkN (h2.trans (hxk (σ n)).symm)]
    exact hV''
  have hqq : T'.diagram.strand ρ₀ s₀ = q' := tendsto_nhds_unique hq₀ hq'lim
  -- the frames in the chart
  set dΦ := fderiv ℝ (e ∘ T.chart h) with hdΦ0
  set dΦ' := fderiv ℝ (e ∘ T'.chart h') with hdΦ'0
  have hev : ∀ (A : ℝ × ℝ × ℝ → (ℝ × ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1))))
      {p : ℕ → ℝ × ℝ × ℝ} {v : ℕ → ℝ × ℝ × ℝ} {p₀ v₀ : ℝ × ℝ × ℝ}, ContinuousAt A p₀ →
      Tendsto p atTop (𝓝 p₀) → Tendsto v atTop (𝓝 v₀) →
      Tendsto (fun n => A (p n) (v n)) atTop (𝓝 (A p₀ v₀)) := fun A p v p₀ v₀ hA hp hv =>
    ((continuous_fst.clm_apply continuous_snd).tendsto (A p₀, v₀)).comp
      ((hA.tendsto.comp hp).prodMk_nhds hv)
  have hdc : ContinuousAt dΦ q := hΦ.continuousAt_fderiv (by simp)
  have hdc' : ContinuousAt dΦ' q' := hΦ'.continuousAt_fderiv (by simp)
  have hTlim : Tendsto T₀ atTop (𝓝 s) := htlim.comp hshift
  have hvel : Continuous (deriv (T.diagram.strand ρ)) :=
    (T.diagram.strand_contDiff ρ).continuous_deriv (by simp)
  have hfr : Continuous (T.diagram.framing ρ) := (T.diagram.framing_contDiff ρ).continuous
  have hqT : Tendsto (fun n => T.diagram.strand ρ (T₀ n)) atTop (𝓝 q) := hqlim.comp hshift
  have hL := hev dΦ hdc hqT (((hvel.tendsto s).comp hTlim).const_smul
    (a * outward (T.diagram.graph.dir ρ)))
  have hM := hev dΦ hdc hqT ((((hfr.tendsto s).comp hTlim).const_smul b).add
    (((hvel.tendsto s).comp hTlim).const_smul c))
  have hs' : Tendsto (fun n => (k (σ n)).2) atTop (𝓝 s₀) :=
    (continuous_snd.tendsto _).comp hklim
  have hu := hev dΦ' hdc' hq'lim
    ((((T'.diagram.strand_contDiff ρ₀).continuous_deriv (by simp)).tendsto s₀).comp hs')
  have hm := hev dΦ' hdc' hq'lim
    (((T'.diagram.framing_contDiff ρ₀).continuous.tendsto s₀).comp hs')
  have hrel : ∀ᶠ n in atTop,
      dΦ (T.diagram.strand ρ (T₀ n))
          ((a * outward (T.diagram.graph.dir ρ)) • deriv (T.diagram.strand ρ) (T₀ n)) =
        (a' (σ n) * outward (T'.diagram.graph.dir ρ₀)) •
          dΦ' (T'.diagram.strand ρ₀ (k (σ n)).2) (deriv (T'.diagram.strand ρ₀) (k (σ n)).2) ∧
      dΦ (T.diagram.strand ρ (T₀ n))
          (b • T.diagram.framing ρ (T₀ n) + c • deriv (T.diagram.strand ρ) (T₀ n)) =
        b' (σ n) • dΦ' (T'.diagram.strand ρ₀ (k (σ n)).2)
            (T'.diagram.framing ρ₀ (k (σ n)).2) +
          c' (σ n) • dΦ' (T'.diagram.strand ρ₀ (k (σ n)).2)
            (deriv (T'.diagram.strand ρ₀) (k (σ n)).2) ∧
      T.diagram.colouring.ribbon ρ = T'.diagram.colouring.ribbon ρ₀ := by
    filter_upwards [hρ₀, hshift.eventually hN,
      (hxlim.comp hshift) ((chartAt (EuclideanHalfSpace (2 + 1)) x).open_source.mem_nhds hxsrc)]
      with n hρn hnN hsn
    have hkN : T'.diagram.strand (k (σ n)).1 (k (σ n)).2 ∈ T'.nhd :=
      T'.support_subset_nhd ⟨Or.inl (mem_iUnion.2 ⟨_, _, hk _, rfl⟩), hkc _⟩
    obtain ⟨-, hd⟩ := T.chart_read h hnN (x := x) hsn
    obtain ⟨-, hd'⟩ := T'.chart_read h' hkN (x := x) (by rw [hxk]; exact hsn)
    have h0 := congrArg (fun z : Σ x : W.carrier, TangentSpace (𝓡∂ (2 + 1)) x ×
        TangentSpace (𝓡∂ (2 + 1)) x × WeightModuleB r =>
      ((mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 1))) e z.1 z.2.1 :
          EuclideanSpace ℝ (Fin (2 + 1))),
        (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 1))) e z.1 z.2.2.1 :
          EuclideanSpace ℝ (Fin (2 + 1))), z.2.2.2)) (hz' (σ n))
    have h1 := congrArg Prod.fst h0
    have h2 := congrArg (fun w => w.2.1) h0
    have h3 := congrArg (fun w => w.2.2) h0
    clear h0
    rw [← hρn]
    refine ⟨?_, ?_, h3⟩
    · rw [hdΦ'0, ← map_smul]
      exact ((hd _).trans h1).trans (hd' _).symm
    · rw [hdΦ'0, ← map_smul, ← map_smul, ← map_add]
      exact ((hd _).trans h2).trans (hd' _).symm
  obtain ⟨a₀, ha₀, b₀, hb₀, c₀, hLeq, hMeq⟩ := exists_coefficients
    (a := a' ∘ σ) (b := b' ∘ σ) (c := c' ∘ σ)
    (by cases T'.diagram.graph.dir ρ₀ <;> simp [outward] :
      |outward (T'.diagram.graph.dir ρ₀)| = 1)
    (Eventually.of_forall fun n => ha' _) (Eventually.of_forall fun n => hb' _) hu hm
    (hL.congr' (hrel.mono fun n hn => hn.1)) (hM.congr' (hrel.mono fun n hn => hn.2.1))
    (LinearIndependent.pair_iff.2 fun α β h0 => by
      rw [← map_smul, ← map_smul, ← map_add] at h0
      exact LinearIndependent.pair_iff.1 (T'.diagram.framing_independent ρ₀ s₀ hmem₀.2) α β
        (hΦ'inj (h0.trans (map_zero _).symm)))
    (LinearIndependent.pair_iff.2 fun α β h0 => by
      rw [← map_smul, ← map_smul, ← map_add] at h0
      have h1 := hΦinj (h0.trans (map_zero _).symm)
      have h2 := LinearIndependent.pair_iff.1 (T.diagram.framing_independent ρ s hs)
        (α * (a * outward (T.diagram.graph.dir ρ)) + β * c) (β * b)
        (by rw [← h1]; module)
      have hβ : β = 0 := (mul_eq_zero.1 h2.2).resolve_right hb.ne'
      refine ⟨?_, hβ⟩
      have := h2.1
      rw [hβ, zero_mul, add_zero] at this
      refine (mul_eq_zero.1 this).resolve_right (mul_ne_zero ha.ne' ?_)
      cases T.diagram.graph.dir ρ <;> simp [outward])
  obtain ⟨n₀, hn₀⟩ := hrel.exists
  refine T'.mem_figure_fst.2
    ⟨h', ρ₀, s₀, hmem₀.2, a₀, ha₀, b₀, hb₀, c₀, hqq ▸ hq'c, ?_⟩
  rw [hqq, ← hn₀.2.2]
  refine MarkDiscs.figurePoint_ext hq'x.symm (hinje ?_) (hinje ?_) _
  · have e1 := (hdΦ _).symm.trans hLeq
    rw [← map_smul] at e1
    have e2 := e1.trans (hdΦ' _)
    rw [hq'x] at e2
    exact e2
  · have e1 := (hdΦ _).symm.trans hMeq
    rw [← map_smul, ← map_smul, ← map_add] at e1
    have e2 := e1.trans (hdΦ' _)
    rw [hq'x] at e2
    exact e2

/-- **The coloured points of the figure of a graph are determined outside a finite set.**  Two
ribbon graphs in one bordism with the same points, whose figures agree outside a finite set `F`,
have the same coloured points with the same vectors. -/
theorem figure_fst_eq_of_finite (T T' : CobordismGraph (S := S) (S' := S') W)
    {F : Set W.carrier} (hF : F.Finite) (hsupp : T.support = T'.support)
    (hfig : {z ∈ T.figure.1 | z.1 ∉ F} = {z ∈ T'.figure.1 | z.1 ∉ F}) :
    T.figure.1 = T'.figure.1 :=
  (figure_fst_subset T T' hF (inter_subset_left.trans hsupp.subset)
      (hfig.subset.trans fun _ hz => hz.1)).antisymm
    (figure_fst_subset T' T hF (inter_subset_left.trans hsupp.ge)
      (hfig.ge.trans fun _ hz => hz.1))

end CobordismGraph

end CGP
