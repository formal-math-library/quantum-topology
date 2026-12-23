/-
A curve of a bordered diagram at its punctures at east infinity.
-/
import Canon.Lemmas.BorderedFloer.DomainFiniteness
import Canon.Lemmas.BorderedFloer.EmbeddedCurve
import Canon.Lemmas.BorderedFloer.Strips.Setup
import Canon.Lemmas.RiemannSurface.Bordered
import Canon.Lemmas.RiemannSurface.SectorPuncture
import Mathlib.Analysis.Complex.Conformal

/-!
# Curves near the puncture of a bordered diagram

Where the almost complex structure is split, a curve is holomorphic in the chart at the puncture,
and near a boundary puncture with the chord `c` it maps a half disc one to one onto the sector
between the ends of `c`.  So near the puncture the domain of a curve has as multiplicity the
number of its chords that pass the point.  Neither embeddedness nor immersion is used, so all
this holds for simple curves.

## Main results

* `BorderedFloer.EastInfinity.exists_encard_preimage_nhds`: near one puncture.
* `BorderedFloer.EastInfinity.exists_ncard_preimage_near`: all preimages of points near the
  puncture.
* `BorderedFloer.EastInfinity.domain_eq_chordCount`: the domain at the puncture.
* `BorderedFloer.EastInfinity.domain_eq_of_chords_eq`: domains with the same chords agree there.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter HeegaardFloer EuclideanHalfSpace

noncomputable section

namespace BorderedFloer.EastInfinity

/-! ### Half discs at boundary points -/

/-- The coordinate of the model half-plane is continuous. -/
theorem continuous_toComplex : Continuous toComplex := by
  have : toComplex = fun p : EuclideanHalfSpace 2 =>
      ((p.val 1 : ℝ) : ℂ) + ((p.val 0 : ℝ) : ℂ) * Complex.I :=
    funext fun p => Complex.ext (by simp [toComplex]) (by simp [toComplex])
  rw [this]
  fun_prop

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]

/-- A translated half disc in a chart at a boundary point lies in a given neighbourhood, meets
the boundary in its diameter and is a neighbourhood of the point at every radius. -/
theorem exists_halfDisc [IsManifold (𝓡∂ 2) ∞ X] {q : X} (hq : q ∈ (𝓡∂ 2).boundary X) {U : Set X}
    (hU : U ∈ 𝓝 q) :
    ∃ r > (0 : ℝ), ∃ e ∈ atlas (EuclideanHalfSpace 2) X, ∃ x₀ : ℝ,
      let D := Metric.ball (0 : ℂ) r ∩ {z | 0 ≤ z.im}
      let ψ := fun z : ℂ => e.symm (ofComplex (z + x₀))
      ψ 0 = q ∧ (∀ z ∈ D, ofComplex (z + x₀) ∈ e.target) ∧ ContinuousOn ψ D ∧ MapsTo ψ D U ∧
        InjOn ψ D ∧ (∀ z ∈ D, (ψ z ∈ (𝓡∂ 2).boundary X ↔ z.im = 0)) ∧
        ∀ ρ > 0, ρ ≤ r → ψ '' (Metric.ball 0 ρ ∩ {z | 0 ≤ z.im}) ∈ 𝓝 q := by
  set e := chartAt (EuclideanHalfSpace 2) q with he
  have hqe : q ∈ e.source := mem_chart_source _ q
  have hbd : ∀ p ∈ e.source, (p ∈ (𝓡∂ 2).boundary X ↔ (e p).val 0 = 0) := fun p hp => by
    show (𝓡∂ 2).IsBoundaryPoint p ↔ _
    rw [← not_iff_not, ← (𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint,
      (𝓡∂ 2).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas _ q) hp,
      OpenPartialHomeomorph.extend_target, interior_inter,
      ((e.open_target.preimage (𝓡∂ 2).continuous_symm)).interior_eq,
      interior_range_modelWithCornersEuclideanHalfSpace]
    refine ⟨fun h => (show 0 < (e p).val 0 from h.2).ne',
      fun h => ⟨?_, show 0 < (e p).val 0 from lt_of_le_of_ne (e p).2 (Ne.symm h)⟩⟩
    show (𝓡∂ 2).symm ((𝓡∂ 2) (e p)) ∈ e.target
    rw [(𝓡∂ 2).left_inv]
    exact e.map_source hp
  set x₀ := (toComplex (e q)).re
  have hx₀ : (x₀ : ℂ) = toComplex (e q) :=
    Complex.ext rfl (((hbd q hqe).1 hq).symm)
  have hψ0 : ofComplex ((0 : ℂ) + x₀) = e q := by
    rw [zero_add, hx₀, ofComplex_toComplex]
  obtain ⟨r, hr, hrs⟩ : ∃ r > (0 : ℝ), ∀ z ∈ Metric.ball (0 : ℂ) r,
      ofComplex (z + x₀) ∈ e.target ∩ e.symm ⁻¹' interior U := by
    refine Metric.eventually_nhds_iff_ball.1 ?_
    have hc : Continuous fun z : ℂ => ofComplex (z + x₀) :=
      continuous_ofComplex.comp (by fun_prop)
    refine hc.continuousAt.eventually_mem ?_
    show _ ∈ 𝓝 (ofComplex ((0 : ℂ) + x₀))
    rw [hψ0]
    refine (e.symm.isOpen_inter_preimage isOpen_interior).mem_nhds ⟨e.map_source hqe, ?_⟩
    show e.symm (e q) ∈ interior U
    rw [e.left_inv hqe]
    exact mem_interior_iff_mem_nhds.2 hU
  have hinj : InjOn (fun z : ℂ => ofComplex (z + x₀)) {z | 0 ≤ z.im} := fun z hz z' hz' h => by
    have := congrArg toComplex h
    rw [toComplex_ofComplex (by simpa using hz), toComplex_ofComplex (by simpa using hz')] at this
    exact add_right_cancel this
  refine ⟨r, hr, e, chart_mem_atlas _ q, x₀, ?_, fun z hz => (hrs z hz.1).1, ?_,
    fun z hz => interior_subset (hrs z hz.1).2, fun z hz z' hz' h => ?_, fun z hz => ?_,
    fun ρ hρ hρr => ?_⟩
  · simp only [hψ0, e.left_inv hqe]
  · exact e.continuousOn_symm.comp (continuous_ofComplex.comp (by fun_prop)).continuousOn
      fun z hz => (hrs z hz.1).1
  · exact hinj hz.2 hz'.2 (e.symm.injOn (hrs z hz.1).1 (hrs z' hz'.1).1 h)
  · show e.symm (ofComplex (z + x₀)) ∈ (𝓡∂ 2).boundary X ↔ z.im = 0
    rw [hbd _ (e.map_target (hrs z hz.1).1), e.right_inv (hrs z hz.1).1,
      (ofComplex_val (by simpa using hz.2)).1]
    simp
  · have hev : ∀ᶠ p in 𝓝 q, p ∈ e.source ∧ toComplex (e p) - x₀ ∈ Metric.ball (0 : ℂ) ρ := by
      refine (e.open_source.eventually_mem hqe).and ?_
      have hcont : ContinuousAt (fun p => toComplex (e p) - (x₀ : ℂ)) q :=
        (continuous_toComplex.continuousAt.comp (e.continuousAt hqe)).sub continuousAt_const
      exact hcont.eventually_mem (Metric.isOpen_ball.mem_nhds (by simp [← hx₀, hρ]))
    filter_upwards [hev] with p hp
    refine ⟨toComplex (e p) - x₀, ⟨hp.2, ?_⟩, ?_⟩
    · show (0 : ℝ) ≤ (toComplex (e p) - (x₀ : ℂ)).im
      simpa [toComplex] using (e p).2
    · show e.symm (ofComplex (toComplex (e p) - x₀ + x₀)) = p
      rw [sub_add_cancel, ofComplex_toComplex, e.left_inv hp.1]

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-! ### The chart at the puncture -/

/-- An angle in `(-2π, 0]` with the direction of an end is the angle of that end. -/
theorem eq_angle_of_exp_eq {t : ℝ} (ht : t ∈ Ioc (-(2 * π)) 0) {p : Fin (4 * k)}
    (h : Complex.exp ((t : ℂ) * Complex.I) = Complex.exp ((H.angle p : ℂ) * Complex.I)) :
    t = H.angle p := by
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have him : t = H.angle p + m * (2 * π) := by simpa [mul_assoc] using congrArg Complex.im hm
  obtain ⟨h1, h2⟩ := H.angle_spec.2 p
  have hπ := Real.pi_pos
  obtain rfl : m = 0 := by
    by_contra hm0
    rcases lt_or_gt_of_ne hm0 with hneg | hpos
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
      nlinarith [ht.1]
    · have : (1 : ℝ) ≤ m := by exact_mod_cast hpos
      nlinarith [ht.2]
  simpa using him

/-- A point of the chart at the puncture other than the puncture is in polar coordinates. -/
theorem exists_polar {a : H.Surface} (ha : a ∈ H.endChart.source) (hne : a ≠ H.puncture) :
    ∃ (s t : ℝ), s ∈ Ioo 0 1 ∧ t ∈ Ioc (-(2 * π)) 0 ∧
      a = H.endChart.symm ((s : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) ∧
      (a ∉ H.alphaSet → ∀ p, t ≠ H.angle p) := by
  obtain ⟨hsrc, hctr, htgt, -, -⟩ := H.endChart_spec
  have hzt : H.endChart a ∈ Metric.ball (0 : ℂ) 1 := htgt ▸ H.endChart.map_source ha
  set z := H.endChart a with hz
  have hz0 : z ≠ 0 := fun h => hne (H.endChart.injOn ha hsrc (h.trans hctr.symm))
  set t : ℝ := if Complex.arg z ≤ 0 then Complex.arg z else Complex.arg z - 2 * π with ht
  have hte : z = (‖z‖ : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := by
    rw [ht]
    split_ifs with h
    · exact (Complex.norm_mul_exp_arg_mul_I z).symm
    · push_cast
      rw [sub_mul, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one,
        Complex.norm_mul_exp_arg_mul_I]
  refine ⟨‖z‖, t, ⟨norm_pos_iff.2 hz0, by simpa using hzt⟩, ?_,
    by rw [← hte, hz, H.endChart.left_inv ha], fun hA p hp => hA ?_⟩
  · have h1 := Complex.neg_pi_lt_arg z
    have h2 := Complex.arg_le_pi z
    have h3 := Real.pi_pos
    rw [ht]
    split_ifs with h
    · exact ⟨by linarith, h⟩
    · exact ⟨by linarith [not_le.1 h], by linarith⟩
  · refine ((DomainFiniteness.symm_mem_curves_iff H hzt hz0).2 ⟨p, hp ▸ hte⟩).elim
      (fun h => by rwa [hz, H.endChart.left_inv ha] at h) fun h => ?_
    obtain ⟨j, hj⟩ := mem_iUnion.1 h
    exact absurd (H.endChart.map_target (htgt ▸ hzt)) (disjoint_left.1 (H.circle_spec.1 j).2 hj)

/-- In the chart at the puncture the curves lie on the rays of the arcs. -/
theorem exists_angle_of_mem_curves {a : H.Surface} (ha : a ∈ H.endChart.source)
    (hne : a ≠ H.puncture) (hA : a ∈ H.alphaSet ∪ H.betaSet) :
    ∃ p, H.endChart a =
      (‖H.endChart a‖ : ℂ) * Complex.exp ((H.angle p : ℂ) * Complex.I) := by
  obtain ⟨hsrc, hctr, htgt, -, -⟩ := H.endChart_spec
  refine (DomainFiniteness.symm_mem_curves_iff H (htgt ▸ H.endChart.map_source ha) fun h => hne
    (H.endChart.injOn ha hsrc (h.trans hctr.symm))).1 ?_
  rwa [H.endChart.left_inv ha]

/-! ### A curve near one puncture -/

variable {J : H.StructureFamily} {V : Set H.Surface} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ}

/-- Where the structure is split a solution of the equation of the curves is holomorphic in the
chart at the puncture. -/
theorem differentiableAt_endChart_comp_of_eq {U : ℂ → H.Surface} {z : ℂ} {r : ℝ}
    (hsm : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ U z)
    (hJ : ∀ w : ℂ, (J r (U z) w : ℂ) = Complex.I * w)
    (hCR : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U z Complex.I =
      J r (U z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U z (1 : ℂ)))
    (hsrc : U z ∈ H.endChart.source) : DifferentiableAt ℂ (H.endChart ∘ U) z := by
  have hmd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U z := hsm.mdifferentiableAt (by simp)
  set L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U z with hL
  have hd : HasFDerivAt (chartAt ℂ (U z) ∘ U) L z := by
    have := hmd.hasMFDerivAt.2
    simp [writtenInExtChartAt, chartAt_self_eq, ← hL] at this
    exact hasFDerivWithinAt_univ.1 this
  have hI : L Complex.I = Complex.I * L 1 := hCR.trans (hJ _)
  have hmC : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) U z := by
    rw [mdifferentiableAt_iff_target]
    refine ⟨hmd.continuousAt, mdifferentiableAt_iff_differentiableAt.2 ?_⟩
    simp only [extChartAt, OpenPartialHomeomorph.extend, modelWithCornersSelf_partialEquiv,
      PartialEquiv.trans_refl, OpenPartialHomeomorph.toFun_eq_coe]
    exact differentiableAt_complex_iff_differentiableAt_real.2
      ⟨hd.differentiableAt, by rw [hd.fderiv]; exact hI⟩
  exact mdifferentiableAt_iff_differentiableAt.1
    ((H.endChart_spec.2.2.2.1.mdifferentiableAt (H.endChart.open_source.mem_nhds hsrc)).comp z
      hmC)

/-- Where the structure is split the curve is holomorphic in the chart at the puncture. -/
theorem differentiableAt_endChart_comp (hc : Strips.IsSimpleCurve H J x y ρs Pm Pp E u v)
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a ∈ V, ∀ w : ℂ, (J s a w : ℂ) = Complex.I * w)
    {e : OpenPartialHomeomorph X (EuclideanHalfSpace 2)}
    (he : e ∈ atlas (EuclideanHalfSpace 2) X) {z : ℂ} (hz : 0 < z.im)
    (hzt : ofComplex z ∈ e.target) (hP : e.symm (ofComplex z) ∉ Pm ∪ Pp)
    (hV : u (e.symm (ofComplex z)) ∈ V)
    (hsrc : u (e.symm (ofComplex z)) ∈ H.endChart.source) :
    DifferentiableAt ℂ (H.endChart ∘ u ∘ e.symm ∘ ofComplex) z := by
  obtain ⟨hsm, -, hCR⟩ := hc.holomorphic e he
  have hso : IsOpen {w : ℂ | 0 < w.im ∧ ofComplex w ∈ e.target} :=
    (isOpen_lt continuous_const Complex.continuous_im).inter
      (e.open_target.preimage continuous_ofComplex)
  exact differentiableAt_endChart_comp_of_eq (J := J)
    (hsm.contMDiffAt (hso.mem_nhds ⟨hz, hzt⟩)) (hJ _ (hc.strip _ hP) _ hV)
    (hCR z ⟨hz, hzt⟩) hsrc

/-- Off the other punctures a puncture at east infinity has a neighbourhood on which the curve is
in a given neighbourhood of the puncture. -/
theorem eventually_near_puncture (hc : Strips.IsSimpleCurve H J x y ρs Pm Pp E u v)
    (hV : V ∈ 𝓝 H.puncture)
    {q : X} (hq : q ∈ E) :
    ∀ᶠ r in 𝓝 q, (r ∈ Pm ∪ Pp ∪ E → r = q) ∧ u r ∈ V := by
  have := hc.source.2
  refine Filter.Eventually.and ?_ (hc.continuous.1.continuousAt.eventually_mem
    (by rwa [(hc.eq_puncture_iff q).2 hq]))
  have hfin : ((Pm ∪ Pp ∪ E) \ {q}).Finite := hc.punctures.1.subset sdiff_subset
  filter_upwards [hfin.isClosed.isOpen_compl.mem_nhds fun h : q ∈ (Pm ∪ Pp ∪ E) \ {q} => h.2 rfl] with r hr hr'
  by_contra hne
  exact hr ⟨hr', hne⟩

/-- **One puncture at east infinity.**  A neighbourhood of a puncture with the chord `c` maps one
to one onto the small part of the sector between the ends of `c`. -/
theorem exists_encard_preimage_nhds (hc : Strips.IsSimpleCurve H J x y ρs Pm Pp E u v)
    (hV : V ∈ 𝓝 H.puncture)
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a ∈ V, ∀ w : ℂ, (J s a w : ℂ) = Complex.I * w) {q : X}
    (hq : q ∈ E) {c : Fin (4 * k) × Fin (4 * k)} (hch : H.HasChord u q c) {U₀ : Set X}
    (hU₀ : U₀ ∈ 𝓝 q) :
    ∃ N ∈ 𝓝 q, N ⊆ U₀ ∧ ∃ ε > (0 : ℝ), ∀ s ∈ Ioo 0 ε, ∀ t ∈ Ioc (-(2 * π)) 0,
      {r ∈ N | u r = H.endChart.symm ((s : ℂ) * Complex.exp ((t : ℂ) * Complex.I))}.encard =
        if t ∈ Icc (H.angle c.2) (H.angle c.1) then 1 else 0 := by
  have := hc.source.2
  obtain ⟨hsrc₀, hctr, htgt, -, -⟩ := H.endChart_spec
  obtain ⟨hlt, U, hU, θ, hθc, hθ, hθends⟩ := hch
  have hVs : V ∩ H.endChart.source ∈ 𝓝 H.puncture :=
    inter_mem hV (H.endChart.open_source.mem_nhds hsrc₀)
  obtain ⟨r, hr, e, he, x₀, hψ⟩ := exists_halfDisc (hc.punctures.2.1 (Or.inr hq))
    (inter_mem (inter_mem hU hU₀) (eventually_near_puncture hc hVs hq))
  set D := Metric.ball (0 : ℂ) r ∩ {z | 0 ≤ z.im} with hD
  set ψ := fun z : ℂ => e.symm (ofComplex (z + x₀)) with hψdef
  obtain ⟨hψ0, htarget, hψc, hψm, hψi, hψb, hψn⟩ := hψ
  have h0D : (0 : ℂ) ∈ D := ⟨Metric.mem_ball_self hr, le_refl (0 : ℝ)⟩
  have hne : ∀ z ∈ D, z ≠ 0 → ψ z ≠ q := fun z hz hz0 h => hz0 (hψi hz h0D (h.trans hψ0.symm))
  have hsrc : ∀ z ∈ D, u (ψ z) ∈ H.endChart.source := fun z hz => (hψm hz).2.2.2
  have hpunct : ∀ z ∈ D, z ≠ 0 → ψ z ∉ Pm ∪ Pp ∪ E := fun z hz hz0 h =>
    hne z hz hz0 ((hψm hz).2.1 h)
  have hnpunct : ∀ z ∈ D, z ≠ 0 → u (ψ z) ≠ H.puncture := fun z hz hz0 h =>
    hpunct z hz hz0 (Or.inr ((hc.eq_puncture_iff _).1 h))
  have hπ := Real.pi_pos
  have ha1 := H.angle_spec.2 c.1
  have ha2 := H.angle_spec.2 c.2
  have hab : H.angle c.2 < H.angle c.1 := H.angle_spec.1 hlt
  set f := fun z => H.endChart (u (ψ z)) with hf
  set θ' := fun z => θ (ψ z) with hθ'
  have hnear := fun z hz hz0 => hθ (ψ z) ⟨(hψm (x := z) hz).1.1, hne z hz hz0⟩
  obtain ⟨ρ, hρ, hρr, ε, hε, hcount⟩ :=
    SectorPuncture.exists_encard_preimage (f := f) (θ := θ') (Φ := range H.angle) hr
      (H.endChart.continuousOn.comp (hc.continuous.1.comp_continuousOn hψc) hsrc)
      (fun z hz => by
        have hz' : z ∈ D := ⟨hz.1, show (0 : ℝ) ≤ z.im from le_of_lt hz.2⟩
        have hzne : z ≠ 0 := fun h => by simpa [h] using hz.2
        have hshift : 0 < (z + x₀).im := by simpa using hz.2
        have := differentiableAt_endChart_comp hc hJ he hshift (htarget z hz')
          (fun h => hpunct z hz' hzne (Or.inl h)) (hψm hz').2.2.1 (hsrc z hz')
        exact (this.comp z (differentiableAt_id.add_const (x₀ : ℂ))).differentiableWithinAt)
      (by simp [hf, hψ0, (hc.eq_puncture_iff q).2 hq, hctr])
      (fun z hz hz0 h => hnpunct z hz hz0
        (H.endChart.injOn (hsrc z hz) hsrc₀ (h.trans hctr.symm)))
      (hθc.comp (hψc.mono sdiff_subset) fun z hz => ⟨(hψm hz.1).1.1, hne z hz.1 hz.2⟩)
      (fun z hz hz0 => (hnear z hz hz0).2)
      (finite_range _)
      (fun z hz him hz0 => by
        have hzD : z ∈ D := ⟨hz, show (0 : ℝ) ≤ z.im from him.ge⟩
        obtain ⟨hs, hpol, hI⟩ := hnear z hzD hz0
        have hmem : u (ψ z) ∈ H.alphaSet ∪ H.betaSet :=
          (hc.boundary _ ⟨(hψb z hzD).2 him, hpunct z hzD hz0⟩).imp And.right And.right
        obtain ⟨p, hp⟩ := exists_angle_of_mem_curves hs (hnpunct z hzD hz0) hmem
        refine ⟨p, (eq_angle_of_exp_eq ⟨by linarith [hI.1, ha2.1], by linarith [hI.2, ha1.2]⟩
          (mul_left_cancel₀ ?_ (hpol.symm.trans hp))).symm⟩
        simp only [ne_eq, Complex.ofReal_eq_zero, norm_eq_zero]
        exact fun h => hnpunct z hzD hz0 (H.endChart.injOn hs hsrc₀ (h.trans hctr.symm)))
      hab
      (fun δ hδ d hd => by
        obtain ⟨p, ⟨⟨⟨⟨z, hz, rfl⟩, -⟩, hpb⟩, hpq⟩, hθp⟩ := hθends
          (ψ '' (Metric.ball 0 (min δ r) ∩ {z | 0 ≤ z.im}))
          (hψn _ (lt_min hδ hr) (min_le_right _ _))
          (if d = H.angle c.2 then c.2 else c.1) (by split_ifs <;> simp)
        have hzD : z ∈ D := ⟨Metric.ball_subset_ball (min_le_right _ _) hz.1, hz.2⟩
        refine ⟨z, Metric.ball_subset_ball (min_le_left _ _) hz.1, (hψb z hzD).1 hpb,
          fun h => hpq (by simp [h, ← hψ0, hψdef]), ?_⟩
        simp only [hθ', hψdef] at hθp ⊢
        rw [hθp]
        rcases hd with rfl | rfl
        · rw [if_pos rfl]
        · rw [if_neg hab.ne'])
  refine ⟨ψ '' (Metric.ball 0 ρ ∩ {z | 0 ≤ z.im}), hψn ρ hρ hρr, ?_, min ε 1,
    lt_min hε one_pos, fun s hs t ht => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact (hψm ⟨Metric.ball_subset_ball hρr hz.1, hz.2⟩).1.2
  obtain ⟨hs0, hsε⟩ := hs
  have htar : (s : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ∈ H.endChart.target := by
    rw [htgt]
    simp [Complex.norm_exp_ofReal_mul_I, abs_of_pos hs0, (lt_min_iff.1 hsε).2]
  rw [← hcount s ⟨hs0, (lt_min_iff.1 hsε).1⟩ t ⟨by linarith [ha1.2, ht.1],
    by linarith [ha2.1, ht.2]⟩,
    ← (hψi.mono fun z (hz : z ∈ {z ∈ Metric.ball (0 : ℂ) ρ | 0 ≤ z.im ∧
        f z = (s : ℂ) * Complex.exp ((t : ℂ) * Complex.I)}) =>
      (⟨Metric.ball_subset_ball hρr hz.1, hz.2.1⟩ : z ∈ D)).encard_image]
  congr 1
  ext p
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, hp⟩
    refine ⟨z, ⟨hz.1, hz.2, ?_⟩, rfl⟩
    simp only [hf, hp, H.endChart.right_inv htar]
  · rintro ⟨z, ⟨hz, him, hzf⟩, rfl⟩
    refine ⟨⟨z, ⟨hz, him⟩, rfl⟩, ?_⟩
    rw [← hzf]
    exact (H.endChart.left_inv (hsrc z ⟨Metric.ball_subset_ball hρr hz, him⟩)).symm

/-! ### All punctures -/

/-- The number of chords of a sequence of sets that pass the direction `t`. -/
def chordCount (H : AnalyticBorderedDiagram Z)
    (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) (t : ℝ) : ℕ :=
  (ρs.map fun ρ => (ρ.filter fun c => H.angle c.2 ≤ t ∧ t ≤ H.angle c.1).card).sum

/-- **The preimages of points near the puncture.** -/
theorem exists_ncard_preimage_near (hc : Strips.IsSimpleCurve H J x y ρs Pm Pp E u v)
    (hV : V ∈ 𝓝 H.puncture)
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a ∈ V, ∀ w : ℂ, (J s a w : ℂ) = Complex.I * w) :
    ∃ ε > (0 : ℝ), ∀ s ∈ Ioo 0 ε, ∀ t ∈ Ioc (-(2 * π)) 0,
      (u ⁻¹' {H.endChart.symm ((s : ℂ) * Complex.exp ((t : ℂ) * Complex.I))}).ncard =
        chordCount H ρs t := by
  classical
  have := hc.source.1
  have := hc.source.2
  obtain ⟨hsrc₀, hctr, htgt, -, -⟩ := H.endChart_spec
  obtain ⟨hfin, -⟩ := hc.punctures
  have hEfin : E.Finite := hfin.subset subset_union_right
  obtain ⟨τ, lab, -, hlab, hlab'⟩ := hc.chords
  obtain ⟨O, hO, hOd⟩ := hEfin.t2_separation
  have hloc := fun q : E => exists_encard_preimage_nhds hc hV hJ q.2 (hlab' q).2
    ((hO q.1).2.mem_nhds (hO q.1).1)
  choose N hN hNsub εq hεq hcount using hloc
  have : Fintype E := hEfin.fintype
  set C : Set X := (⋃ q : E, interior (N q))ᶜ with hC
  have hCc : IsCompact C := (isOpen_iUnion fun q => isOpen_interior).isClosed_compl.isCompact
  have hCp : H.puncture ∉ u '' C := by
    rintro ⟨r, hr, hur⟩
    exact hr (mem_iUnion.2 ⟨⟨r, (hc.eq_puncture_iff r).1 hur⟩,
      mem_interior_iff_mem_nhds.2 (hN ⟨r, (hc.eq_puncture_iff r).1 hur⟩)⟩)
  have hsymm : ContinuousAt H.endChart.symm 0 :=
    H.endChart.symm.continuousAt (by simp [htgt])
  have h0 : H.endChart.symm 0 = H.puncture := by rw [← hctr, H.endChart.left_inv hsrc₀]
  obtain ⟨ε₀, hε₀, hε₀s⟩ : ∃ ε₀ > (0 : ℝ), ∀ w ∈ Metric.ball (0 : ℂ) ε₀,
      H.endChart.symm w ∉ u '' C := by
    refine Metric.eventually_nhds_iff_ball.1 (hsymm.eventually_mem (s := (u '' C)ᶜ) ?_)
    rw [h0]
    exact (hCc.image hc.continuous.1).isClosed.isOpen_compl.mem_nhds hCp
  obtain ⟨ε₁, hε₁, hε₁s⟩ : ∃ ε₁ > (0 : ℝ), ∀ q, ε₁ ≤ εq q := by
    rcases isEmpty_or_nonempty E with h | h
    · exact ⟨1, one_pos, fun q => h.elim q⟩
    · obtain ⟨q₀, -, hq₀⟩ := Finset.exists_min_image Finset.univ εq Finset.univ_nonempty
      exact ⟨εq q₀, hεq q₀, fun q => hq₀ q (Finset.mem_univ q)⟩
  refine ⟨min ε₀ ε₁, lt_min hε₀ hε₁, fun s hs t ht => ?_⟩
  set w : ℂ := (s : ℂ) * Complex.exp ((t : ℂ) * Complex.I) with hw
  have hwb : w ∈ Metric.ball (0 : ℂ) ε₀ := by
    simp [hw, Complex.norm_exp_ofReal_mul_I, abs_of_pos hs.1, (lt_min_iff.1 hs.2).1]
  set S : Finset (Fin ρs.length × (Fin (4 * k) × Fin (4 * k))) :=
    Finset.univ.filter fun l => l.2 ∈ ρs[(l.1 : ℕ)] ∧
      H.angle l.2.2 ≤ t ∧ t ≤ H.angle l.2.1 with hS
  have hsum : S.card = chordCount H ρs t := by
    rw [chordCount, ← List.ofFn_getElem_eq_map, List.sum_ofFn, hS,
      Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.card_filter]
    congr 1
    ext l
    simp
  have hone : ∀ q : E, ({r ∈ N q | u r = H.endChart.symm w}.encard =
      if t ∈ Icc (H.angle (lab q).2.2) (H.angle (lab q).2.1) then 1 else 0) := fun q =>
    hcount q s ⟨hs.1, (lt_min_iff.1 hs.2).2.trans_le (hε₁s q)⟩ t ht
  have hA : (Finset.univ.filter fun q : E =>
      t ∈ Icc (H.angle (lab q).2.2) (H.angle (lab q).2.1)).card = S.card := by
    refine Finset.card_bij (fun q _ => lab q) (fun q hq => ?_)
      (fun a _ b _ h => hlab.injOn (mem_univ a) (mem_univ b) h) fun l hl => ?_
    · simpa [hS] using And.intro (hlab.mapsTo (mem_univ q)) (Finset.mem_filter.1 hq).2
    · simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hl
      obtain ⟨q, -, rfl⟩ := hlab.surjOn hl.1
      exact ⟨q, by simpa using hl.2, rfl⟩
  rw [← hsum, ← hA, ← Set.ncard_coe_finset]
  have hpre : ∀ r ∈ u ⁻¹' {H.endChart.symm w}, ∃ q : E, r ∈ N q := fun r hr => by
    have : r ∉ C := fun h => hε₀s w hwb ⟨r, h, hr⟩
    obtain ⟨q, hq⟩ := mem_iUnion.1 (not_not.1 this)
    exact ⟨q, interior_subset hq⟩
  choose g hg using hpre
  refine Set.ncard_congr g (fun r hr => ?_) (fun a b ha hb h => ?_) fun q hq => ?_
  · rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    by_contra hnot
    have := hone (g r hr)
    rw [if_neg hnot, encard_eq_zero] at this
    exact (this.le ⟨hg r hr, hr⟩ : r ∈ (∅ : Set X)).elim
  · have h1 := hone (g a ha)
    have hle : {r ∈ N (g a ha) | u r = H.endChart.symm w}.encard ≤ 1 := by
      rw [h1]
      split_ifs <;> simp
    exact encard_le_one_iff.1 hle a b ⟨hg a ha, ha⟩ ⟨h ▸ hg b hb, hb⟩
  · have h1 := hone q
    rw [if_pos (Finset.mem_filter.1 (Finset.mem_coe.1 hq)).2, encard_eq_one] at h1
    obtain ⟨r, hr⟩ := h1
    have hr' : r ∈ {r ∈ N q | u r = H.endChart.symm w} := hr ▸ rfl
    refine ⟨r, hr'.2, Subtype.ext ?_⟩
    by_contra hne
    exact disjoint_left.1 (hOd (g r hr'.2).2 q.2 hne) (hNsub _ (hg r hr'.2)) (hNsub _ hr'.1)

/-- The domain of a simple curve at the puncture: the number of chords passing the point. -/
theorem domain_eq_chordCount_of_isSimpleCurve
    (hc : Strips.IsSimpleCurve H J x y ρs Pm Pp E u v) (hV : V ∈ 𝓝 H.puncture)
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a ∈ V, ∀ w : ℂ, (J s a w : ℂ) = Complex.I * w)
    {n : H.Surface → ℤ} (hn : H.IsDomain u n) {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (ht : t ∈ Ioc (-(2 * π)) 0) (hoff : ∀ p, t ≠ H.angle p) :
    n (H.endChart.symm ((s : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) = chordCount H ρs t := by
  obtain ⟨hconst, B, hB, hnB⟩ := hn
  obtain ⟨ε, hε, hnear⟩ := exists_ncard_preimage_near hc hV hJ
  set P : ℝ → H.Surface := fun a => H.endChart.symm ((a : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
    with hP
  obtain ⟨hpc, hoffc⟩ := DomainFiniteness.sector_spec H (A := {t}) isPreconnected_singleton
    (singleton_subset_iff.2 ⟨ht.1.le, ht.2⟩) fun p h => hoff p (mem_singleton_iff.1 h).symm
  have hmem : ∀ a ∈ Ioo (0 : ℝ) 1, P a ∈ DomainFiniteness.sector H {t} := fun a ha =>
    ⟨(a, t), ⟨ha, rfl⟩, rfl⟩
  have hinj : InjOn P (Ioo 0 (min ε 1)) := fun a ha b hb h => by
    have hm : ∀ c ∈ Ioo (0 : ℝ) (min ε 1),
        (c : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ∈ H.endChart.target := fun c hc => by
      rw [H.endChart_spec.2.2.1]
      simp [Complex.norm_exp_ofReal_mul_I, abs_of_pos hc.1, (lt_min_iff.1 hc.2).2]
    exact Complex.ofReal_injective (mul_right_cancel₀ (Complex.exp_ne_zero _)
      (H.endChart.symm.injOn (hm a ha) (hm b hb) h))
  obtain ⟨a, ha, haB⟩ : ∃ a ∈ Ioo (0 : ℝ) (min ε 1), P a ∉ B := by
    by_contra! hall
    exact (lt_min hε one_pos).not_ge
      (Cardinal.Real.Ioo_countable_iff.1 (MapsTo.countable_of_injOn (fun a ha => hall a ha) hinj hB))
  have ha1 : a ∈ Ioo (0 : ℝ) 1 := ⟨ha.1, (lt_min_iff.1 ha.2).2⟩
  have hcomp : P a ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ (P s) :=
    hpc.subset_connectedComponentIn (hmem s hs) hoffc (hmem a ha1)
  show n (P s) = _
  rw [← hconst _ (hoffc (hmem s hs)) _ hcomp,
    hnB _ fun h => h.elim (hoffc (hmem a ha1)) haB,
    ← hnear a ⟨ha.1, (lt_min_iff.1 ha.2).1⟩ t ht]

/-- **The domain of a curve at the puncture**: the number of chords passing the point. -/
theorem domain_eq_chordCount (hc : H.IsEmbeddedCurve J x y ρs Pm Pp E u v) (hV : V ∈ 𝓝 H.puncture)
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a ∈ V, ∀ w : ℂ, (J s a w : ℂ) = Complex.I * w)
    {n : H.Surface → ℤ} (hn : H.IsDomain u n) {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (ht : t ∈ Ioc (-(2 * π)) 0) (hoff : ∀ p, t ≠ H.angle p) :
    n (H.endChart.symm ((s : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) = chordCount H ρs t :=
  domain_eq_chordCount_of_isSimpleCurve (Strips.isSimpleCurve_of_isCurve hc) hV hJ hn hs ht hoff

/-- Two domains of curves with the same chords agree near the puncture. -/
theorem domain_eq_of_chords_eq {X' : Type} [TopologicalSpace X']
    [ChartedSpace (EuclideanHalfSpace 2) X'] {x' y' : H.Generator} {Pm' Pp' E' : Set X'}
    {u' : X' → H.Surface} {v' : X' → ℂ} (hc : H.IsEmbeddedCurve J x y ρs Pm Pp E u v)
    (hc' : H.IsEmbeddedCurve J x' y' ρs Pm' Pp' E' u' v') (hV : V ∈ 𝓝 H.puncture)
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a ∈ V, ∀ w : ℂ, (J s a w : ℂ) = Complex.I * w)
    {n n' : H.Surface → ℤ} (hn : H.IsDomain u n) (hn' : H.IsDomain u' n') :
    ∀ a ∈ H.endChart.source \ H.alphaSet, n' a = n a := fun a ha => by
  obtain ⟨s, t, hs, ht, rfl, hoff⟩ := exists_polar ha.1 fun h => ha.2 (h ▸ Or.inl (Or.inl rfl))
  rw [domain_eq_chordCount hc hV hJ hn hs ht (hoff ha.2),
    domain_eq_chordCount hc' hV hJ hn' hs ht (hoff ha.2)]

end BorderedFloer.EastInfinity
