/-
The values of a domain at the pushes of the two generators.
-/
import Canon.Lemmas.BorderedFloer.CurveProjection
import Canon.Lemmas.BorderedFloer.CurvePunctures
import Canon.Lemmas.BorderedFloer.IndexAdditivity.Juxtaposition
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.Basic
import Canon.Lemmas.FloerAnalysis.IND.Push
import Canon.Lemmas.FloerAnalysis.IND.Quarters
import Canon.Lemmas.BorderedFloer.QuadrantSum

/-!
# The pushed generators

At a crossing a push along an angular field and the opposite push land in the two opposite
quarters to which the field points.  So for a function with corners at `x` and `y` the two values
are half the quadrant sum, corrected by the corner with the sign of the turn, and over both
generators the corrections add up to the difference of the turns.

## Main results

* `BorderedFloer.Strips.Adjunction.eventually_push_average`: at one crossing.
* `BorderedFloer.Strips.Adjunction.eventually_sum_push`: over the two generators.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter HeegaardFloer FloerAnalysis FloerAnalysis.TransverseField Manifold3
  BorderedFloer.DomainFiniteness BorderedFloer.IndexAdditivity

noncomputable section

namespace BorderedFloer.Strips.Adjunction

/-- The derivative of a push at a point in the chart there is the field. -/
theorem hasDerivAt_push {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    {Φ : ℝ → S → S} {V : S → ℂ} (hΦ : IsPush Φ V) (p : S) :
    HasDerivAt (fun e => chartAt ℂ p (Φ e p)) (V p) 0 := by
  obtain ⟨W, G, hW, h0, -, hG, he, hv⟩ :=
    hΦ.exists_quotient (chartAt ℂ p) (IsManifold.chart_mem_maximalAtlas p)
  have hps := mem_chart_source ℂ p
  have hc : Continuous fun e : ℝ => (e, p) := by fun_prop
  have hlim : Tendsto (fun e : ℝ => G (e, p)) (𝓝[≠] 0) (𝓝 (V p)) := by
    have h := ((hG.continuousAt (hW.mem_nhds (h0 p hps))).comp_of_eq
      (hc.continuousAt (x := (0 : ℝ))) rfl).tendsto
    rw [Function.comp_apply, hv p hps, component_chartAt] at h
    exact h.mono_left nhdsWithin_le_nhds
  rw [hasDerivAt_iff_tendsto_slope]
  refine hlim.congr' ?_
  filter_upwards [Eventually.filter_mono nhdsWithin_le_nhds
    (hc.continuousAt.preimage_mem_nhds (hW.mem_nhds (h0 p hps))),
      self_mem_nhdsWithin] with e he' he0
  have := he _ he'
  simp only at this
  rw [slope_def_module, hΦ.apply_zero, sub_zero, this, smul_smul,
    inv_mul_cancel₀ (show e ≠ 0 from he0), one_smul]

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {V : H.Surface → ℂ}
  {Φ : ℝ → H.Surface → H.Surface} {n : H.Surface → ℤ} {x y : H.Generator}

/-- **The average at one crossing.** -/
theorem eventually_push_average (hV : IsAngularField H V) (hΦ : IsPush Φ V)
    (hn : ∀ a ∉ H.alphaSet ∪ H.betaSet,
      ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a, n b = n a)
    (hjump : HasCornerJumps n x y) {p : H.Surface} (hp : p ∈ H.alphaSet ∩ H.betaSet) {m : ℤ}
    (hm : H.HasQuadrantSum n p m) :
    ∀ᶠ e : ℝ in 𝓝[>] 0, 2 * (n (Φ e p) + n (Φ (-e) p)) =
      m + (x.1.indicator 1 p - y.1.indicator 1 p) * (2 * turnTerm H V p - 1) := by
  classical
  obtain ⟨j, t, hjt⟩ : ∃ j t, H.beta j t = p := by
    simpa [AnalyticBorderedDiagram.betaSet] using hp.2
  have hne : p ≠ H.puncture := fun e =>
    disjoint_left.1 (H.circle_spec.1 j).2 ⟨t, hjt⟩ (e ▸ H.endChart_spec.1)
  obtain ⟨i, s, his⟩ := exists_alphaCurve H hp.1 hne
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
  obtain ⟨θ', rfl⟩ := Circle.exp_surjective t
  subst his
  obtain ⟨r, σ, Ψ, hr, hσ, hΨ, hsa, hsb, hax⟩ := exists_chart_of_crossing
    (isBranch_alphaCurve H i hne) (isBranch_beta H j θ') hjt.symm
    (transverse_alphaCurve H i j hjt.symm)
  set p := alphaCurve H i (Circle.exp θ) with hpdef
  have hcross := CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax
  -- the quarters
  obtain ⟨Ψ', hΨ', hax', halt'⟩ := hjump p hp
  have halt := (CornerChart.alternatingSum_eq_of_isStraightening hn one_ne_zero one_ne_zero hΨ hΨ'
    hax hax').trans halt'
  set q : ZMod 4 → ℤ := fun k => n (quadrantPoint (CornerChart.onUniv Ψ) k) with hq
  have hmq : m = q 0 + q 1 + q 2 + q 3 := by
    rw [hasQuadrantSum_eq hn hm hcross]
    exact Fin.sum_univ_four q
  have hval : ∀ (e : ℝ) (k : ZMod 4), Φ e p ∈ Ψ.source → Ψ (Φ e p) ∈ sector k →
      n (Φ e p) = q k := fun e k hs hk => by
    have := CornerChart.apply_eq_quadrantPoint hn hcross hk
    rwa [CornerChart.onUniv_symm_apply, Ψ.left_inv hs] at this
  -- the velocity of the push in the straightened coordinates
  set φ := chartAt ℂ p with hφ
  have hdV := hasDerivAt_push hΦ p
  have hcΦ : Continuous fun e => Φ e p :=
    hΦ.continuous.comp (by fun_prop : Continuous fun e : ℝ => (e, p))
  set G := φ ∘ Ψ.symm with hG
  set L := fderiv ℝ G 0 with hL
  have hGd : HasFDerivAt G L 0 := ((hΨ.contDiffOn.differentiableOn (by simp)).differentiableAt
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))).hasFDerivAt
  have himg : φ '' Ψ.source ∈ 𝓝 (φ p) :=
    (φ.isOpen_image_of_subset_source Ψ.open_source hΨ.source_subset).mem_nhds
      ⟨p, hΨ.mem_source, rfl⟩
  have hzd : DifferentiableAt ℝ (fun e => Ψ (Φ e p)) 0 := by
    refine (DifferentiableAt.comp (g := Ψ ∘ φ.symm) (0 : ℝ) (by simpa [hΦ.apply_zero] using
      (hΨ.contDiffOn_symm.differentiableOn (by simp)).differentiableAt himg)
      hdV.differentiableAt).congr_of_eventuallyEq ?_
    filter_upwards [hcΦ.continuousAt.preimage_mem_nhds (φ.open_source.mem_nhds
      (by rw [hΦ.apply_zero]; exact mem_chart_source ℂ p))] with e he
    simp [← hφ, φ.left_inv he]
  set w := deriv (fun e => Ψ (Φ e p)) 0 with hw
  have hLw : L w = V p := by
    refine ((hGd.comp_hasDerivAt_of_eq (0 : ℝ) hzd.hasDerivAt
      (by rw [hΦ.apply_zero, hΨ.map_self])).congr_of_eventuallyEq ?_).unique hdV
    filter_upwards [hcΦ.continuousAt.preimage_mem_nhds (Ψ.open_source.mem_nhds
      (by rw [hΦ.apply_zero]; exact hΨ.mem_source))] with e he
    simp [hG, hφ, Ψ.left_inv he]
  have hsm : ∀ᶠ e : ℝ in 𝓝 0, |e| < 1 :=
    continuous_abs.continuousAt.eventually (eventually_lt_nhds (by norm_num))
  set va := velocity (alphaCurve H i) (Circle.exp θ) with hva
  set vb := velocity (H.beta j) (Circle.exp θ') with hvb
  -- the derivative of a straightened branch
  have hside : ∀ {A : Set H.Surface} (c : Circle → H.Surface) (θ₀ ρ : ℝ) (d : ℂ),
      c (Circle.exp θ₀) = p → IsBranch A c θ₀ →
      (∀ u : ℝ, |u| < 1 → Ψ.symm (u * d) = c (Circle.exp (θ₀ + ρ * u))) →
      L d = ρ * velocity c (Circle.exp θ₀) := fun {A} c θ₀ ρ d hc hb he => by
    have h1 : HasDerivAt (fun e : ℝ => G (e * d)) (L d) 0 := by
      simpa [Function.comp_def] using hGd.comp_hasDerivAt_of_eq (0 : ℝ)
        ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const d) (by simp)
    have hF := (hb.arc ρ).2
    rw [hc] at hF
    refine (h1.congr_of_eventuallyEq ?_).unique hF
    filter_upwards [hsm] with e he'
    simp [hG, hφ, he e he']
  have hL1 : L 1 = r * va :=
    hside _ θ r 1 rfl (isBranch_alphaCurve H i hne) fun u hu => by rw [mul_one]; exact hsa u hu
  have hLI : L Complex.I = (σ * r : ℝ) * vb :=
    hside _ θ' (σ * r) Complex.I hjt (isBranch_beta H j θ') fun u hu => by
      rw [hsb u hu, mul_assoc]
  have hVeq : V p = (w.re * r : ℝ) * va + (w.im * (σ * r) : ℝ) * vb := by
    rw [← hLw]
    conv_lhs => rw [← Complex.re_add_im w]
    rw [show (w.re : ℂ) + w.im * Complex.I = w.re • (1 : ℂ) + w.im • Complex.I by
      simp [Complex.real_smul], map_add, map_smul, map_smul, hL1, hLI]
    simp [Complex.real_smul]
    ring
  have e₁ : (conj (V p) * va).im = -(w.im * (σ * r)) * (conj va * vb).im := by
    rw [hVeq]; simp [Complex.mul_im]; ring
  have e₂ : (conj (V p) * vb).im = w.re * r * (conj va * vb).im := by
    rw [hVeq]; simp [Complex.mul_im]; ring
  have hanti : ∀ v v' : ℂ, (conj v * v').im ≠ 0 → (conj v' * v).im ≠ 0 := fun v v' h h0 => h <| by
    simp [Complex.mul_im] at h0 ⊢; linarith
  have hwre : w.re ≠ 0 := fun h0 => hanti _ _ (hV.cross_beta j (Circle.exp θ'))
    (by rw [hjt, ← hvb, e₂, h0]; ring)
  have hVa : (conj va * V p).im ≠ 0 := by
    rcases i with i | i
    · exact hV.cross_alpha i _
    · exact hV.cross_arc i _ fun h => hne (by rw [hpdef, h]; exact (H.arc_spec.1 i).2.1)
  have hwim : w.im ≠ 0 := fun h0 => hanti _ _ hVa (by rw [e₁, h0]; ring)
  have hdet : 0 < σ * r * r * (conj va * vb).im := by
    have := hΨ.det_pos 0 (Metric.mem_ball_self one_pos)
    rw [show fderiv ℝ (chartAt ℂ p ∘ Ψ.symm) 0 = L from rfl, ← Index.im_conj_mul_eq_det, hL1,
      hLI, map_mul, Complex.conj_ofReal, mul_mul_mul_comm, ← Complex.ofReal_mul,
      Complex.im_ofReal_mul] at this
    linarith
  have hturn : 2 * turnTerm H V p - 1 = if 0 < w.re * w.im then 1 else -1 := by
    rw [turnTerm_eq V hne rfl hjt, ← hva, ← hvb, e₁, e₂]
    set κ := (conj va * vb).im
    have hpos : 0 < σ * r * r * κ * (κ * κ) :=
      mul_pos hdet (mul_self_pos.2 fun h0 => by simp [h0] at hdet)
    rw [if_congr (P := κ * (-(w.im * (σ * r)) * κ) * (w.re * r * κ) < 0)
      (Q := 0 < w.re * w.im) ?_ rfl rfl]
    · split_ifs <;> norm_num
    · rw [show κ * (-(w.im * (σ * r)) * κ) * (w.re * r * κ) =
        -((w.re * w.im) * (σ * r * r * κ * (κ * κ))) by ring, neg_lt_zero]
      exact mul_pos_iff_of_pos_right hpos
  -- where the pushes land
  have hz0 : Ψ (Φ 0 p) = 0 := by rw [hΦ.apply_zero, hΨ.map_self]
  have hslope := hasDerivAt_iff_tendsto_slope.1 hzd.hasDerivAt
  have hsign : ∀ g : ℂ →L[ℝ] ℝ, g w ≠ 0 →
      ∀ᶠ e in 𝓝[≠] (0 : ℝ), 0 < g (Ψ (Φ e p)) * e * g w := fun g hg => by
    have h := ((g.continuous.tendsto w).comp hslope).mul_const (g w)
    filter_upwards [h.eventually (eventually_gt_nhds (mul_self_pos.2 hg)), self_mem_nhdsWithin]
      with e he he0
    simp only [Function.comp_apply, slope_def_module, hz0, sub_zero, map_smul, smul_eq_mul] at he
    calc (0 : ℝ) < _ := mul_pos he (mul_self_pos.2 (show e ≠ 0 from he0))
      _ = e⁻¹ * e * (g (Ψ (Φ e p)) * e * g w) := by ring
      _ = _ := by rw [inv_mul_cancel₀ (show e ≠ 0 from he0), one_mul]
  have hnear : ∀ᶠ e in 𝓝[≠] (0 : ℝ), Φ e p ∈ Ψ.source ∧ ‖Ψ (Φ e p)‖ < 1 :=
    Eventually.filter_mono nhdsWithin_le_nhds <| Eventually.and
      (hcΦ.continuousAt.preimage_mem_nhds (Ψ.open_source.mem_nhds
        (by rw [hΦ.apply_zero]; exact hΨ.mem_source)))
      (hzd.continuousAt.norm.eventually (eventually_lt_nhds
        (show ‖Ψ (Φ 0 p)‖ < 1 by rw [hz0, norm_zero]; exact one_pos)))
  have hall := hnear.and ((hsign Complex.reCLM hwre).and (hsign Complex.imCLM hwim))
  have hpos' : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝[≠] 0) :=
    nhdsWithin_mono _ fun e (he : (0 : ℝ) < e) => he.ne'
  have hneg : Tendsto (fun e : ℝ => -e) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with e (he : (0 : ℝ) < e)
      exact neg_ne_zero.2 he.ne'
  filter_upwards [hpos'.eventually hall, hneg.eventually hall, self_mem_nhdsWithin]
    with e ⟨⟨hPs, hPn⟩, hPr, hPi⟩ ⟨⟨hNs, hNn⟩, hNr, hNi⟩ (he : (0 : ℝ) < e)
  simp only [Complex.reCLM_apply] at hPr hNr
  simp only [Complex.imCLM_apply] at hPi hNi
  have key : ∀ {a c : ℝ}, 0 < a * e * c → 0 < a * c := fun h =>
    pos_of_mul_pos_right (by rwa [mul_right_comm, mul_comm] at h) he.le
  have key' : ∀ {a c : ℝ}, 0 < a * -e * c → a * c < 0 := fun {a c} h =>
    neg_pos.1 (by simpa using key (a := -a) (c := c) (by linarith))
  have spos : ∀ {a c : ℝ}, 0 < a * c → 0 < c → 0 < a := fun h hc => pos_of_mul_pos_left h hc.le
  have sneg : ∀ {a c : ℝ}, 0 < a * c → c < 0 → a < 0 := fun h hc => neg_of_mul_pos_left h hc.le
  have spos' : ∀ {a c : ℝ}, a * c < 0 → c < 0 → 0 < a := fun {a c} h hc =>
    spos (c := -c) (by linarith) (neg_pos.2 hc)
  have sneg' : ∀ {a c : ℝ}, a * c < 0 → 0 < c → a < 0 := fun {a c} h hc =>
    sneg (c := -c) (by linarith) (neg_lt_zero.2 hc)
  have hpr := key hPr
  have hpi := key hPi
  have hnr := key' hNr
  have hni := key' hNi
  have v1 : (1 : ZMod 4).val = 1 := rfl
  have v2 : (2 : ZMod 4).val = 2 := rfl
  have v3 : (3 : ZMod 4).val = 3 := rfl
  have hmem := fun (k : ZMod 4) {z : ℂ} (h1 : ‖z‖ < 1) => Index.mem_sector_of_signs k h1
  rw [hturn, ← halt, hmq, CornerChart.alternatingSum]
  rcases hwre.lt_or_gt with hX | hX <;> rcases hwim.lt_or_gt with hY | hY
  · rw [hval e 2 hPs (hmem 2 hPn (by simp [v2, sneg hpr hX]) (by simp [v2, sneg hpi hY])),
      hval (-e) 0 hNs (hmem 0 hNn (by simp [spos' hnr hX]) (by simp [spos' hni hY])),
      if_pos (mul_pos_of_neg_of_neg hX hY)]
    ring
  · rw [hval e 1 hPs (hmem 1 hPn (by simp [v1, sneg hpr hX]) (by simp [v1, spos hpi hY])),
      hval (-e) 3 hNs (hmem 3 hNn (by simp [v3, spos' hnr hX]) (by simp [v3, sneg' hni hY])),
      if_neg (not_lt.2 (mul_neg_of_neg_of_pos hX hY).le)]
    ring
  · rw [hval e 3 hPs (hmem 3 hPn (by simp [v3, spos hpr hX]) (by simp [v3, sneg hpi hY])),
      hval (-e) 1 hNs (hmem 1 hNn (by simp [v1, sneg' hnr hX]) (by simp [v1, spos' hni hY])),
      if_neg (not_lt.2 (mul_neg_of_pos_of_neg hX hY).le)]
    ring
  · rw [hval e 0 hPs (hmem 0 hPn (by simp [spos hpr hX]) (by simp [spos hpi hY])),
      hval (-e) 2 hNs (hmem 2 hNn (by simp [v2, sneg' hnr hX]) (by simp [v2, sneg' hni hY])),
      if_pos (mul_pos hX hY)]
    ring

/-- **The pushed generators.**  The values at the pushes of both generators to both sides are half
the quadrant sums, corrected by the difference of the turns. -/
theorem eventually_sum_push (hV : IsAngularField H V) (hΦ : IsPush Φ V)
    (hn : ∀ a ∉ H.alphaSet ∪ H.betaSet,
      ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a, n b = n a)
    (hjump : HasCornerJumps n x y) {m : H.Surface → ℤ}
    (hm : ∀ a ∈ x.1 ∪ y.1, H.HasQuadrantSum n a (m a)) :
    ∀ᶠ e : ℝ in 𝓝[>] 0, 2 * ((∑ᶠ a ∈ x.1, (n (Φ e a) + n (Φ (-e) a))) +
        ∑ᶠ a ∈ y.1, (n (Φ e a) + n (Φ (-e) a))) =
      (∑ᶠ a ∈ x.1, m a) + (∑ᶠ a ∈ y.1, m a) + 2 * (turnSum H V x - turnSum H V y) := by
  classical
  have hx := CurvePunctures.finite_generator x
  have hy := CurvePunctures.finite_generator y
  have hev : ∀ a ∈ hx.toFinset ∪ hy.toFinset, ∀ᶠ e : ℝ in 𝓝[>] 0,
      2 * (n (Φ e a) + n (Φ (-e) a)) =
        m a + (x.1.indicator 1 a - y.1.indicator 1 a) * (2 * turnTerm H V a - 1) := by
    intro a ha
    have ha' : a ∈ x.1 ∪ y.1 := by simpa using ha
    refine eventually_push_average hV hΦ hn hjump ?_ (hm a ha')
    rcases ha' with h | h
    · exact ⟨(x.2.1 h).1.1, (x.2.1 h).2⟩
    · exact ⟨(y.2.1 h).1.1, (y.2.1 h).2⟩
  filter_upwards [(hx.toFinset ∪ hy.toFinset).eventually_all.2 hev] with e he
  simp only [turnSum, finsum_mem_eq_finite_toFinset_sum _ hx,
    finsum_mem_eq_finite_toFinset_sum _ hy]
  have hcard : hx.toFinset.card = hy.toFinset.card := by
    rw [← ncard_eq_toFinset_card _ hx, ← ncard_eq_toFinset_card _ hy,
      CurveProjection.ncard_generator, CurveProjection.ncard_generator]
  have hind : ∀ (g : H.Generator) (hg : g.1.Finite) (a : H.Surface),
      g.1.indicator (1 : H.Surface → ℤ) a = if a ∈ hg.toFinset then 1 else 0 := fun g hg a => by
    simp [indicator_apply]
  have hsx : 2 * ∑ a ∈ hx.toFinset, (n (Φ e a) + n (Φ (-e) a)) = ∑ a ∈ hx.toFinset, m a +
      ((∑ a ∈ hx.toFinset, (2 * turnTerm H V a - 1)) -
        ∑ a ∈ hx.toFinset ∩ hy.toFinset, (2 * turnTerm H V a - 1)) := by
    rw [Finset.mul_sum, ← Finset.sum_ite_mem, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [he a (Finset.mem_union_left _ ha), hind x hx, hind y hy, if_pos ha]
    split_ifs <;> ring
  have hsy : 2 * ∑ a ∈ hy.toFinset, (n (Φ e a) + n (Φ (-e) a)) = ∑ a ∈ hy.toFinset, m a +
      ((∑ a ∈ hy.toFinset ∩ hx.toFinset, (2 * turnTerm H V a - 1)) -
        ∑ a ∈ hy.toFinset, (2 * turnTerm H V a - 1)) := by
    rw [Finset.mul_sum, ← Finset.sum_ite_mem, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [he a (Finset.mem_union_right _ ha), hind x hx, hind y hy, if_pos ha]
    split_ifs <;> ring
  rw [Finset.inter_comm hy.toFinset] at hsy
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
    mul_one] at hsx hsy
  have : (hx.toFinset.card : ℤ) = hy.toFinset.card := by rw [hcard]
  linarith

end BorderedFloer.Strips.Adjunction
