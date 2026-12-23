/-
The alternating form of two domains next to the puncture.
-/
import Canon.Lemmas.BorderedFloer.EastInfinity
import Canon.Lemmas.BorderedFloer.IndexAdditivity.Branches

/-!
# The alternating form next to the puncture

An arc leaves the puncture along two rays of the chart there.  When two functions have near the
puncture the multiplicities of two sequences of sets of chords, the increase of their form across
the puncture along the arc is the sum over the two rays of the alternating product of the numbers
of chords just clockwise and just counterclockwise of the ray.

## Main results

* `BorderedFloer.IndexAdditivity.exists_arc_jump`: the increase across the puncture along an arc.
-/

noncomputable section

open Set Filter Metric Topology Complex HeegaardFloer FloerAnalysis BorderedFloer.DomainFiniteness
open scoped Manifold ContDiff Real ComplexConjugate

namespace BorderedFloer.IndexAdditivity

/-- The number of the chords of a sequence that cover the gap just clockwise of a point. -/
def cwCount {n : ℕ} (ρs : List (Finset (Fin n × Fin n))) (q : Fin n) : ℕ :=
  (ρs.map fun ρ => (ρ.filter fun c => c.1 ≤ q ∧ q < c.2).card).sum

/-- The number of the chords of a sequence that cover the gap just counterclockwise of a point. -/
def ccwCount {n : ℕ} (ρs : List (Finset (Fin n × Fin n))) (q : Fin n) : ℕ :=
  (ρs.map fun ρ => (ρ.filter fun c => c.1 < q ∧ q ≤ c.2).card).sum

/-- The alternating product of the chord numbers on the two sides of a ray. -/
def rayForm {n : ℕ} (ρs σs : List (Finset (Fin n × Fin n))) (q : Fin n) : ℤ :=
  (cwCount ρs q : ℤ) * ccwCount σs q - (ccwCount ρs q : ℤ) * cwCount σs q

variable {k : ℕ} {Z : PointedMatchedCircle k} (H : AnalyticBorderedDiagram Z)

/-- Just next to a ray the chord number is the one of the gap on that side. -/
theorem eventually_chordCount (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) (q : Fin (4 * k)) :
    ∀ᶠ t in 𝓝 (H.angle q),
      (H.angle q < t → EastInfinity.chordCount H ρs t = ccwCount ρs q) ∧
      (t < H.angle q → EastInfinity.chordCount H ρs t = cwCount ρs q) ∧
      (t ≠ H.angle q → ∀ p, t ≠ H.angle p) ∧ t ∈ Ioc (-(2 * π)) 0 := by
  have hord : ∀ᶠ t in 𝓝 (H.angle q), ∀ p, (p < q → t < H.angle p) ∧ (q < p → H.angle p < t) := by
    refine eventually_all.2 fun p => ?_
    rcases lt_trichotomy p q with h | rfl | h
    · filter_upwards [eventually_lt_nhds (H.angle_spec.1 h)] with t ht
      exact ⟨fun _ => ht, fun h' => absurd h' h.asymm⟩
    · exact Eventually.of_forall fun t =>
        ⟨fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩
    · filter_upwards [eventually_gt_nhds (H.angle_spec.1 h)] with t ht
      exact ⟨fun h' => absurd h' h.asymm, fun _ => ht⟩
  filter_upwards [hord, Ioo_mem_nhds (H.angle_spec.2 q).1 (H.angle_spec.2 q).2] with t ht htI
  have key : ∀ side : Prop, (side → H.angle q < t) → (¬side → t < H.angle q) →
      ∀ c : Fin (4 * k) × Fin (4 * k), (H.angle c.2 ≤ t ∧ t ≤ H.angle c.1) ↔
        ((side ∧ c.1 < q ∧ q ≤ c.2) ∨ (¬side ∧ c.1 ≤ q ∧ q < c.2)) := by
    intro side h1 h2 c
    obtain ⟨a1, a2⟩ := ht c.1
    obtain ⟨b1, b2⟩ := ht c.2
    by_cases hs : side
    · have := h1 hs
      simp only [hs, true_and, not_true, false_and, or_false]
      constructor
      · rintro ⟨e1, e2⟩
        refine ⟨lt_of_not_ge fun hge => ?_, le_of_not_gt fun hgt => (b1 hgt).not_ge e1⟩
        rcases eq_or_lt_of_le hge with he | hlt
        · rw [← he] at e2; linarith
        · exact (a2 hlt).not_ge e2
      · rintro ⟨e1, e2⟩
        refine ⟨?_, (a1 e1).le⟩
        rcases eq_or_lt_of_le e2 with he | hlt
        · rw [← he]; exact this.le
        · exact (b2 hlt).le
    · have := h2 hs
      simp only [hs, false_and, not_false_iff, true_and, false_or]
      constructor
      · rintro ⟨e1, e2⟩
        refine ⟨le_of_not_gt fun hgt => (a2 hgt).not_ge e2, lt_of_not_ge fun hge => ?_⟩
        rcases eq_or_lt_of_le hge with he | hlt
        · rw [he] at e1; linarith
        · exact (b1 hlt).not_ge e1
      · rintro ⟨e1, e2⟩
        refine ⟨(b2 e2).le, ?_⟩
        rcases eq_or_lt_of_le e1 with he | hlt
        · rw [he]; exact this.le
        · exact (a1 hlt).le
  refine ⟨fun h => ?_, fun h => ?_, fun hne p e => ?_, htI.1, htI.2.le⟩
  · simp only [EastInfinity.chordCount, ccwCount]
    congr 1
    refine List.map_congr_left fun ρ _ => congrArg Finset.card (Finset.filter_congr fun c _ => ?_)
    simpa using key True (fun _ => h) (fun hn => absurd trivial hn) c
  · simp only [EastInfinity.chordCount, cwCount]
    congr 1
    refine List.map_congr_left fun ρ _ => congrArg Finset.card (Finset.filter_congr fun c _ => ?_)
    simpa using key False (fun hn => hn.elim) (fun _ => h) c
  · rcases lt_trichotomy p q with hp | rfl | hp
    · exact ((ht p).1 hp).ne e
    · exact hne e
    · exact ((ht p).2 hp).ne' e

variable {H} {ρs σs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {f g : H.Surface → ℤ}

/-- Where an arc runs along a ray of the chart at the puncture the form is the alternating product
of the chord numbers beside the ray, with the sign of the direction of the arc. -/
theorem sideForm_on_ray
    (hfc : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioc (-(2 * π)) 0, (∀ p, t ≠ H.angle p) →
      f (H.endChart.symm ((s : ℂ) * Complex.exp ((t : ℂ) * I))) = EastInfinity.chordCount H ρs t)
    (hgc : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioc (-(2 * π)) 0, (∀ p, t ≠ H.angle p) →
      g (H.endChart.symm ((s : ℂ) * Complex.exp ((t : ℂ) * I))) = EastInfinity.chordCount H σs t)
    {c : Circle → H.Surface} {θ a R : ℝ} {q : Fin (4 * k)}
    (hc : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 (fun t : ℝ => c (Circle.exp t)) θ)
    (hsrc : c (Circle.exp θ) ∈ H.endChart.source) (hR : 0 < R)
    (hz : H.endChart (c (Circle.exp θ)) = (R : ℂ) * Complex.exp ((H.angle q : ℂ) * I))
    (hd : HasDerivAt (fun t : ℝ => H.endChart (c (Circle.exp t)))
      ((a : ℂ) * Complex.exp ((H.angle q : ℂ) * I)) θ) (ha : a ≠ 0) :
    sideForm f g c θ = if 0 < a then rayForm ρs σs q else -rayForm ρs σs q := by
  obtain ⟨-, -, htgt, hmd, -⟩ := H.endChart_spec
  set p := c (Circle.exp θ) with hp
  set φ := chartAt ℂ p
  set E := Complex.exp ((H.angle q : ℂ) * I)
  have hE : E ≠ 0 := Complex.exp_ne_zero _
  have hT : DifferentiableAt ℂ (H.endChart ∘ φ.symm) (φ p) := by
    have := (hmd.mdifferentiableAt (H.endChart.open_source.mem_nhds hsrc)).2
    simp only [DifferentiableWithinAtProp, mfld_simps] at this
    exact differentiableWithinAt_univ.1 this
  set h := deriv (H.endChart ∘ φ.symm) (φ p)
  have hcv : HasDerivAt (fun t : ℝ => φ (c (Circle.exp t))) (velocity c (Circle.exp θ)) θ := by
    have := hasDerivAt_coordVelocity_of_at hc (mem_chart_source ℂ p)
    rwa [CurveFamily.coordVelocity, tangentCoordChange_self (mem_extChartAt_source p)] at this
  have hv : h * velocity c (Circle.exp θ) = (a : ℂ) * E := by
    refine HasDerivAt.unique ?_ hd
    have hcomp := (hT.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt θ hcv
    refine HasDerivAt.congr_deriv (hcomp.congr_of_eventuallyEq ?_)
      (by simp [h, mul_comm, ContinuousLinearMap.coe_restrictScalars'])
    filter_upwards [hc.continuousAt.preimage_mem_nhds
      (φ.open_source.mem_nhds (mem_chart_source ℂ p))] with t ht
    simp only [Function.comp_apply]
    rw [φ.left_inv ht]
  set σ := sidePoint c θ
  set w : ℝ → ℂ := fun ε => H.endChart (σ ε) / E with hw
  have hσ0 : σ 0 = p := by
    simp only [σ, sidePoint, Complex.ofReal_zero, zero_mul, add_zero]
    exact φ.left_inv (mem_chart_source ℂ p)
  have hσt : Tendsto σ (𝓝 0) (𝓝 p) := tendsto_sidePoint c θ
  have hw0 : w 0 = R := by rw [hw]; simp only [hσ0, hp]; rw [hz]; field_simp
  have hwd : HasDerivAt w (I * a) 0 := by
    have hl : HasDerivAt (fun ε : ℝ => φ p + (ε : ℂ) * (I * velocity c (Circle.exp θ)))
        (I * velocity c (Circle.exp θ)) 0 := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const
        (I * velocity c (Circle.exp θ))).const_add (φ p)
    have h1 := ((hT.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq (0 : ℝ) hl
      (by simp)).div_const E
    refine h1.congr_deriv ?_
    rw [ContinuousLinearMap.coe_restrictScalars']
    simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    rw [show I * velocity c (Circle.exp θ) * deriv (H.endChart ∘ φ.symm) (φ p) =
      I * (h * velocity c (Circle.exp θ)) by ring, hv]
    field_simp
  have hwt : Tendsto w (𝓝 0) (𝓝 (R : ℂ)) := by simpa [hw0] using hwd.continuousAt.tendsto
  have hargt : Tendsto (fun ε => H.angle q + (w ε).arg) (𝓝 0) (𝓝 (H.angle q)) := by
    have := ((Complex.continuousAt_arg (x := (R : ℂ))
      (Or.inl (by simpa using hR))).tendsto.comp hwt).const_add (H.angle q)
    simpa [Complex.arg_ofReal_of_nonneg hR.le] using this
  have him : HasDerivAt (fun ε => (w ε).im) a 0 := by
    simpa [Function.comp_def] using Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hwd
  have hsgn : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), 0 < (w ε).im / ε * a := by
    have := ((hasDerivAt_iff_tendsto_slope.1 him).mul_const a).eventually
      (eventually_gt_nhds (mul_self_pos.2 ha))
    filter_upwards [this] with ε hε
    simpa [slope_def_field, hw0] using hε
  have hval : ∀ᶠ ε in 𝓝[≠] (0 : ℝ),
      (0 < ε * a → f (σ ε) = (ccwCount ρs q : ℤ) ∧ g (σ ε) = (ccwCount σs q : ℤ)) ∧
      (ε * a < 0 → f (σ ε) = (cwCount ρs q : ℤ) ∧ g (σ ε) = (cwCount σs q : ℤ)) := by
    filter_upwards [hsgn, self_mem_nhdsWithin,
      (hargt.eventually ((eventually_chordCount H ρs q).and (eventually_chordCount H σs q)))
        |>.filter_mono nhdsWithin_le_nhds,
      (hσt.eventually_mem (H.endChart.open_source.mem_nhds hsrc)).filter_mono nhdsWithin_le_nhds,
      (hwt.eventually_ne (Complex.ofReal_ne_zero.2 hR.ne')).filter_mono nhdsWithin_le_nhds]
      with ε hs hne hcnt hes hw0'
    have hne' : ε ≠ 0 := hne
    obtain ⟨⟨hρ1, hρ2, hoff, hIoc⟩, hσ1, hσ2, -, -⟩ := hcnt
    set t := H.angle q + (w ε).arg with ht
    have hζ : H.endChart (σ ε) = w ε * E := by rw [hw]; field_simp
    have hnorm : ‖w ε * E‖ = ‖w ε‖ := by simp [E, Complex.norm_exp_ofReal_mul_I]
    have hσe : σ ε = H.endChart.symm ((‖w ε‖ : ℂ) * Complex.exp ((t : ℂ) * I)) := by
      rw [ht, show ((H.angle q + (w ε).arg : ℝ) : ℂ) * I =
        ((w ε).arg : ℂ) * I + (H.angle q : ℂ) * I by push_cast; ring, Complex.exp_add, ← mul_assoc,
        Complex.norm_mul_exp_arg_mul_I, ← hζ, H.endChart.left_inv hes]
    have hlt : ‖w ε‖ ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨norm_pos_iff.2 hw0', ?_⟩
      rw [← hnorm, ← hζ, ← mem_ball_zero_iff, ← htgt]
      exact H.endChart.map_source hes
    have him0 : 0 < (w ε).im * (ε * a) := by
      rw [show (w ε).im * (ε * a) = (w ε).im / ε * a * (ε * ε) by field_simp]
      exact mul_pos hs (mul_self_pos.2 hne')
    have himne : (w ε).arg ≠ 0 := fun h0 => by
      rw [Complex.arg_eq_zero_iff.1 h0 |>.2, zero_mul] at him0
      exact lt_irrefl _ him0
    have hoff' : ∀ p, t ≠ H.angle p := hoff (by simp [ht, himne])
    refine ⟨fun hpos => ?_, fun hneg => ?_⟩
    · have harg : 0 < (w ε).arg := lt_of_le_of_ne
        (Complex.arg_nonneg_iff.2 (pos_of_mul_pos_left him0 hpos.le).le) himne.symm
      rw [hσe, hfc _ hlt _ hIoc hoff', hgc _ hlt _ hIoc hoff', hρ1 (by linarith),
        hσ1 (by linarith)]
      exact ⟨rfl, rfl⟩
    · have harg : (w ε).arg < 0 := Complex.arg_neg_iff.2 (by nlinarith)
      rw [hσe, hfc _ hlt _ hIoc hoff', hgc _ hlt _ hIoc hoff', hρ2 (by linarith),
        hσ2 (by linarith)]
      exact ⟨rfl, rfl⟩
  have hneg : Tendsto (fun ε : ℝ => -ε) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : (0 : ℝ) < ε)
      exact neg_ne_zero.2 hε.ne'
  refine Tendsto.limUnder_eq (tendsto_nhds_of_eventually_eq ?_)
  filter_upwards [hval.filter_mono (nhdsWithin_mono _ fun ε hε => hε.ne'), hneg.eventually hval,
    self_mem_nhdsWithin] with ε hp' hm' (hε : (0 : ℝ) < ε)
  rcases lt_or_gt_of_ne ha with hlt | hgt
  · obtain ⟨a1, a2⟩ := hp'.2 (mul_neg_of_pos_of_neg hε hlt)
    obtain ⟨b1, b2⟩ := hm'.1 (mul_pos_of_neg_of_neg (by linarith) hlt)
    rw [if_neg hlt.not_gt, crossPair, a1, a2, b1, b2, rayForm]
    ring
  · obtain ⟨a1, a2⟩ := hp'.1 (mul_pos hε hgt)
    obtain ⟨b1, b2⟩ := hm'.2 (mul_neg_of_neg_of_pos (by linarith) hgt)
    rw [if_pos hgt, crossPair, a1, a2, b1, b2, rayForm]

/-- **The form across the puncture along an arc**: the two rays of the arc and the increase. -/
theorem exists_arc_jump
    (hf : ∀ x ∉ H.alphaSet ∪ H.betaSet,
      ∀ y ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ x, f y = f x)
    (hg : ∀ x ∉ H.alphaSet ∪ H.betaSet,
      ∀ y ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ x, g y = g x)
    (hfc : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioc (-(2 * π)) 0, (∀ p, t ≠ H.angle p) →
      f (H.endChart.symm ((s : ℂ) * Complex.exp ((t : ℂ) * I))) = EastInfinity.chordCount H ρs t)
    (hgc : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioc (-(2 * π)) 0, (∀ p, t ≠ H.angle p) →
      g (H.endChart.symm ((s : ℂ) * Complex.exp ((t : ℂ) * I))) = EastInfinity.chordCount H σs t)
    (i : Fin (2 * k)) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      sideForm f g (alphaCurve H (.inr i)) δ - sideForm f g (alphaCurve H (.inr i)) (-δ) =
        ∑ q ∈ Finset.univ.filter (fun q => Z.matching q = i), rayForm ρs σs q := by
  obtain ⟨hsrc, hctr, htgt, -, -⟩ := H.endChart_spec
  obtain ⟨⟨hemb, hone, hsmooth, -⟩, -⟩ := H.arc_spec.1 i, H.arc_spec.2
  set c := alphaCurve H (.inr i)
  have hc0 : c (Circle.exp 0) = H.puncture := by simpa [c, alphaCurve] using hone
  have hcont : Continuous fun t : ℝ => c (Circle.exp t) :=
    hemb.continuous.comp Circle.exp.continuous
  obtain ⟨δ₀, hδ₀, hδs, hδπ⟩ : ∃ δ₀ > (0 : ℝ),
      (∀ t, |t| < δ₀ → c (Circle.exp t) ∈ H.endChart.source) ∧ δ₀ ≤ π := by
    obtain ⟨e, he, hes⟩ := Metric.eventually_nhds_iff.1 (hcont.continuousAt.eventually_mem
      (H.endChart.open_source.mem_nhds (hc0.symm ▸ hsrc)))
    exact ⟨min e π, lt_min he Real.pi_pos, fun t ht => hes (by
      rw [Real.dist_eq, sub_zero]; exact ht.trans_le (min_le_left _ _)), min_le_right _ _⟩
  set z : ℝ → ℂ := fun t => H.endChart (c (Circle.exp t)) with hz
  -- off zero the arc misses the puncture and is on one of its rays
  have hexp : ∀ t t' : ℝ, |t - t'| < 2 * π → Circle.exp t = Circle.exp t' → t = t' := by
    intro t t' hlt he
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 he
    rw [hm, add_sub_cancel_left, abs_mul, abs_of_pos Real.two_pi_pos] at hlt
    have hm1 : |(m : ℝ)| < 1 := (mul_lt_iff_lt_one_left Real.two_pi_pos).1 hlt
    rw [← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at hm1
    simpa [hm1] using hm
  have hnp : ∀ t, |t| < δ₀ → t ≠ 0 → c (Circle.exp t) ≠ H.puncture := fun t ht hne h => by
    have h1 : Circle.exp t = Circle.exp 0 := hemb.injective (h.trans hc0.symm)
    exact hne (hexp t 0 (by rw [sub_zero]; linarith [Real.pi_pos]) h1)
  have hray : ∀ t, |t| < δ₀ → t ≠ 0 → ∃ q, Z.matching q = i ∧
      z t = (‖z t‖ : ℂ) * Complex.exp ((H.angle q : ℂ) * I) ∧ 0 < ‖z t‖ := by
    intro t ht hne
    have hs := hδs t ht
    have hb : z t ∈ ball (0 : ℂ) 1 := htgt ▸ H.endChart.map_source hs
    have hne0 : z t ≠ 0 := fun h => hnp t ht hne (H.endChart.injOn hs hsrc (h.trans hctr.symm))
    obtain ⟨q, hq, he⟩ := ((H.arc_rays i _ hb).1
      (by rw [hz, H.endChart.left_inv hs]; exact mem_range_self _)).resolve_left hne0
    exact ⟨q, hq, he, norm_pos_iff.2 hne0⟩
  have hzd : ∀ t, |t| < δ₀ → t ≠ 0 → ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1
      (fun s : ℝ => c (Circle.exp s)) t ∧ DifferentiableAt ℝ z t := by
    intro t ht hne
    have hsm := (isBranch_alphaCurve H (.inr i) (hnp t ht hne)).smooth.self_of_nhds
    refine ⟨hsm, ?_⟩
    have hE : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) H.endChart (c (Circle.exp t)) :=
      H.endChart_spec.2.2.2.1.mdifferentiableAt (H.endChart.open_source.mem_nhds (hδs t ht))
    have h2 := hE.2
    simp only [DifferentiableWithinAtProp, mfld_simps] at h2
    have hT := (differentiableWithinAt_univ.1 h2).restrictScalars ℝ
    have hφ := (hasDerivAt_coordVelocity_of_at hsm (mem_chart_source ℂ _)).differentiableAt
    refine ((hT.comp t hφ)).congr_of_eventuallyEq ?_
    filter_upwards [hsm.continuousAt.preimage_mem_nhds
      ((chartAt ℂ (c (Circle.exp t))).open_source.mem_nhds (mem_chart_source ℂ _))] with s hs
    simp [hz, c, chartAt_self_eq, (chartAt ℂ _).left_inv hs]
  -- one interval beside zero stays on one ray and the form is read at a point moving along it
  have hside : ∀ J : Set ℝ, IsPreconnected J → J ⊆ {t | |t| < δ₀ ∧ t ≠ 0} → J.Nonempty →
      ∃ q, Z.matching q = i ∧ (∀ t ∈ J,
          z t = (‖z t‖ : ℂ) * Complex.exp ((H.angle q : ℂ) * I)) ∧
        ∀ t ∈ J, ∀ t' ∈ J, sideForm f g c t = sideForm f g c t' := by
    intro J hJ hJs ⟨t₀, ht₀⟩
    obtain ⟨q, hq, he, -⟩ := hray t₀ (hJs ht₀).1 (hJs ht₀).2
    set d : ℝ → ℂ := fun t => z t / (‖z t‖ : ℂ) with hd
    have hdq : ∀ t ∈ J, ∃ p, d t = Complex.exp ((H.angle p : ℂ) * I) := fun t ht => by
      obtain ⟨p, -, hp, hpos⟩ := hray t (hJs ht).1 (hJs ht).2
      refine ⟨p, ?_⟩
      rw [hd]
      dsimp only
      conv_lhs => arg 1; rw [hp]
      rw [mul_div_cancel_left₀]
      simpa using hpos.ne'
    have hdc : ContinuousOn d J := fun t ht => by
      obtain ⟨-, -, -, hpos⟩ := hray t (hJs ht).1 (hJs ht).2
      have hc' : ContinuousAt z t := (hzd t (hJs ht).1 (hJs ht).2).2.continuousAt
      exact (hc'.div (Complex.continuous_ofReal.continuousAt.comp hc'.norm)
        (by simpa using hpos.ne')).continuousWithinAt
    have hconst : ∀ t ∈ J, d t = d t₀ := fun t ht =>
      hJ.constant_of_mapsTo (T := range fun p => Complex.exp ((H.angle p : ℂ) * I))
        (finite_range _).isDiscrete hdc (fun r hr => (hdq r hr).imp fun _ h => h.symm) ht ht₀
    refine ⟨q, hq, fun t ht => ?_, fun t ht t' ht' => ?_⟩
    · obtain ⟨-, -, -, hpos⟩ := hray t (hJs ht).1 (hJs ht).2
      obtain ⟨-, -, -, hpos₀⟩ := hray t₀ (hJs ht₀).1 (hJs ht₀).2
      have h0 : d t₀ = Complex.exp ((H.angle q : ℂ) * I) := by
        rw [hd]
        dsimp only
        conv_lhs => arg 1; rw [he]
        rw [mul_div_cancel_left₀]
        simpa using hpos₀.ne'
      rw [← h0, ← hconst t ht, hd]
      dsimp only
      rw [mul_div_cancel₀]
      simpa using hpos.ne'
    · let _ : TopologicalSpace ℤ := ⊥
      have : DiscreteTopology ℤ := ⟨rfl⟩
      refine hJ.constant (f := sideForm f g c) (fun s hs => ?_) ht ht'
      exact (tendsto_nhds_of_eventually_eq (eventually_sideForm_eq hf hg (isClosed_betaSet H)
        (isBranch_alphaCurve H (.inr i) (hnp s (hJs hs).1 (hJs hs).2)) fun hb => by
          obtain ⟨j, hj⟩ := mem_iUnion.1 hb
          exact disjoint_left.1 (H.circle_spec.1 j).2 hj (hδs s (hJs hs).1))).mono_left
        nhdsWithin_le_nhds
  obtain ⟨qp, hqp, hzp, hFp⟩ := hside (Ioo 0 δ₀) isPreconnected_Ioo
    (fun t ht => ⟨by rw [abs_of_pos ht.1]; exact ht.2, ht.1.ne'⟩)
    ⟨δ₀ / 2, half_pos hδ₀, half_lt_self hδ₀⟩
  obtain ⟨qm, hqm, hzm, hFm⟩ := hside (Ioo (-δ₀) 0) isPreconnected_Ioo
    (fun t ht => ⟨by rw [abs_of_neg ht.2]; linarith [ht.1], ht.2.ne⟩)
    ⟨-(δ₀ / 2), by linarith, by linarith⟩
  have hz0 : z 0 = 0 := by
    show H.endChart (c (Circle.exp 0)) = 0
    rw [hc0, hctr]
  have hzc : ContinuousOn z (Ioo (-δ₀) δ₀) :=
    H.endChart.continuousOn.comp hcont.continuousOn fun t ht =>
      hδs t (abs_lt.2 ⟨ht.1, ht.2⟩)
  -- the two sides are on different rays
  have hne : qp ≠ qm := by
    rintro rfl
    set a := δ₀ / 2 with ha
    have hap : a ∈ Ioo 0 δ₀ := ⟨half_pos hδ₀, half_lt_self hδ₀⟩
    have ham : -a ∈ Ioo (-δ₀) 0 := ⟨by linarith [hap.2], by linarith [hap.1]⟩
    obtain ⟨-, -, -, hpa⟩ := hray a (by rw [abs_of_pos hap.1]; exact hap.2) hap.1.ne'
    obtain ⟨-, -, -, hma⟩ := hray (-a) (by rw [abs_neg, abs_of_pos hap.1]; exact hap.2)
      (neg_ne_zero.2 hap.1.ne')
    set m := min ‖z a‖ ‖z (-a)‖ / 2 with hm
    have hm0 : 0 < m := half_pos (lt_min hpa hma)
    have hm1 : m < ‖z a‖ := (half_lt_self (lt_min hpa hma)).trans_le (min_le_left _ _)
    have hm2 : m < ‖z (-a)‖ := (half_lt_self (lt_min hpa hma)).trans_le (min_le_right _ _)
    obtain ⟨t, ht, htm⟩ := intermediate_value_Ioo hap.1.le
      (hzc.norm.mono fun s hs => ⟨by linarith [hs.1], by linarith [hs.2, hap.2]⟩)
      (show m ∈ Ioo ‖z 0‖ ‖z a‖ by simpa [hz0] using ⟨hm0, hm1⟩)
    obtain ⟨t', ht', htm'⟩ := intermediate_value_Ioo' (by linarith : -a ≤ 0)
      (hzc.norm.mono fun s hs => ⟨by linarith [hs.1, hap.2], by linarith [hs.2]⟩)
      (show m ∈ Ioo ‖z 0‖ ‖z (-a)‖ by simpa [hz0] using ⟨hm0, hm2⟩)
    have hzt : z t = z t' := by
      rw [hzp t ⟨ht.1, ht.2.trans hap.2⟩, hzm t' ⟨by linarith [ht'.1, hap.2], ht'.2⟩,
        show ‖z t‖ = m from htm, show ‖z t'‖ = m from htm']
    have hct : Circle.exp t = Circle.exp t' := hemb.injective (H.endChart.injOn
      (hδs t (by rw [abs_of_pos ht.1]; linarith [ht.2, hap.2]))
      (hδs t' (by rw [abs_of_neg ht'.2]; linarith [ht'.1, hap.2])) hzt)
    have := hexp t t' (by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2, ht'.1, ht'.2, hap.2])
      hct
    linarith [ht.1, ht'.2]
  -- a point on either side where the arc moves along its ray
  have hread : ∀ (J : Set ℝ) (q : Fin (4 * k)) (l r : ℝ), l < r → Ioo l r ⊆ J → IsOpen J →
      J ⊆ {t | |t| < δ₀ ∧ t ≠ 0} → Icc l r ⊆ Ioo (-δ₀) δ₀ →
      (∀ t ∈ J, z t = (‖z t‖ : ℂ) * Complex.exp ((H.angle q : ℂ) * I)) → ‖z l‖ ≠ ‖z r‖ →
      ∃ t ∈ Ioo l r, sideForm f g c t =
        if ‖z l‖ < ‖z r‖ then rayForm ρs σs q else -rayForm ρs σs q := by
    intro J q l r hlr hIJ hJo hJs hIcc hzq hne'
    set E := Complex.exp ((H.angle q : ℂ) * I)
    set R : ℝ → ℝ := fun t => (z t / E).re
    have hRJ : ∀ t ∈ J, R t = ‖z t‖ := fun t ht => by
      simp only [R]
      rw [hzq t ht, mul_div_cancel_right₀ _ (Complex.exp_ne_zero _), Complex.ofReal_re]
      simp [E, Complex.norm_exp_ofReal_mul_I]
    have hcR : ContinuousOn (fun t => ‖z t‖) (Icc l r) := (hzc.mono hIcc).norm
    have hRd : ∀ t ∈ Ioo l r, HasDerivAt (fun t => ‖z t‖) (deriv z t / E).re t := by
      intro t ht
      have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
        (((hzd t (hJs (hIJ ht)).1 (hJs (hIJ ht)).2).2.hasDerivAt).div_const E)
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [hJo.mem_nhds (hIJ ht)] with s hs using (hRJ s hs).symm
    obtain ⟨t, ht, hsl⟩ := exists_hasDerivAt_eq_slope (fun t => ‖z t‖) _ hlr hcR hRd
    refine ⟨t, ht, ?_⟩
    obtain ⟨hsm, hdz⟩ := hzd t (hJs (hIJ ht)).1 (hJs (hIJ ht)).2
    set a := (‖z r‖ - ‖z l‖) / (r - l) with ha
    have hd : HasDerivAt z ((a : ℂ) * E) t := by
      have h1 : HasDerivAt (fun s => (‖z s‖ : ℂ) * E) (((deriv z t / E).re : ℂ) * E) t :=
        ((hRd t ht).ofReal_comp).mul_const E
      rw [hsl] at h1
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [hJo.mem_nhds (hIJ ht)] with s hs using hzq s hs
    obtain ⟨-, -, -, hpos⟩ := hray t (hJs (hIJ ht)).1 (hJs (hIJ ht)).2
    have ha0 : a ≠ 0 := div_ne_zero (sub_ne_zero.2 hne'.symm) (sub_pos.2 hlr).ne'
    rw [sideForm_on_ray hfc hgc hsm (hδs t (hJs (hIJ ht)).1) hpos (hzq t (hIJ ht)) hd ha0]
    refine if_congr ?_ rfl rfl
    rw [ha, div_pos_iff_of_pos_right (sub_pos.2 hlr), sub_pos]
  set b := δ₀ / 2
  obtain ⟨-, -, -, hpb⟩ := hray b (by rw [abs_of_pos (half_pos hδ₀)]; exact half_lt_self hδ₀)
    (half_pos hδ₀).ne'
  obtain ⟨-, -, -, hmb⟩ := hray (-b) (by rw [abs_neg, abs_of_pos (half_pos hδ₀)]
                                         exact half_lt_self hδ₀)
    (neg_ne_zero.2 (half_pos hδ₀).ne')
  have hbb : b < δ₀ := half_lt_self hδ₀
  have hb0 : 0 < b := half_pos hδ₀
  obtain ⟨tp, htp, hp⟩ := hread (Ioo 0 δ₀) qp 0 b hb0 (Ioo_subset_Ioo le_rfl hbb.le) isOpen_Ioo
    (fun t ht => ⟨by rw [abs_of_pos ht.1]; exact ht.2, ht.1.ne'⟩)
    (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩) hzp (by simpa [hz0] using hpb.ne)
  obtain ⟨tm, htm, hm⟩ := hread (Ioo (-δ₀) 0) qm (-b) 0 (neg_neg_of_pos hb0)
    (Ioo_subset_Ioo (by linarith) le_rfl) isOpen_Ioo
    (fun t ht => ⟨by rw [abs_of_neg ht.2]; linarith [ht.1], ht.2.ne⟩)
    (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩) hzm (by simpa [hz0] using hmb.ne')
  rw [hz0, norm_zero, if_pos hpb] at hp
  rw [hz0, norm_zero, if_neg hmb.not_gt] at hm
  filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ hδ
  rw [hFp δ hδ tp ⟨htp.1, htp.2.trans hbb⟩, hp,
    hFm (-δ) ⟨by linarith [hδ.2], by linarith [hδ.1]⟩ tm ⟨by linarith [htm.1], htm.2⟩, hm]
  have hfib : Finset.univ.filter (fun q => Z.matching q = i) = {qp, qm} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro q hq
      rcases Finset.mem_insert.1 hq with rfl | hq
      · simpa using hqp
      · rw [Finset.mem_singleton.1 hq]; simpa using hqm
    · rw [Z.card_fiber i, Finset.card_pair hne]
  rw [hfib, Finset.sum_pair hne]
  ring

end BorderedFloer.IndexAdditivity
