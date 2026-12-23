/-
A zero of the equation in a chart family along a triangle is a holomorphic triangle.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.InteriorSmooth
import Canon.Lemmas.FloerAnalysis.GLUB.DiscInChart
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedEquation
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedWeak
import Canon.Lemmas.FloerAnalysis.TRI.TriangleChartDerivative
import Canon.Lemmas.FloerAnalysis.TRI.TriangleChartUniform
import Canon.Lemmas.FloerAnalysis.TRI.TriangleOfCharts

/-!
# Zeros of the equation in a chart are triangles

A section of class `W^{1,p}`, `2 < p < ∞`, of the punctured strip with small values that solves
the equation is smooth in the open strip and solves it classically there, by the interior
regularity of quasilinear Cauchy-Riemann systems.  In a chart family along a triangle it has the
limits at the three ends and the edge conditions, so it is the section of a Whitney triangle that
is holomorphic inside.

## Main results

* `FloerAnalysis.Punctured.contDiffOn_rep_of_ae_zero`,
  `FloerAnalysis.Punctured.contDiffOn_rep_of_zero`: interior regularity of a zero.
* `FloerAnalysis.exists_triangle_of_zero`: a zero is the section of a holomorphic triangle.
-/

open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Set Metric Filter HeegaardFloer

noncomputable section

namespace FloerAnalysis

namespace Punctured

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : Finset ℝ} {hC : IsSpaced C} {P : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {U : Set P} {ρ R : ℝ}
  {a : TR.LeadCoeff d P} {b : TR.ZeroCoeff d P}

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
/-- **Interior regularity.**  A section with values in a smaller ball that solves the equation
almost everywhere, for coefficients smooth over the open strip and squaring to `-1` there, is
smooth in the open strip and solves the equation there in classical derivatives. -/
theorem contDiffOn_rep_of_ae_zero (hp : 2 < p) (hp' : p ≠ ⊤) {c : P}
    (hA : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × (Fin d → ℂ) => a q.1 (c, q.2))
      (openStrip ×ˢ ball (0 : Fin d → ℂ) ρ))
    (hB : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × (Fin d → ℂ) => b q.1 (c, q.2))
      (openStrip ×ˢ ball (0 : Fin d → ℂ) ρ))
    (hA2 : ∀ q ∈ openStrip ×ˢ ball (0 : Fin d → ℂ) ρ, ∀ w,
      a q.1 (c, q.2) (a q.1 (c, q.2) w) = -w)
    {ξ : PuncturedSections d hC p} (hξ : ∃ r < ρ, ∀ x, ‖rep ξ x‖ ≤ r)
    (h0 : ∀ᵐ x ∂puncturedMeasure C,
      TR.jetExpr a (scaledZero C b) x (c, (ξ : Lp (TR.Jet d) p (puncturedMeasure C)) x) = 0) :
    ContDiffOn ℝ ∞ (rep ξ) openStrip ∧ ∀ x ∈ openStrip, fderiv ℝ (rep ξ) x (1, 0) +
      a x (c, rep ξ x) (fderiv ℝ (rep ξ) x (0, 1)) + b x (c, rep ξ x) = 0 := by
  replace hB := hB.neg
  obtain ⟨r, hrρ, hr⟩ := hξ
  have hae : ∀ᵐ x ∂puncturedMeasure C,
      unscale C x • ((ξ : Lp (TR.Jet d) p (puncturedMeasure C)) x).2.1 +
        a x (c, rep ξ x)
          (unscale C x • ((ξ : Lp (TR.Jet d) p (puncturedMeasure C)) x).2.2) +
        b x (c, rep ξ x) = 0 := by
    filter_upwards [h0, rep_ae_eq ξ] with x h₁ h₃
    have hσ : unscale C x * scale C x = 1 := by rw [mul_comm]; exact (scale_spec C x).2.2
    have h := congrArg (fun w => unscale C x • w) h₁
    simp only [TR.jetExpr, scaledZero, smul_zero, smul_add, smul_smul, hσ, one_smul, h₃] at h
    rw [map_smul]
    exact h
  have key : ∀ x ∈ openStrip, ∃ O : Set (ℝ × ℝ), IsOpen O ∧ x ∈ O ∧ O ⊆ openStrip ∧
      ContDiffOn ℝ ∞ (rep ξ) O ∧ ∀ z ∈ O, fderiv ℝ (rep ξ) z (1, 0) +
        a z (c, rep ξ z) (fderiv ℝ (rep ξ) z (0, 1)) = -b z (c, rep ξ z) := by
    intro x hx
    obtain ⟨O, hO, hxO, hOs, ⟨hws, hms⟩, hwt, hmt⟩ := exists_hasWeakPartial_rep ξ hx
    have hOS : O ⊆ puncturedStrip C := hOs.trans openStrip_subset_puncturedStrip
    have haeO := ae_restrict_of_ae_restrict_of_subset (hOS.trans puncturedStrip_subset)
      ((restrict_strip_absolutelyContinuous C).ae_le hae)
    refine ⟨O, hO, hxO, hOs, contDiffOn_of_weak_quasilinear hp hp' hO
      (isOpen_openStrip.prod isOpen_ball) hA hB hA2 ((continuousOn_rep ξ).mono hOS)
      (fun z hz => ⟨hOs hz, mem_ball_zero_iff.2 ((hr z).trans_lt hrρ)⟩)
      (fun K hK _ => hms.mono_measure (Measure.restrict_mono hK le_rfl))
      (fun K hK _ => hmt.mono_measure (Measure.restrict_mono hK le_rfl)) hws hwt ?_⟩
    exact haeO.mono fun z hz => eq_neg_of_add_eq_zero_left hz
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨O, hO, hxO, -, hsm, -⟩ := key x hx
    exact (hsm.contDiffAt (hO.mem_nhds hxO)).contDiffWithinAt
  · obtain ⟨O, -, hxO, -, -, heq⟩ := key x hx
    rw [heq x hxO, neg_add_cancel]

/-- The same for coefficients on the punctured strip and a zero of the equation. -/
theorem contDiffOn_rep_of_zero (hp : 2 < p) (hp' : p ≠ ⊤) (hab : IsPuncturedCoeff C U ρ R a b)
    {c : P} (hc : c ∈ U) {ξ : PuncturedSections d hC p} (hξ : ∃ r < ρ, ∀ x, ‖rep ξ x‖ ≤ r)
    (h0 : puncturedMap a b (c, ξ) = 0) :
    ContDiffOn ℝ ∞ (rep ξ) openStrip ∧ ∀ x ∈ openStrip, fderiv ℝ (rep ξ) x (1, 0) +
      a x (c, rep ξ x) (fderiv ℝ (rep ξ) x (0, 1)) + b x (c, rep ξ x) = 0 := by
  have hmap : MapsTo (fun q : (ℝ × ℝ) × (Fin d → ℂ) => (q.1, c, q.2))
      (openStrip ×ˢ ball (0 : Fin d → ℂ) ρ) (puncturedStrip C ×ˢ U ×ˢ ball 0 ρ) :=
    fun q hq => ⟨openStrip_subset_puncturedStrip hq.1, hc, hq.2⟩
  have hι : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × (Fin d → ℂ) => (q.1, c, q.2))
      (openStrip ×ˢ ball (0 : Fin d → ℂ) ρ) :=
    (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)).contDiffOn
  refine contDiffOn_rep_of_ae_zero hp hp' (hab.contDiffOn_lead.comp hι hmap)
    (hab.contDiffOn_zero.comp hι hmap) (fun q hq w => hab.sq_lead q.1
      (openStrip_subset_puncturedStrip hq.1) (c, q.2) (mk_mem_prod hc hq.2) w) hξ ?_
  obtain ⟨r, hrρ, hr⟩ := hξ
  have hval := puncturedMap_ae hp hp' hab (z := (c, ξ)) ⟨hc, r, hrρ, hr⟩
  rw [h0] at hval
  filter_upwards [hval, Lp.coeFn_zero (Fin d → ℂ) p (puncturedMeasure C)] with x h₁ h₂
  exact (h₂.symm.trans h₁).symm

end Punctured

open Punctured

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Tα Tβ Tγ : Set X} {x y v : X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)}
  {ρ R R₀ : ℝ}

/-- Along a filter on the punctured strip on which the zero section is a point, small sections
tend to that point. -/
theorem IsTriangleChart.tendsto_chart_of_small (h : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R)
    {ξ : ℝ × ℝ → Fin d → ℂ} {z : X} {α : Type*} {l : Filter α} {g : α → ℝ × ℝ}
    (hl : ∀ᶠ w in l, g w ∈ triangleStrip) (hz : ∀ᶠ w in l, Φ (g w, 0) = z)
    (hξ : Tendsto (fun w => ξ (g w)) l (𝓝 0)) :
    Tendsto (fun w => Φ (g w, ξ (g w))) l (𝓝 z) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hr : ρ / 2 < ρ := half_lt_self h.radius_pos
  obtain ⟨δ, hδ, hδd⟩ := h.exists_dist_chart_le hr (half_pos hε)
  filter_upwards [hl, hz, Metric.tendsto_nhds.1 hξ _ (lt_min hδ (half_pos h.radius_pos))]
    with w hw hwz hwξ
  rw [← hwz]
  exact (hδd _ hw _ (mem_closedBall.2 (hwξ.trans_le (min_le_right _ _)).le) 0
    (mem_closedBall_self (half_pos h.radius_pos).le)
    (hwξ.trans_le (min_le_left _ _))).trans_lt (half_lt_self hε)

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {J : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {p : ℝ≥0∞}
  [Fact (1 ≤ p)]

/-- **A zero is a triangle.**  A small zero of the equation of a family in a chart family along a
triangle is the section of a Whitney triangle that is smooth inside and solves the equation of
the family there. -/
theorem exists_triangle_of_zero (hp : 2 < p) (hp' : p ≠ ⊤)
    (h : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R)
    (hab : IsPuncturedCoeff {0} (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ R₀
      (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => J)
      (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => J))
    (hJ : ∀ z ∈ ball (0 : ℂ) 1, ∀ (q : X) (w : TangentSpace 𝓘(ℝ, Fin d → ℂ) q),
      J z q (J z q w) = -w)
    (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tβ ∩ Tγ) (hv : v ∈ Tα ∩ Tγ)
    {ξ : PuncturedSections d isSpaced_zero p} (hξ : ∃ r < ρ, ∀ q, ‖rep ξ q‖ ≤ r)
    (h0 : puncturedMap (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => J)
      (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => J) (0, ξ) = 0) :
    ∃ u : C(closedBall (0 : ℂ) 1, X), IsWhitneyTriangle Tα Tβ Tγ x y v u ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension u) (ball 0 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1,
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u) z Complex.I =
          J z (diskExtension u z)
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u) z (1 : ℂ))) ∧
      IsTriangleSection Φ ρ (rep ξ) u := by
  obtain ⟨hsm, heq⟩ := contDiffOn_rep_of_zero hp hp' hab (mem_univ _) hξ h0
  obtain ⟨r, hrρ, hr⟩ := hξ
  have hball : ∀ q, rep ξ q ∈ ball (0 : Fin d → ℂ) ρ := fun q =>
    mem_ball_zero_iff.2 ((hr q).trans_lt hrρ)
  have hmemV : ∀ q ∈ triangleStrip, (q, rep ξ q) ∈ V := fun q hq =>
    h.subset_source ⟨hq, hball q⟩
  set g : ℂ → ℝ × ℝ := fun w => (w.re, w.im)
  have hg : ∀ w : ℂ, w.re ∈ Icc (0 : ℝ) 1 → w ≠ 0 → g w ∈ triangleStrip := fun w hw hne =>
    ⟨⟨hw, mem_univ _⟩, fun h' => hne (Complex.ext (congrArg Prod.fst h') (congrArg Prod.snd h'))⟩
  have hgc : Continuous g := Complex.continuous_re.prodMk Complex.continuous_im
  have hend : ∀ {z : X} {l : Filter ℂ}, (∀ᶠ w in l, w.re ∈ Icc (0 : ℝ) 1 ∧ w ≠ 0) →
      (∀ᶠ w in l, Φ (g w, 0) = z) →
      (∀ T : ℝ, ∀ᶠ w in l, T ≤ |w.im| ∨ cornerSize 0 w ≤ Real.exp (-(2 * Real.pi * T))) →
      Tendsto (fun w => Φ (g w, rep ξ (g w))) l (𝓝 z) := by
    intro z l hl hz hfar
    refine h.tendsto_chart_of_small (hl.mono fun w hw => hg w hw.1 hw.2) hz
      (Metric.tendsto_nhds.2 fun ε hε => ?_)
    obtain ⟨T, hT⟩ := exists_norm_rep_le_of_end hp hp' ξ (half_pos hε)
    filter_upwards [hl, hfar T] with w hw hwT
    rw [dist_zero_right]
    refine (hT (g w) (puncturedStrip_zero ▸ hg w hw.1 hw.2) ?_).trans_lt (half_lt_self hε)
    refine hwT.imp id fun hc => ⟨0, Finset.mem_singleton_self 0, ?_⟩
    simpa [g, Complex.equivRealProdCLM_symm_apply, Complex.re_add_im] using hc
  have hne0 : ∀ {F : Filter ℝ}, (∀ᶠ t in F, t ≠ 0) →
      ∀ᶠ w in comap Complex.im F ⊓ 𝓟 {w : ℂ | w.re ∈ Icc (0 : ℝ) 1},
        w.re ∈ Icc (0 : ℝ) 1 ∧ w ≠ 0 := fun {F} hF => by
    filter_upwards [(tendsto_comap.mono_left inf_le_left).eventually hF,
      mem_inf_of_right (mem_principal_self _)] with w hw hws
    exact ⟨hws, fun h0 => hw (by simp [h0])⟩
  have hbot : Tendsto (fun w => Φ (g w, rep ξ (g w)))
      (comap Complex.im atBot ⊓ 𝓟 {w : ℂ | w.re ∈ Icc (0 : ℝ) 1}) (𝓝 x) := by
    refine hend (hne0 (eventually_ne_atBot 0)) ?_ fun T => ?_
    · filter_upwards [hne0 (eventually_ne_atBot 0),
        (tendsto_comap.mono_left inf_le_left).eventually (eventually_lt_atBot (-R))] with w hw hlt
      exact h.zero_neg _ (h.zero_mem (hg w hw.1 hw.2)) hlt
    · filter_upwards [(tendsto_comap.mono_left inf_le_left).eventually
        (eventually_le_atBot (-|T|))] with w hw
      exact Or.inl (by linarith [le_abs_self T, neg_le_abs w.im])
  have htop : Tendsto (fun w => Φ (g w, rep ξ (g w)))
      (comap Complex.im atTop ⊓ 𝓟 {w : ℂ | w.re ∈ Icc (0 : ℝ) 1}) (𝓝 v) := by
    refine hend (hne0 (eventually_ne_atTop 0)) ?_ fun T => ?_
    · filter_upwards [hne0 (eventually_ne_atTop 0),
        (tendsto_comap.mono_left inf_le_left).eventually (eventually_gt_atTop R)] with w hw hlt
      exact h.zero_pos _ (h.zero_mem (hg w hw.1 hw.2)) hlt
    · filter_upwards [(tendsto_comap.mono_left inf_le_left).eventually
        (eventually_ge_atTop |T|)] with w hw
      exact Or.inl (by linarith [le_abs_self T, le_abs_self w.im])
  have hmid : Tendsto (fun w => Φ (g w, rep ξ (g w)))
      (𝓝[{w : ℂ | w.re ∈ Icc (0 : ℝ) 1} \ {0}] 0) (𝓝 y) := by
    have hl : ∀ᶠ w in 𝓝[{w : ℂ | w.re ∈ Icc (0 : ℝ) 1} \ {0}] 0,
        w.re ∈ Icc (0 : ℝ) 1 ∧ w ≠ 0 := eventually_mem_nhdsWithin.mono fun w hw => ⟨hw.1, hw.2⟩
    refine hend hl ?_ fun T => ?_
    · obtain ⟨δ, hδ, -, hdeep⟩ := exists_cornerCoord_lt R
      have hδ' : ∀ᶠ w in 𝓝 (0 : ℂ), ‖g w‖ ≤ δ :=
        (hgc.norm.tendsto' 0 0 (by simp [g, Prod.norm_def])).eventually (eventually_le_nhds hδ)
      filter_upwards [hl, nhdsWithin_le_nhds hδ'] with w hw hwδ
      exact h.zero_corner _ (hg w hw.1 hw.2) (hdeep _ (hg w hw.1 hw.2) hwδ)
    · have hT : ∀ᶠ w in 𝓝 (0 : ℂ), cornerSize 0 w ≤ Real.exp (-(2 * Real.pi * T)) := by
        have hc : Continuous fun w : ℂ => cornerSize 0 w := by
          simp only [cornerSize, cornerExp]; fun_prop
        exact (hc.tendsto' 0 0 (by simp [cornerSize, cornerExp])).eventually
          (eventually_le_nhds (Real.exp_pos _))
      exact (hT.filter_mono nhdsWithin_le_nhds).mono fun w hw => Or.inr hw
  obtain ⟨u, hux, huy, huv, hu⟩ := exists_continuousMap_of_ends
    (f := fun w => Φ (g w, rep ξ (g w)))
    (h.contMDiffOn.continuousOn.comp
      ((hgc.continuousOn.prodMk ((continuousOn_rep ξ).comp hgc.continuousOn
        fun w hw => puncturedStrip_zero ▸ hg w hw.1 hw.2)))
      fun w hw => hmemV _ (hg w hw.1 hw.2)) hbot htop hmid
  have hform : ∀ q ∈ triangleStrip, stripForm u q = Φ (q, rep ξ q) := by
    intro q hq
    obtain ⟨hb, hne⟩ := trianglePoint_mem hq
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hne
    have he : stripForm u q = u ⟨trianglePoint q, hb⟩ := by
      show diskExtension u (trianglePoint q) = _
      rw [diskExtension, dif_pos hb]
    rw [he, hu _ hne.1 hne.2.1 hne.2.2]
    simp [g, trianglePoint, stripInv_stripMap (w := q.1 + q.2 * Complex.I)
      (by simpa using hq.1.1)]
  have hopen : ∀ q ∈ openStrip, q ∈ triangleStrip := fun q hq =>
    puncturedStrip_zero ▸ openStrip_subset_puncturedStrip hq
  have hS : openStrip ∩ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) = openStrip :=
    inter_eq_left.2 (prod_mono Ioo_subset_Icc_self subset_rfl)
  have hev : ∀ q ∈ openStrip, stripForm u =ᶠ[𝓝 q] fun q => Φ (q, rep ξ q) := fun q hq =>
    eventually_of_mem (isOpen_openStrip.mem_nhds hq) fun q' hq' => hform q' (hopen q' hq')
  have hsol : IsStripSolution Tβ Tα (fun q : ℝ × ℝ => J (discChart 1 (q.1 + q.2 * Complex.I)))
      openStrip (cornerForm 1 (diskExtension u)) := by
    have hcf : cornerForm 1 (diskExtension u) = stripForm u := by
      funext q
      simp [cornerForm, discChart, stripForm]
    rw [hcf]
    refine ⟨isOpen_openStrip, ?_, fun q hq => ?_, fun t ht => ?_, fun t ht => ?_⟩
    · rw [hS]
      exact ((h.contMDiffOn.comp (contDiff_id.contMDiff.contMDiffOn.prodMk_space
        hsm.contMDiffOn) fun q hq => hmemV q (hopen q hq))).congr
        fun q hq => hform q (hopen q hq)
    · have hq' : q ∈ openStrip := hq.1
      have hpV := hmemV q (hopen q hq')
      have he : fderiv ℝ (rep ξ) q (1, 0) +
          GLUB.chartA Φ (fun _ => J (trianglePoint q)) (q, rep ξ q)
            (fderiv ℝ (rep ξ) q (0, 1)) +
          GLUB.chartB Φ (fun _ => J (trianglePoint q)) (q, rep ξ q) = 0 := heq q hq'
      have hflat := (GLUB.equation_iff_chart_equation (J := fun _ => J (trianglePoint q))
        ((h.contMDiffOn.contMDiffAt (h.isOpen_source.mem_nhds hpV)).mdifferentiableAt (by simp))
        ((hsm.contDiffAt (isOpen_openStrip.mem_nhds hq')).differentiableAt (by simp))
        (h.isInvertible _ hpV)).2 he
      simp only [GLUB.flatDeriv] at hflat
      rw [← (hev q hq').mfderiv_eq, ← hform q (hopen q hq')] at hflat
      simp only [discChart, one_mul]
      exact hflat
    · exact absurd ht.1.1 (lt_irrefl _)
    · exact absurd ht.1.2 (lt_irrefl _)
  have hin : ∀ z ∈ ball (0 : ℂ) 1, ((stripInv z).re, (stripInv z).im) ∈ openStrip := fun z hz =>
    ⟨⟨re_stripInv_pos (mem_ball_zero_iff.1 hz), re_stripInv_lt_one (mem_ball_zero_iff.1 hz)⟩,
      mem_univ _⟩
  have hsub : ball (0 : ℂ) 1 ⊆ closedBall 0 1 \ {-Complex.I, Complex.I} := fun z hz =>
    ⟨ball_subset_closedBall hz, fun h' => by rcases h' with rfl | rfl <;> simp at hz⟩
  have hcirc : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → (z : ℂ) ≠ -Complex.I →
      (z : ℂ) ≠ Complex.I → (z : ℂ).re ≠ 0 := fun z hz1 hI hI' h0 => by
    have h1 : (z : ℂ).im ^ 2 = 1 := by
      have := Complex.sq_norm (z : ℂ)
      rw [hz1, Complex.normSq_apply, h0] at this
      linarith
    rcases sq_eq_one_iff.1 h1 with h' | h'
    · exact hI' (Complex.ext (by simp [h0]) (by simp [h']))
    · exact hI (Complex.ext (by simp [h0]) (by simp [h']))
  have hleft : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → (z : ℂ) ≠ -Complex.I →
      (z : ℂ) ≠ -1 → (z : ℂ) ≠ Complex.I → (z : ℂ).re ≤ 0 →
      u z = Φ ((0, (stripInv z).im), rep ξ (0, (stripInv z).im)) ∧ (stripInv z).im ≠ 0 ∧
        (0 < (z : ℂ).im ↔ 0 < (stripInv z).im) := fun z hz1 hI h1 hI' hre => by
    have hm := re_stripInv_mem (mem_closedBall_zero_iff.1 z.2) hI hI'
    have hback := stripMap_stripInv_of_ne (mem_closedBall_zero_iff.1 z.2) hI hI'
    have hs := re_stripInv_eq_zero hz1 (lt_of_le_of_ne hre (hcirc z hz1 hI hI'))
    refine ⟨?_, fun h' => h1 ?_, ?_⟩
    · rw [hu z hI h1 hI', show g (stripInv z) = (0, (stripInv z).im) from Prod.ext hs rfl]
    · rw [← hback, show stripInv z = 0 from Complex.ext hs h', stripMap_zero_eq]
    · conv_lhs => rw [← hback]
      exact im_stripMap_pos_iff hm
  refine ⟨u, ⟨hux, huy, huv, ?_, ?_, ?_⟩, fun z hz =>
    (contMDiffWithinAt_of_cornerForm hsol (hsub hz) (hin z hz)).mono hsub,
    fun z hz => mfderiv_I_eq_of_isStripSolution hJ hsol hz (hin z hz),
    ⟨r, hrρ, fun q _ => hr q⟩, hform⟩
  all_goals intro z hz1 hre
  · by_cases hI : (z : ℂ) = -Complex.I
    · exact hux z hI ▸ hx.1
    by_cases hI' : (z : ℂ) = Complex.I
    · exact huv z hI' ▸ hv.1
    have hne : (z : ℂ) ≠ -1 := fun h' => by rw [h'] at hre; norm_num at hre
    rw [hu z hI hne hI', show g (stripInv z) = (1, (stripInv z).im) from
      Prod.ext (re_stripInv_eq_one hz1 (lt_of_le_of_ne hre (hcirc z hz1 hI hI').symm)) rfl]
    exact (h.edge_one _ _ (hball _)).2 (rep_mem_edge ξ (Or.inr rfl))
  · intro him
    by_cases hI : (z : ℂ) = -Complex.I
    · exact hux z hI ▸ hx.2
    by_cases h1 : (z : ℂ) = -1
    · exact huy z h1 ▸ hy.1
    obtain ⟨he, hne, hpos⟩ := hleft z hz1 hI h1
      (fun h' => by rw [h'] at him; norm_num at him) hre
    rw [he]
    exact (h.edge_lower _ (lt_of_le_of_ne (not_lt.1 fun h' => him.not_gt (hpos.2 h')) hne) _
      (hball _)).2 (rep_mem_edge ξ (Or.inl rfl))
  · intro him
    by_cases hI : (z : ℂ) = Complex.I
    · exact huv z hI ▸ hv.2
    by_cases h1 : (z : ℂ) = -1
    · exact huy z h1 ▸ hy.2
    obtain ⟨he, hne, hpos⟩ := hleft z hz1
      (fun h' => by rw [h'] at him; norm_num at him) h1 hI hre
    have hlt : 0 < (z : ℂ).im := him.lt_of_ne fun h' => h1 (Complex.ext ?_ (by simp [← h']))
    · rw [he]
      exact (h.edge_upper _ (hpos.1 hlt) _ (hball _)).2 (rep_mem_edge ξ (Or.inl rfl))
    · have := Complex.sq_norm (z : ℂ)
      rw [hz1, Complex.normSq_apply, ← h'] at this
      simp only [Complex.neg_re, Complex.one_re]
      nlinarith

end FloerAnalysis
