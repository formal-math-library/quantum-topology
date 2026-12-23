/-
Zeros of the equation in a chart family are holomorphic discs.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.InteriorSmooth
import Canon.Lemmas.FloerAnalysis.GLUA.StripJetSpace
import Canon.Lemmas.FloerAnalysis.GLUB.DiscInChart
import Canon.Lemmas.FloerAnalysis.GLUB.RepLimits
import Canon.Lemmas.FloerAnalysis.TR.DiscChart

/-!
# The disc of a zero

In a chart family along the strip a section of class `W^{1,p}` with small values that solves the
equation almost everywhere is smooth inside the strip and is the section of a holomorphic Whitney
disc.  Conversely the equation holds in `L^p` for the section of such a disc.

## Main statements

* `FloerAnalysis.GLUB.exists_disc_of_zero`: the disc of a zero.
* `FloerAnalysis.GLUB.op_eq_zero_of_disc`: the zero of a disc.
-/

open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Set Metric Filter
open HeegaardFloer (IsWhitneyDisk IsHolomorphicDisk IsAlmostComplexPath)

noncomputable section

namespace FloerAnalysis.GLUB

section WeakInterior

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- Weak derivatives on the closed (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) are weak derivatives on the open strip. -/
theorem hasWeakPartial_openStrip {v : ℝ × ℝ} {f g : ℝ × ℝ → V}
    (h : HasWeakPartial (Icc (0 : ℝ) 1 ×ˢ univ) v f g) :
    HasWeakPartial (Ioo (0 : ℝ) 1 ×ˢ univ) v f g := by
  have e : (volume : Measure (ℝ × ℝ)).restrict (Ioo (0 : ℝ) 1 ×ˢ univ) =
      volume.restrict (Icc (0 : ℝ) 1 ×ˢ univ) := by
    rw [← CR.interior_strip, LP.restrict_interior_strip]
  intro w hw hc hs
  rw [(isOpen_Ioo.prod isOpen_univ).interior_eq, ← CR.interior_strip] at hs
  simpa only [IntegrableOn, e] using h w hw hc hs

end WeakInterior

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  {J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The leading coefficient in a chart squares to `-1`. -/
theorem chartA_chartA {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {q : (ℝ × ℝ) × (Fin d → ℂ)}
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (x : X) (v : TangentSpace 𝓘(ℝ, Fin d → ℂ) x),
      J s x (J s x v) = -v)
    (hq : q.1.1 ∈ Icc (0 : ℝ) 1) (hinv : (fibreDeriv Φ q).IsInvertible) (v : Fin d → ℂ) :
    chartA Φ J q (chartA Φ J q v) = -v := by
  have h : ∀ w : Fin d → ℂ,
      flatPath J q.1.1 (Φ q) (flatPath J q.1.1 (Φ q) w) = -w := hJ _ hq (Φ q)
  simp only [chartA, ContinuousLinearMap.comp_apply, hinv.self_apply_inverse, h, map_neg,
    hinv.inverse_apply_self]

variable {Tα Tβ : Set X} {x y : X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)}
  {ρ R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {K : ℝ}
  {c : Coefficients (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) p (Fin d → ℂ)}

/-- The coefficients `c` are those of the equation for `J` in the chart `Φ` on the ball of their
radius, which is less than the radius `ρ` of the chart. -/
structure IsChartCoefficients (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X)
    (J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (ρ : ℝ) (c : Coefficients (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) p (Fin d → ℂ)) : Prop where
  /-- The ball is inside the chart. -/
  radius_lt : c.radius < ρ
  /-- The coefficient of `∂ξ/∂t`. -/
  a_eq : ∀ q ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)), ∀ v ∈ closedBall (0 : Fin d → ℂ) c.radius, c.a q v = chartA Φ J (q, v)
  /-- The term of order zero. -/
  b_eq : ∀ q ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)), ∀ v ∈ closedBall (0 : Fin d → ℂ) c.radius, c.b q v = chartB Φ J (q, v)

variable {hW : GLUA.IsJetSpace (stripBoundarySpace (fun _ => CR.realSubspace d)
    (fun _ => CR.realSubspace d) p) GLUA.isTimeInvariant_strip K}

/-- A section with small values that solves the equation in a chart family is the section of a
holomorphic Whitney disc. -/
theorem exists_disc_of_zero (hp : 2 < p) (hp' : p ≠ ⊤)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (hchart : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (hc : IsChartCoefficients Φ J ρ c)
    (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tα ∩ Tβ) {ξ : TR.StripSections d p}
    (hsup : ∀ q, ‖CR.rep ξ q‖ ≤ c.radius) (hzero : c.op hW.jets ξ = 0) :
    ∃ u : C(closedBall (0 : ℂ) 1, X), IsWhitneyDisk Tα Tβ x y u ∧
      IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u ∧ TR.IsSectionOf Φ ρ ξ u := by
  set f := CR.rep ξ
  set U : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ univ
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_univ
  have hUS : U ⊆ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := prod_mono Ioo_subset_Icc_self subset_rfl
  have hfV : ∀ q ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)), (q, f q) ∈ V := fun q hq => hchart.subset_source
    (mk_mem_prod (show q ∈ HeegaardFloer.strip from hq)
      (mem_ball_zero_iff.2 ((hsup q).trans_lt hc.radius_lt)))
  set O : Set ((ℝ × ℝ) × (Fin d → ℂ)) := V ∩ U ×ˢ univ
  obtain ⟨ha, hb⟩ := contDiffOn_chartA_and_chartB hchart.isOpen_source hchart.contMDiffOn
    hchart.isInvertible hJ
  have hsub : O ⊆ V ∩ {q | q.1.1 ∈ Icc (0 : ℝ) 1} := fun q hq =>
    ⟨hq.1, Ioo_subset_Icc_self hq.2.1.1⟩
  have hμ : (volume : Measure (ℝ × ℝ)).restrict U ≤ volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :=
    Measure.restrict_mono_set _ hUS
  have hval := CR.rep_ae_eq ξ
  have hin : c.InBall hW.jets ξ := by
    filter_upwards [hW.coeFn_jets ξ, hval] with q h h'
    rw [mem_closedBall_zero_iff, h.1]
    exact (congrArg norm h').trans_le (hsup q)
  have hmem := Lp.memLp (CR.jet ξ)
  have heq : ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)).restrict U, (CR.jet ξ q).2.1 +
      chartA Φ J (q, f q) ((CR.jet ξ q).2.2) = -chartB Φ J (q, f q) := by
    refine ae_mono hμ ?_
    filter_upwards [c.coeFn_op hW.jets hin, Lp.coeFn_zero (Fin d → ℂ) p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))),
      hW.coeFn_jets ξ, hval, ae_restrict_mem CR.measurableSet_strip] with q h h0 hj h' hq
    rw [hzero, h0] at h
    obtain ⟨h1, h2, h3⟩ := hj
    have hv : ((ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))) q).1 = f q := h'
    have hball : f q ∈ closedBall (0 : (Fin d → ℂ)) c.radius := mem_closedBall_zero_iff.2 (hsup q)
    simp only [Coefficients.opFun, quasilinear, h1, h2, h3, hv, hc.a_eq q hq _ hball,
      hc.b_eq q hq _ hball, Pi.zero_apply] at h
    exact eq_neg_of_add_eq_zero_left h.symm
  obtain ⟨hsm, hde⟩ := contDiffOn_of_weak_quasilinear hp hp' hU
    (hchart.isOpen_source.inter (hU.prod isOpen_univ) : IsOpen O) (ha.mono hsub)
    (hb.neg.mono hsub) (fun q hq v => chartA_chartA hJ.1 (hsub hq).2
      (hchart.isInvertible _ hq.1) v)
    ((CR.continuousOn_rep ξ).mono hUS) (fun q hq => ⟨hfV q (hUS hq), hq, mem_univ _⟩)
    (fun L hL _ => (((ContinuousLinearMap.fst ℝ (Fin d → ℂ) (Fin d → ℂ)).comp
      (ContinuousLinearMap.snd ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ)))).comp_memLp' hmem).mono_measure
        (Measure.restrict_mono_set _ (hL.trans hUS)))
    (fun L hL _ => (((ContinuousLinearMap.snd ℝ (Fin d → ℂ) (Fin d → ℂ)).comp
      (ContinuousLinearMap.snd ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ)))).comp_memLp' hmem).mono_measure
        (Measure.restrict_mono_set _ (hL.trans hUS)))
    (hasWeakPartial_openStrip (ξ.2.1.1.congr hval ae_eq_rfl))
    (hasWeakPartial_openStrip (ξ.2.1.2.congr hval ae_eq_rfl)) heq
  obtain ⟨hlim₀, hlim₁⟩ := tendsto_rep_zero hp hp' ξ
  have hlim : ∀ (l : Filter (ℝ × ℝ)) (t₀ : ℝ) (z : X), Tendsto f l (𝓝 0) →
      (∀ᶠ q in l, q ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ∧ Φ (q, f q) = Φ ((q.1, t₀), f q)) →
      (∀ s ∈ Icc (0 : ℝ) 1, Φ ((s, t₀), 0) = z) → Tendsto (fun q => Φ (q, f q)) l (𝓝 z) := by
    intro l t₀ z hf hev hz
    refine Filter.tendsto_def.2 fun N hN => ?_
    have hnhds : ∀ᶠ v in 𝓝 (0 : (Fin d → ℂ)), ∀ s ∈ Icc (0 : ℝ) 1, Φ ((s, t₀), v) ∈ N := by
      refine (isCompact_Icc.eventually_forall_of_forall_eventually
        (P := fun v s => Φ ((s, t₀), v) ∈ N) fun s hs => ?_)
      have hs' : ((s, t₀), (0 : (Fin d → ℂ))) ∈ V :=
        hchart.subset_source ⟨⟨hs, mem_univ _⟩, mem_ball_self hchart.radius_pos⟩
      have hcont : ContinuousAt (fun z : (Fin d → ℂ) × ℝ => Φ ((z.2, t₀), z.1)) (0, s) :=
        (hchart.contMDiffOn.continuousOn.continuousAt (hchart.isOpen_source.mem_nhds hs')).comp
          (x := ((0 : (Fin d → ℂ)), s)) (f := fun z : (Fin d → ℂ) × ℝ => ((z.2, t₀), z.1)) (by fun_prop)
      exact hcont.eventually (show ∀ᶠ w in 𝓝 (Φ ((s, t₀), 0)), w ∈ N by rwa [hz s hs])
    filter_upwards [hev, hf.eventually hnhds] with q ⟨hq, he⟩ hqN
    show Φ (q, f q) ∈ N
    rw [he]
    exact hqN q.1 hq.1
  have hR := hchart.time_nonneg
  have htop : Tendsto (fun q => Φ (q, f q)) stripTop (𝓝 y) := by
    refine hlim _ (R + 1) y hlim₁ ?_ fun s hs => hchart.zero_pos _
      (hchart.subset_source ⟨⟨hs, mem_univ _⟩, mem_ball_self hchart.radius_pos⟩)
      (show R < R + 1 by linarith)
    filter_upwards [mem_inf_of_left (preimage_mem_comap (Ioi_mem_atTop R)),
      mem_inf_of_right (mem_principal_self _)] with q hq hqs
    exact ⟨hqs, (hchart.static_pos _ _ (hfV q hqs) (mem_Ioi.1 hq) (lt_add_one R)).2⟩
  have hbot : Tendsto (fun q => Φ (q, f q)) stripBot (𝓝 x) := by
    refine hlim _ (-R - 1) x hlim₀ ?_ fun s hs => hchart.zero_neg _
      (hchart.subset_source ⟨⟨hs, mem_univ _⟩, mem_ball_self hchart.radius_pos⟩)
      (show -R - 1 < -R by linarith)
    filter_upwards [mem_inf_of_left (preimage_mem_comap (Iio_mem_atBot (-R))),
      mem_inf_of_right (mem_principal_self _)] with q hq hqs
    exact ⟨hqs, (hchart.static_neg _ _ (hfV q hqs) (mem_Iio.1 hq)
      (show -R - 1 < -R by linarith)).2⟩
  have hball : ∀ q, f q ∈ ball (0 : (Fin d → ℂ)) ρ := fun q =>
    mem_ball_zero_iff.2 ((hsup q).trans_lt hc.radius_lt)
  obtain ⟨u, hu, hhol, hform⟩ := exists_disc_of_section hJ.1 hchart.isOpen_source
    hchart.contMDiffOn hchart.isInvertible (CR.continuousOn_rep ξ) hfV hsm
    (fun q hq => by rw [hde q ⟨hq, mem_univ _⟩, neg_add_cancel]) hbot htop
    (fun t => (hchart.edge_zero t _ (hball _)).2 (CR.rep_mem_left ξ t))
    (fun t => (hchart.edge_one t _ (hball _)).2 (CR.rep_mem_right ξ t)) hx hy
  exact ⟨u, hu, hhol, ⟨c.radius, hc.radius_lt, hsup⟩, hform⟩

/-- A section of the jet space whose representative is a section of a holomorphic disc in the
chart family solves the equation in `L^p`. -/
theorem op_eq_zero_of_disc (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (hchart : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (hc : IsChartCoefficients Φ J ρ c)
    {u : C(closedBall (0 : ℂ) 1, X)} (hu : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u)
    {g : ℝ × ℝ → Fin d → ℂ} (hg : ∀ q ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)), ‖g q‖ ≤ c.radius)
    (hform : ∀ q ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)), HeegaardFloer.diskExtension u (HeegaardFloer.stripMap
      (Complex.equivRealProdCLM.symm q)) = Φ (q, g q))
    (hgd : ∀ q ∈ Ioo (0 : ℝ) 1 ×ˢ univ, DifferentiableAt ℝ g q) {ξ : TR.StripSections d p}
    (hjet : ⇑(CR.jet ξ) =ᵐ[volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))]
      fun q => (g q, fderivWithin ℝ g (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) q (1, 0), fderivWithin ℝ g (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) q (0, 1))) :
    c.op hW.jets ξ = 0 := by
  have hmemU : ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)).restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)), q ∈ Ioo (0 : ℝ) 1 ×ˢ univ := by
    show ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)).restrict (Icc (0 : ℝ) 1 ×ˢ univ),
      q ∈ Ioo (0 : ℝ) 1 ×ˢ univ
    rw [← LP.restrict_interior_strip, CR.interior_strip]
    exact ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)
  have hin : c.InBall hW.jets ξ := by
    filter_upwards [hW.coeFn_jets ξ, hjet, ae_restrict_mem CR.measurableSet_strip] with q h h' hq
    rw [mem_closedBall_zero_iff, h.1]
    exact (congrArg (fun j => ‖j.1‖) h').trans_le (hg q hq)
  refine Lp.ext ((c.coeFn_op hW.jets hin).trans ?_)
  filter_upwards [Lp.coeFn_zero (Fin d → ℂ) p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))), hW.coeFn_jets ξ, hjet,
    hmemU] with q h0 hj h' hqU
  obtain ⟨h1, h2, h3⟩ := hj
  have hqS : q ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := ⟨Ioo_subset_Icc_self hqU.1, mem_univ _⟩
  have hnhds : (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ∈ 𝓝 q :=
    mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hqU)
      (prod_mono Ioo_subset_Icc_self subset_rfl)
  have hball : g q ∈ closedBall (0 : Fin d → ℂ) c.radius := mem_closedBall_zero_iff.2 (hg q hqS)
  have hqV : (q, g q) ∈ V :=
    hchart.subset_source ⟨hqS, mem_ball_zero_iff.2 ((hg q hqS).trans_lt hc.radius_lt)⟩
  have h := flat_equation_of_isHolomorphicDisk hJ.1 hu (p := q) hqU.1
  have hev : stripForm u =ᶠ[𝓝 q] fun q => Φ (q, g q) :=
    mem_of_superset hnhds fun r hr => (StripDisc.stripForm_eq u r).trans (hform r hr)
  have he := (equation_iff_chart_equation (J := J)
    ((hchart.contMDiffOn.contMDiffAt (hchart.isOpen_source.mem_nhds hqV)).mdifferentiableAt
      (by simp)) (hgd q hqU) (hchart.isInvertible _ hqV)).1 (by
        simp only [flatDeriv] at h ⊢
        rw [hev.mfderiv_eq, hev.eq_of_nhds] at h
        exact h)
  have hv : (ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))) q =
      (g q, fderivWithin ℝ g (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) q (1, 0), fderivWithin ℝ g (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) q (0, 1)) := h'
  simp only [Coefficients.opFun, quasilinear, h1, h2, h3, hv, hc.a_eq q hqS _ hball,
    hc.b_eq q hqS _ hball, fderivWithin_of_mem_nhds hnhds, he, h0, Pi.zero_apply]

end FloerAnalysis.GLUB
