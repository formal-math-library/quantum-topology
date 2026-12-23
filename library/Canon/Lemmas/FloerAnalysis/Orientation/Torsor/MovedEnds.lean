/-
The ends of representatives moved in a chart.
-/
import Canon.Lemmas.Analysis.EndomorphismInverse
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.Ends
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.Moved

/-!
# Ends of moved representatives

A representative moved inside a chart around the point at one of its ends keeps that end, and a
family of moves that tend to the point uniformly settles uniformly.

## Main results

* `FloerAnalysis.Orientation.endLimit_moved`, `FloerAnalysis.Orientation.hasEnd_moved`: the end of a
  moved representative.
* `FloerAnalysis.Orientation.hasUniformEnd_moved`: the ends of a family of moves.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {χ : OpenPartialHomeomorph X (Fin d → ℂ)}

/-- Where the change from the preferred chart at `z` to `χ` is defined. -/
def changeDomain (χ : OpenPartialHomeomorph X (Fin d → ℂ)) (z : X) : Set (Fin d → ℂ) :=
  (chartAt (Fin d → ℂ) z).target ∩ (chartAt (Fin d → ℂ) z).symm ⁻¹' χ.source

/-- The change of coordinates from the preferred chart at `z` to `χ`. -/
def chartChange (χ : OpenPartialHomeomorph X (Fin d → ℂ)) (z : X) (w : Fin d → ℂ) : Fin d → ℂ :=
  χ ((chartAt (Fin d → ℂ) z).symm w)

/-- The move from `a` to `b`, written in the preferred chart at `z`. -/
def moveInChart (χ : OpenPartialHomeomorph X (Fin d → ℂ)) (z : X)
    (q : (Fin d → ℂ) × (Fin d → ℂ)) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  Ring.inverse (fderiv ℝ (chartChange χ z) q.2) * fderiv ℝ (chartChange χ z) q.1

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The domain of the change is open. -/
theorem isOpen_changeDomain (z : X) : IsOpen (changeDomain χ z) :=
  (chartAt (Fin d → ℂ) z).isOpen_inter_preimage_symm χ.open_source

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The image of a point of both domains. -/
theorem mem_changeDomain {z q : X} (hq : q ∈ χ.source)
    (hz : q ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source) :
    extChartAt 𝓘(ℝ, Fin d → ℂ) z q ∈ changeDomain χ z := by
  rw [extChartAt_source] at hz
  refine ⟨(chartAt (Fin d → ℂ) z).map_source hz, ?_⟩
  show (chartAt (Fin d → ℂ) z).symm (chartAt (Fin d → ℂ) z q) ∈ χ.source
  rwa [(chartAt (Fin d → ℂ) z).left_inv hz]

variable (hχ : χ ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin d → ℂ) ∞ X)
include hχ

/-- The change of coordinates is smooth. -/
theorem contDiffOn_chartChange (z : X) :
    ContDiffOn ℝ ∞ (chartChange χ z) (changeDomain χ z) :=
  contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_of_mem_maximalAtlas hχ).comp
    ((contMDiffOn_chart_symm (x := z)).mono inter_subset_left) fun _ hw => hw.2)

/-- Its derivative is invertible, and the derivative of `χ` factors through it. -/
theorem exists_fderiv_chartChange {z q : X} (hq : q ∈ χ.source)
    (hz : q ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source) :
    IsUnit (fderiv ℝ (chartChange χ z) (extChartAt 𝓘(ℝ, Fin d → ℂ) z q)) ∧
      fwdDeriv χ q =
        fderiv ℝ (chartChange χ z) (extChartAt 𝓘(ℝ, Fin d → ℂ) z q) * chartDeriv z q ∧
      chartDeriv z q * invDeriv χ (χ q) =
        Ring.inverse (fderiv ℝ (chartChange χ z) (extChartAt 𝓘(ℝ, Fin d → ℂ) z q)) := by
  set c := extChartAt 𝓘(ℝ, Fin d → ℂ) z with hc
  have hmem := mem_changeDomain hq hz
  have hd : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (chartChange χ z) (c q) :=
    ((contDiffOn_chartChange hχ z).contDiffAt ((isOpen_changeDomain z).mem_nhds hmem)
      |>.differentiableAt (by simp)).mdifferentiableAt
  have hcd : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) c q :=
    mdifferentiableAt_extChartAt (by rwa [← extChartAt_source 𝓘(ℝ, Fin d → ℂ)])
  have hev : (χ : X → Fin d → ℂ) =ᶠ[𝓝 q] chartChange χ z ∘ c := by
    filter_upwards [(isOpen_extChartAt_source z).mem_nhds hz] with u hu
    exact (congrArg χ (c.left_inv hu)).symm
  have hF : fwdDeriv χ q =
      fderiv ℝ (chartChange χ z) (c q) * chartDeriv z q := by
    rw [fwdDeriv, hev.mfderiv_eq, mfderiv_comp q hd hcd, mfderiv_eq_fderiv]
    rfl
  have h1 : fwdDeriv χ q *
      invDeriv χ (χ q) = 1 := by
    have h := (mdifferentiable_chart hχ).comp_symm_deriv (χ.map_source hq)
    rw [χ.left_inv hq] at h
    exact h
  have h2 : invDeriv χ (χ q) *
      fwdDeriv χ q = 1 :=
    (mdifferentiable_chart hχ).symm_comp_deriv hq
  rw [hF] at h1 h2
  have h3 : chartDeriv z q * invDeriv χ (χ q) * fderiv ℝ (chartChange χ z) (c q) = 1 := by
    refine (isUnit_chartDeriv hz).mul_right_cancel ?_
    rw [mul_assoc, mul_assoc, h2, mul_one, one_mul]
  let u : ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ))ˣ :=
    ⟨fderiv ℝ (chartChange χ z) (c q), chartDeriv z q * invDeriv χ (χ q),
      by rw [← mul_assoc]; exact h1, h3⟩
  exact ⟨u.isUnit, hF, (Ring.inverse_unit u).symm⟩

/-- The move read in the preferred chart at `z`. -/
theorem chartDeriv_mul_chartMove {z q q' : X} (hq : q ∈ χ.source) (hq' : q' ∈ χ.source)
    (hz : q ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source)
    (hz' : q' ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source) :
    chartDeriv z q' * chartMove χ q q' =
      moveInChart χ z (extChartAt 𝓘(ℝ, Fin d → ℂ) z q, extChartAt 𝓘(ℝ, Fin d → ℂ) z q') *
        chartDeriv z q := by
  simp only [moveInChart]
  rw [← (exists_fderiv_chartChange hχ hq' hz').2.2, mul_assoc _ _ (chartDeriv z q),
    ← (exists_fderiv_chartChange hχ hq hz).2.1, mul_assoc]
  rfl

/-- The move in the chart is smooth near the point and is the identity there. -/
theorem exists_moveInChart {z : X} (hz : z ∈ χ.source) :
    ∃ V : Set ((Fin d → ℂ) × (Fin d → ℂ)), IsOpen V ∧
      (extChartAt 𝓘(ℝ, Fin d → ℂ) z z, extChartAt 𝓘(ℝ, Fin d → ℂ) z z) ∈ V ∧
      ContDiffOn ℝ ∞ (moveInChart χ z) V ∧
      moveInChart χ z (extChartAt 𝓘(ℝ, Fin d → ℂ) z z, extChartAt 𝓘(ℝ, Fin d → ℂ) z z) = 1 := by
  set a := extChartAt 𝓘(ℝ, Fin d → ℂ) z z
  have ha : a ∈ changeDomain χ z := mem_changeDomain hz (mem_extChartAt_source z)
  have hu := (exists_fderiv_chartChange hχ hz (mem_extChartAt_source z)).1
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ (chartChange χ z)) (changeDomain χ z) :=
    (contDiffOn_chartChange hχ z).fderiv_of_isOpen (isOpen_changeDomain z) le_rfl
  set V₂ := changeDomain χ z ∩ fderiv ℝ (chartChange χ z) ⁻¹' {A | IsUnit A}
  have hV₂ : IsOpen V₂ := hD.continuousOn.isOpen_inter_preimage (isOpen_changeDomain z) Units.isOpen
  refine ⟨changeDomain χ z ×ˢ V₂, (isOpen_changeDomain z).prod hV₂, ⟨ha, ha, hu⟩, ?_,
    Ring.inverse_mul_cancel _ hu⟩
  refine ContDiffOn.clm_comp ?_ (hD.comp contDiff_fst.contDiffOn fun q hq => hq.1)
  intro q hq
  obtain ⟨u, hu'⟩ : IsUnit (fderiv ℝ (chartChange χ z) q.2) := hq.2.2
  have hi := u.contDiffAt_ringInverse (n := ∞)
  rw [hu'] at hi
  exact hi.comp_contDiffWithinAt q
    ((hD q.2 hq.2.1).comp q contDiff_snd.contDiffWithinAt
      fun (q' : (Fin d → ℂ) × (Fin d → ℂ)) (hq' : q' ∈ changeDomain χ z ×ˢ V₂) => hq'.2.1)

variable {Tα Tβ : Set X} {x y z : X} {φ : WhitneyClass Tα Tβ x y} {r : StripRep d X} {σ : ℤˣ}

/-- The moved frame in the preferred chart at `z`. -/
theorem moved_frameInChart {v : ℝ × ℝ → X} {p : ℝ × ℝ} (h : r.map p ∈ χ.source)
    (h' : v p ∈ χ.source) (hz : r.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source)
    (hz' : v p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source) :
    (moved r χ v).frameInChart z p = moveInChart χ z
      (extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map p), extChartAt 𝓘(ℝ, Fin d → ℂ) z (v p)) *
        r.frameInChart z p := by
  rw [frameInChart_eq, moved_frame h h', frameInChart_eq, ← ContinuousLinearMap.comp_assoc]
  show (chartDeriv z (v p) * chartMove χ (r.map p) (v p)).comp _ = _
  rw [chartDeriv_mul_chartMove hχ h h' hz hz']
  rfl

/-- The moved frame keeps its limit at the point of the chart. -/
theorem endLimit_moved (hr : r.IsOver φ) (he : r.HasEnd z σ) (hz : z ∈ χ.source) {v : ℝ × ℝ → X}
    {R₁ : ℝ} (hsrc : ∀ p ∈ HeegaardFloer.strip, R₁ ≤ ((σ : ℤ) : ℝ) * p.2 →
      r.map p ∈ χ.source ∧ v p ∈ χ.source ∧ v p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source)
    (hv : EndLimit (fun p => extChartAt 𝓘(ℝ, Fin d → ℂ) z (v p))
      (fun _ => extChartAt 𝓘(ℝ, Fin d → ℂ) z z) σ) {l : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hl : EndLimit (r.frameInChart z) l σ) : EndLimit ((moved r χ v).frameInChart z) l σ := by
  obtain ⟨R₀, -, hR, -, hm, -, -⟩ := exists_rep_end hr he
  obtain ⟨V, hV, haV, hΦ, hΦ1⟩ := exists_moveInChart hχ hz
  have hM := (hm.prodMk hv).comp (Φ := fun a => moveInChart χ z a.2)
    (V := (Prod.snd : ℝ × ((Fin d → ℂ) × (Fin d → ℂ)) → _) ⁻¹' V) (hV.preimage continuous_snd)
    (hΦ.comp contDiff_snd.contDiffOn fun a ha => ha.2) fun _ _ => haV
  refine ((hM.mul hl).congr_limit fun s _ => by rw [hΦ1, one_mul]).congr (T₀ := max R₁ R₀)
    fun p hp hpR => ?_
  obtain ⟨h1, h2, h3⟩ := hsrc p hp ((le_max_left _ _).trans hpR)
  exact moved_frameInChart hχ h1 h2 (hR p hp ((le_max_right _ _).trans hpR)) h3

/-- **A moved representative keeps the end** at the point of the chart. -/
theorem hasEnd_moved (hr : r.IsOver φ) (he : r.HasEnd z σ) (hz : z ∈ χ.source) {v : ℝ × ℝ → X}
    {R₁ : ℝ} (hsrc : ∀ p ∈ HeegaardFloer.strip, R₁ ≤ ((σ : ℤ) : ℝ) * p.2 →
      r.map p ∈ χ.source ∧ v p ∈ χ.source ∧ v p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source)
    (hv : EndLimit (fun p => extChartAt 𝓘(ℝ, Fin d → ℂ) z (v p))
      (fun _ => extChartAt 𝓘(ℝ, Fin d → ℂ) z z) σ) :
    (moved r χ v).HasEnd z σ := by
  obtain ⟨-, l, -, hl, -, hf, hp⟩ := exists_rep_end hr he
  exact hasEnd_of_endLimits (R := R₁) (fun p hp hpR => (hsrc p hp hpR).2.2) hl hv
    (endLimit_moved hχ hr he hz hsrc hv hf) hp

/-- **A family of moves settles uniformly** when it tends uniformly to the point of the chart. -/
theorem hasUniformEnd_moved (hr : r.IsOver φ) (he : r.HasEnd z σ) (hz : z ∈ χ.source)
    {v : ℝ → ℝ × ℝ → X}
    (hv : ∀ U ∈ 𝓝 z, ∃ R : ℝ, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p ∈ HeegaardFloer.strip,
      R ≤ ((σ : ℤ) : ℝ) * p.2 → v τ p ∈ U) :
    StripRep.HasUniformEnd (fun τ => moved r χ (v τ)) z σ := by
  obtain ⟨R₀, l, hR, -, hm, hf, hp⟩ := exists_rep_end hr he
  obtain ⟨V, hV, haV, hΦ, hΦ1⟩ := exists_moveInChart hχ hz
  set c := extChartAt 𝓘(ℝ, Fin d → ℂ) z with hc
  refine hasUniformEnd_of_near (a := c z) (l := l)
    (m := fun s => Ring.inverse (l s) * derivWithin l (Icc 0 1) s) fun ε hε => ?_
  obtain ⟨L, hL⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf.contDiffOn_limit.continuousOn
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0 (left_mem_Icc.2 zero_le_one))
  set η := min (1 : ℝ) (ε / (2 * (L + ε + 1))) with hη
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  have hcont : ContinuousAt (moveInChart χ z) (c z, c z) :=
    (hΦ.continuousOn _ haV).continuousAt (hV.mem_nhds haV)
  obtain ⟨δ, hδ, hδΦ⟩ := Metric.continuousAt_iff.1 hcont η hη0
  rw [hΦ1] at hδΦ
  have hU : χ.source ∩ (c.source ∩ c ⁻¹' Metric.ball (c z) (min δ ε)) ∈ 𝓝 z :=
    inter_mem (χ.open_source.mem_nhds hz) (inter_mem (extChartAt_source_mem_nhds z)
      ((continuousAt_extChartAt z).preimage_mem_nhds
        (Metric.ball_mem_nhds _ (lt_min hδ hε))))
  obtain ⟨R₁, hR₁⟩ := hv _ hU
  obtain ⟨R₂, hR₂⟩ := exists_mem_of_hasEnd hr he (χ.open_source.mem_nhds hz)
  obtain ⟨T, hT⟩ := hm.exists_norm_sub_le (half_pos (lt_min hδ hε))
  obtain ⟨T', hT'⟩ := hf.exists_norm_sub_le (half_pos hε)
  obtain ⟨T'', hT''⟩ := hp.exists_norm_sub_le hε
  refine ⟨max (max R₁ (max R₂ R₀)) (max T (max T' T'')), fun τ hτ p hps hpR => ?_⟩
  simp only [max_le_iff] at hpR
  obtain ⟨⟨hp1, hp2, hp0⟩, hpT, hpT', hpT''⟩ := hpR
  obtain ⟨hvχ, hvc, hvball⟩ := hR₁ τ hτ p hps hp1
  rw [mem_preimage, Metric.mem_ball, dist_eq_norm] at hvball
  refine ⟨hvc, hvball.le.trans (min_le_right _ _), ?_, hT'' p hps hpT''⟩
  rw [moved_frameInChart hχ (hR₂ p hps hp2) hvχ (hR p hps hp0) hvc]
  set Φ := moveInChart χ z (c (r.map p), c (v τ p)) with hΦdef
  set F := r.frameInChart z p
  have h1 : ‖Φ - 1‖ ≤ η := by
    rw [← dist_eq_norm]
    refine (hδΦ ?_).le
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
    exact max_lt
      ((hT p hps hpT).trans_lt ((half_lt_self (lt_min hδ hε)).trans_le (min_le_left _ _)))
      (hvball.trans_le (min_le_left _ _))
  have h2 : ‖F - l p.1‖ ≤ ε / 2 := hT' p hps hpT'
  have h3 : ‖F‖ ≤ L + ε + 1 := by
    have := norm_le_norm_add_norm_sub (l p.1) F
    linarith [hL _ hps.1, norm_sub_rev F (l p.1)]
  calc ‖Φ * F - l p.1‖ = ‖(Φ - 1) * F + (F - l p.1)‖ := by rw [sub_mul, one_mul, sub_add_sub_cancel]
    _ ≤ ‖Φ - 1‖ * ‖F‖ + ‖F - l p.1‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) le_rfl)
    _ ≤ ε / (2 * (L + ε + 1)) * (L + ε + 1) + ε / 2 := add_le_add
      (mul_le_mul (h1.trans (min_le_right _ _)) h3 (norm_nonneg _) (by positivity)) h2
    _ = ε := by field_simp; ring

end FloerAnalysis.Orientation
