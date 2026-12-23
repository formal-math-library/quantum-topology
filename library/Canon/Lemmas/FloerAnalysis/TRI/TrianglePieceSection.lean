/-
Triangles of a piece near a triangle as sections near its section.
-/
import Canon.Lemmas.FloerAnalysis.TRI.AugmentedTriangle
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedClassical
import Canon.Lemmas.FloerAnalysis.TRI.TriangleChartUniform
import Canon.Lemmas.FloerAnalysis.TRI.TrianglePieceDecay

/-!
# Triangles of a piece near a triangle

Holomorphic triangles of converging families that stay in one piece and converge uniformly to a
triangle that is a section of a chart family are eventually sections of it that solve the equation
of their family and converge to that section in the Sobolev norm: their readings in the chart
decay with one constant, and inside the strip they converge with their differentials.

## Main results

* `FloerAnalysis.tendsto_fderiv_pieceTriangle`: the differentials converge inside the strip.
* `FloerAnalysis.puncturedMap_eq_zero_of_section`: a holomorphic section solves the equation.
* `FloerAnalysis.exists_sections_tendsto_of_pieces`: the sections converge.
-/

open Set Filter Metric MeasureTheory Topology
open HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerAnalysis

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Tα Tβ Tγ : Set X} {x y v : X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)}
  {ρ R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {Q : Type*}

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The section of a holomorphic triangle solves the equation on the punctured strip. -/
theorem puncturedMap_eq_zero_of_section (h : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R)
    {J : Q → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {c : Q}
    (hsq : ∀ z ∈ ball (0 : ℂ) 1, ∀ (q : X) (w : TangentSpace 𝓘(ℝ, Fin d → ℂ) q),
      J c z q (J c z q w) = -w)
    {u : C(closedBall (0 : ℂ) 1, X)}
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension u) puncturedTriangle)
    (heq : ∀ z ∈ ball (0 : ℂ) 1, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u) z Complex.I =
      J c z (diskExtension u z)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u) z (1 : ℂ)))
    {ξ : Punctured.PuncturedSections d isSpaced_zero p}
    (hξ : IsTriangleSection Φ ρ (Punctured.rep ξ) u) :
    Punctured.puncturedMap (triangleLead Φ J) (triangleZero Φ J) (c, ξ) = 0 := by
  have hξs : ContDiffOn ℝ ∞ (Punctured.rep ξ) openStrip :=
    h.contDiffOn_rep hξ ((contMDiffOn_stripForm_triangle hsm).mono openStrip_subset_triangleStrip)
  have hball : ball (0 : ℂ) 1 ⊆ puncturedTriangle := fun z hz =>
    ⟨ball_subset_closedBall hz, fun h => by rcases h with rfl | rfl | rfl <;> simp at hz⟩
  have hzero : (fun q => TR.jetExpr (triangleLead Φ J) (Punctured.scaledZero {0} (triangleZero Φ J))
      q (c, (ξ : Lp (TR.Jet d) p (puncturedMeasure ({0} : Finset ℝ))) q))
      =ᵐ[puncturedMeasure ({0} : Finset ℝ)] 0 := by
    filter_upwards [Punctured.jet_ae_eq_fderiv ξ (hξs.of_le (by simp)),
      Punctured.ae_mem_interior ({0} : Finset ℝ)] with q hq hqi
    have hqo : q ∈ openStrip := Punctured.interior_strip_eq_openStrip ▸ hqi
    have hqV : (q, Punctured.rep ξ q) ∈ V := (h.rep_mem_source hξ hqo).2
    have hev : cornerForm 1 (diskExtension u) =ᶠ[𝓝 q] fun q => Φ (q, Punctured.rep ξ q) :=
      mem_of_superset (isOpen_openStrip.mem_nhds hqo) fun w hw =>
        (congrFun (stripForm_eq_cornerForm u).symm w).trans
          (hξ.2 w (openStrip_subset_triangleStrip hw))
    have key := mfderiv_cornerForm_equation norm_one hsq (hsm.mono hball) heq hqo.1
    rw [hev.mfderiv_eq, hev.eq_of_nhds] at key
    have hchart := (GLUB.equation_iff_chart_equation
      (J := fun _ : ℝ => J c (discChart 1 (q.1 + q.2 * Complex.I)))
      ((h.contMDiffOn.contMDiffAt (h.isOpen_source.mem_nhds hqV)).mdifferentiableAt (by simp))
      ((hξs.contDiffAt (isOpen_openStrip.mem_nhds hqo)).differentiableAt (by simp))
      (h.isInvertible _ hqV)).1 key
    simp only [discChart, one_mul] at hchart
    simp only [TR.jetExpr, hq, Punctured.scaledZero, Pi.zero_apply, triangleLead, triangleZero,
      trianglePoint, map_smul, ← smul_add]
    rw [hchart, smul_zero]
  unfold Punctured.puncturedMap
  rw [dif_pos ((memLp_congr_ae hzero).2 MemLp.zero)]
  exact Lp.ext ((MemLp.coeFn_toLp _).trans (hzero.trans (Lp.coeFn_zero _ _ _).symm))

variable [CompactSpace X] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {e : X → E} {K : ℝ}
  {P : ℕ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {P' : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {u : ℕ → C(closedBall (0 : ℂ) 1, X)} {U : C(closedBall (0 : ℂ) 1, X)}

/-- Inside the strip the differentials of converging triangles of a piece converge. -/
theorem tendsto_fderiv_pieceTriangle (hup : IsStripTarget (E := Fin d → ℂ) Tγ Tα e) (hK : 0 < K)
    (hP : ∀ n, ∀ z ∈ ball (0 : ℂ) 1, ∀ (q : X) (w : TangentSpace 𝓘(ℝ, Fin d → ℂ) q),
      P n z q (P n z q w) = -w)
    (hfamUp : IsLocalStructureFamily Tγ Tα upperDomain
      fun n (q : ℝ × ℝ) => P n (discChart 1 (q.1 + q.2 * Complex.I)))
    (hlim : ∀ (q : X), ∀ z ∈ triangleStrip, ∀ c ∈ (chartAt (Fin d → ℂ) q).target,
      Tendsto (fun o : ℕ × (Fin d → ℂ) => chartCoeff (chartAt (Fin d → ℂ) q)
          (fun w => P o.1 (discChart 1 (w.1 + w.2 * Complex.I))) (z, o.2))
        (atTop ×ˢ 𝓝 c)
        (𝓝 (chartCoeff (chartAt (Fin d → ℂ) q)
          (fun w => P' (discChart 1 (w.1 + w.2 * Complex.I))) (z, c))))
    (hW : ∀ n, IsWhitneyTriangle Tα Tβ Tγ x y v (u n))
    (hsm : ∀ n, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension (u n)) puncturedTriangle)
    (heq : ∀ n, ∀ z ∈ ball (0 : ℂ) 1,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension (u n)) z Complex.I =
        P n z (diskExtension (u n) z)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension (u n)) z (1 : ℂ)))
    (hu : ∀ n, IsPieceTriangle e x y v K (u n)) (hU : Tendsto u atTop (𝓝 U))
    {z : ℝ × ℝ} (hz : z ∈ openStrip) :
    Tendsto (fun n => fderiv ℝ (e ∘ stripForm (u n)) z) atTop
      (𝓝 (fderiv ℝ (e ∘ stripForm U) z)) := by
  have hedge : ∀ n, (∀ w : ℂ, ‖w‖ = 1 → 0 ≤ w.re → diskExtension (u n) w ∈ Tα) ∧
      ∀ w : ℂ, ‖w‖ = 1 → w.re ≤ 0 → 0 ≤ w.im → diskExtension (u n) w ∈ Tγ := fun n => by
    refine ⟨fun w hw h => ?_, fun w hw h h' => ?_⟩ <;>
      rw [StripDisc.diskExtension_apply (mem_closedBall_zero_iff.2 hw.le)]
    exacts [(hW n).2.2.2.1 ⟨w, _⟩ hw h, (hW n).2.2.2.2.2 ⟨w, _⟩ hw h h']
  have hsol := fun n => isStripSolution_upper (hP n) (hsm n) (heq n) (hedge n).1 (hedge n).2
  have hup0 : (0 : ℝ × ℝ) ∉ upperDomain := by simp [upperDomain]
  choose! C hC using fun (r : ℝ) (hr : 0 < r) (k : ℕ) =>
    exists_deriv_bound_away hup hfamUp hsol
      (fun η hη δ hδ => IsPieceTriangle.lintegral_small hu hK hup0 hη hδ) hr k
  simp only [stripForm_eq_cornerForm]
  refine (isStripSolution_of_tendsto_bounded hup
    (J := fun n q => P n (discChart 1 (q.1 + q.2 * Complex.I)))
    (J' := fun q => P' (discChart 1 (q.1 + q.2 * Complex.I)))
    (fun q w hw hwD c hc => hlim q w ⟨hw, fun h => hup0 (mem_singleton_iff.1 h ▸ hwD)⟩ c hc)
    isOpen_upperDomain hsol (fun r hr k n => hC r hr k n) fun w hw => ?_).2.2 z
      ⟨Or.inl hz.1.1, hz.1, trivial⟩
  have hmem : discChart 1 (w.1 + w.2 * Complex.I) ∈ closedBall (0 : ℂ) 1 :=
    mem_closedBall_zero_iff.2 (norm_discChart_le norm_one (by rw [re_coord]; exact hw.2.1))
  simp only [cornerForm, StripDisc.diskExtension_apply hmem]
  exact ((continuous_eval_const _).tendsto U).comp hU

/-- **Sections of nearby triangles of a piece.** -/
theorem exists_sections_tendsto_of_pieces (h : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R)
    (hup : IsStripTarget (E := Fin d → ℂ) Tγ Tα e) (hp' : p ≠ ⊤) (hK : 0 < K)
    (hP : ∀ n, ∀ z ∈ ball (0 : ℂ) 1, ∀ (q : X) (w : TangentSpace 𝓘(ℝ, Fin d → ℂ) q),
      P n z q (P n z q w) = -w)
    (hfamUp : IsLocalStructureFamily Tγ Tα upperDomain
      fun n (q : ℝ × ℝ) => P n (discChart 1 (q.1 + q.2 * Complex.I)))
    (hlim : ∀ (q : X), ∀ z ∈ triangleStrip, ∀ c ∈ (chartAt (Fin d → ℂ) q).target,
      Tendsto (fun o : ℕ × (Fin d → ℂ) => chartCoeff (chartAt (Fin d → ℂ) q)
          (fun w => P o.1 (discChart 1 (w.1 + w.2 * Complex.I))) (z, o.2))
        (atTop ×ˢ 𝓝 c)
        (𝓝 (chartCoeff (chartAt (Fin d → ℂ) q)
          (fun w => P' (discChart 1 (w.1 + w.2 * Complex.I))) (z, c))))
    (hW : ∀ n, IsWhitneyTriangle Tα Tβ Tγ x y v (u n))
    (hsm : ∀ n, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension (u n)) puncturedTriangle)
    (heq : ∀ n, ∀ z ∈ ball (0 : ℂ) 1,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension (u n)) z Complex.I =
        P n z (diskExtension (u n) z)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension (u n)) z (1 : ℂ)))
    (hu : ∀ n, IsPieceTriangle e x y v K (u n))
    (hUW : IsWhitneyTriangle Tα Tβ Tγ x y v U)
    (hUsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension U) puncturedTriangle)
    (hUp : IsPieceTriangle e x y v K U) (hU : Tendsto u atTop (𝓝 U))
    {ξ₀ : Punctured.PuncturedSections d isSpaced_zero p}
    (hξ₀ : IsTriangleSection Φ ρ (Punctured.rep ξ₀) U) (c : Q) :
    ∃ ξ : ℕ → Punctured.PuncturedSections d isSpaced_zero p, Tendsto ξ atTop (𝓝 ξ₀) ∧
      ∀ᶠ n in atTop, IsTriangleSection Φ ρ (Punctured.rep (ξ n)) (u n) ∧
        Punctured.puncturedMap (triangleLead Φ fun _ : Q => P n)
          (triangleZero Φ fun _ : Q => P n) (c, ξ n) = 0 := by
  classical
  let : MetricSpace X := hup.isClosedEmbedding.isEmbedding.comapMetricSpace e
  obtain ⟨r, hr, hle⟩ := hξ₀.1
  obtain ⟨r₁, hrr₁, hr₁⟩ := exists_between hr
  obtain ⟨ε, hε, hinv⟩ := h.exists_dist_inverse_le hr (sub_pos.2 hrr₁)
  have hsec : ∀ᶠ n in atTop, ∀ q ∈ triangleStrip,
      (q, stripForm (u n) q) ∈ W ∧ ‖Ψ (q, stripForm (u n) q)‖ ≤ r₁ := by
    filter_upwards [Metric.tendstoUniformly_iff.1
      (ContinuousMap.tendsto_iff_tendstoUniformly.1 hU) ε hε] with n hn q hq
    have hmem : stripMap (q.1 + q.2 * Complex.I) ∈ closedBall (0 : ℂ) 1 :=
      (trianglePoint_mem hq).1
    have hd : dist (stripForm (u n) q) (Φ (q, Punctured.rep ξ₀ q)) ≤ ε := by
      rw [← hξ₀.2 q hq, dist_comm]
      simpa only [stripForm, StripDisc.diskExtension_apply hmem] using (hn ⟨_, hmem⟩).le
    obtain ⟨hmW, hdist⟩ := hinv q hq _ (mem_closedBall_zero_iff.2 (hle q hq)) _ hd
    refine ⟨hmW, ?_⟩
    rw [dist_eq_norm] at hdist
    linarith [norm_le_norm_add_norm_sub' (Ψ (q, stripForm (u n) q)) (Punctured.rep ξ₀ q),
      hle q hq]
  obtain ⟨K', hK', hdecay⟩ := h.exists_piece_decay hup hK hr₁
  set g : C(closedBall (0 : ℂ) 1, X) → ℝ × ℝ → Fin d → ℂ := fun w q => Ψ (q, stripForm w q)
  have hg₀ : Punctured.HasPuncturedDecay {0} K' (1 / K) (g U) :=
    hdecay U hUW hUsm hUp fun q hq => ⟨(h.inverse_stripForm hξ₀ hq).1,
      (h.inverse_stripForm hξ₀ hq).2 ▸ (hle q hq).trans hrr₁.le⟩
  have hη : EqOn (Punctured.rep ξ₀) (g U) (Punctured.puncturedStrip ({0} : Finset ℝ)) :=
    fun q hq => (h.inverse_stripForm hξ₀ (puncturedStrip_zero ▸ hq)).2.symm
  have hdec : ∀ᶠ n in atTop, Punctured.HasPuncturedDecay {0} K' (1 / K) (g (u n)) :=
    hsec.mono fun n hn => hdecay _ (hW n) (hsm n) (hu n) hn
  set ξ : ℕ → Punctured.PuncturedSections d isSpaced_zero p := fun n =>
    if hn : Punctured.HasPuncturedDecay {0} K' (1 / K) (g (u n)) then
      (Punctured.exists_section_of_decay (hC := isSpaced_zero) hp' hK' (one_div_pos.2 hK) hn).choose
    else 0
  have hξ : ∀ᶠ n in atTop,
      EqOn (Punctured.rep (ξ n)) (g (u n)) (Punctured.puncturedStrip ({0} : Finset ℝ)) :=
    hdec.mono fun n hn => by
      simp only [ξ, dif_pos hn]
      exact (Punctured.exists_section_of_decay (hC := isSpaced_zero) hp' hK'
        (one_div_pos.2 hK) hn).choose_spec
  have hval : ∀ q ∈ triangleStrip,
      Tendsto (fun n => stripForm (u n) q) atTop (𝓝 (stripForm U q)) := fun q hq => by
    have hmem : stripMap (q.1 + q.2 * Complex.I) ∈ closedBall (0 : ℂ) 1 := (trianglePoint_mem hq).1
    simp only [stripForm, StripDisc.diskExtension_apply hmem]
    exact ((continuous_eval_const _).tendsto U).comp hU
  have hzW : ∀ q ∈ triangleStrip, (q, stripForm U q) ∈ W := fun q hq =>
    (h.inverse_stripForm hξ₀ hq).1
  refine ⟨ξ, Punctured.tendsto_section_of_decay hp' hK' (one_div_pos.2 hK) hg₀ hdec
    (fun q hq => ?_) (fun q hq => ?_) hξ hη, ?_⟩
  · have hqT := openStrip_subset_triangleStrip hq
    exact ((h.contMDiffOn_inverse.continuousOn.continuousAt
      (h.isOpen_target.mem_nhds (hzW q hqT))).tendsto.comp
        (tendsto_const_nhds.prodMk_nhds (hval q hqT)))
  · have hqT := openStrip_subset_triangleStrip hq
    obtain ⟨N, hN, hqN, -, D, hD, hder⟩ :=
      hup.exists_fderiv_factor h.isOpen_target h.contMDiffOn_inverse (hzW q hqT)
    have hread : ∀ w : C(closedBall (0 : ℂ) 1, X),
        ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension w) puncturedTriangle →
        (q, stripForm w q) ∈ N → fderiv ℝ (g w) q = (D (q, stripForm w q)).comp
          ((ContinuousLinearMap.id ℝ (ℝ × ℝ)).prod (fderiv ℝ (e ∘ stripForm w) q)) :=
      fun w hw hwN => by
        have hnh : triangleStrip ∈ 𝓝 q :=
          mem_of_superset (isOpen_openStrip.mem_nhds hq) openStrip_subset_triangleStrip
        have := hder (stripForm w) univ q uniqueDiffWithinAt_univ
          (((contMDiffOn_stripForm_triangle hw).continuousOn.continuousAt
            hnh).continuousWithinAt) hwN
          ((((contDiffOn_comp_stripForm hup.contMDiff hw).differentiableOn (by simp)) q
            hqT).differentiableAt hnh).differentiableWithinAt
        rwa [fderivWithin_univ, fderivWithin_univ] at this
    rw [hread U hUsm hqN]
    have hto : Tendsto (fun n => (q, stripForm (u n) q)) atTop (𝓝 (q, stripForm U q)) :=
      tendsto_const_nhds.prodMk_nhds (hval q hqT)
    have hcont : Continuous fun o : ((ℝ × ℝ) × E →L[ℝ] (Fin d → ℂ)) × (ℝ × ℝ →L[ℝ] E) =>
        o.1.comp ((ContinuousLinearMap.id ℝ (ℝ × ℝ)).prod o.2) :=
      isBoundedBilinearMap_comp.continuous.comp (continuous_fst.prodMk
        ((ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp
          (continuous_const.prodMk continuous_snd)))
    refine ((hcont.tendsto _).comp
      (((hD.continuousAt (hN.mem_nhds hqN)).tendsto.comp hto).prodMk_nhds
        (tendsto_fderiv_pieceTriangle hup hK hP hfamUp hlim hW hsm heq hu hU hq))).congr' ?_
    exact (hto.eventually_mem (hN.mem_nhds hqN)).mono fun n hn => (hread _ (hsm n) hn).symm
  · filter_upwards [hsec, hξ] with n hn hξn
    have hs : IsTriangleSection Φ ρ (Punctured.rep (ξ n)) (u n) :=
      ⟨⟨r₁, hr₁, fun q hq => (hξn (puncturedStrip_zero ▸ hq)).symm ▸ (hn q hq).2⟩, fun q hq => by
        rw [hξn (puncturedStrip_zero ▸ hq)]
        exact (h.right_inv _ (hn q hq).1).2.symm⟩
    exact ⟨hs, puncturedMap_eq_zero_of_section h (hP n) (hsm n) (heq n) hs⟩

end FloerAnalysis
