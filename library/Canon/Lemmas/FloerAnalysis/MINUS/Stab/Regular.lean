/-
Regular discs under a local diffeomorphism that carries one path of structures to another.
-/
import Canon.Lemmas.FloerAnalysis.Stab.GlueRegularRecentre

/-!
# Regular discs under a local intertwiner

Let `Θ` be a diffeomorphism of an open subset of `X` onto one of `X'` that carries the path `J`
to the path `J'` and the two tori to the two tori.  A regular disc of `J` with values in the
source of `Θ` is a small section of a chart family with values in the source, so `Θ` carries this
family to one along the image of the disc, in which the equation has the same coefficients near
the section: the image of the disc is regular for `J'`.

## Main results

* `FloerAnalysis.TR.chart_comp_intertwiner_coefficients`: the coefficients of the image of a
  chart.
* `FloerAnalysis.TR.IsDiscChart.comp_intertwiner`: the image of a chart family.
* `FloerAnalysis.TR.isRegularDisc_of_intertwines`: the image of a regular disc is regular.
-/

open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Set Metric Filter HeegaardFloer

noncomputable section

namespace FloerAnalysis.TR

variable {d : ℕ} {X X' : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [TopologicalSpace X'] [ChartedSpace (Fin d → ℂ) X'] {Θ : OpenPartialHomeomorph X X'}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}

/-- The fibre and base derivatives of the image of a chart under a local diffeomorphism. -/
theorem fibreDeriv_comp_intertwiner
    (hΘ : Θ.MDifferentiable 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ))
    {q : (ℝ × ℝ) × (Fin d → ℂ)} (hq : Φ q ∈ Θ.source)
    (hΦ : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ q) :
    ∃ L : (Fin d → ℂ) ≃L[ℝ] (Fin d → ℂ),
      (∀ v, L v = mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Θ (Φ q) v) ∧
      GLUB.fibreDeriv (Θ ∘ Φ) q =
        (L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)).comp (GLUB.fibreDeriv Φ q) ∧
      GLUB.baseDeriv (Θ ∘ Φ) q =
        (L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)).comp (GLUB.baseDeriv Φ q) := by
  let L : (Fin d → ℂ) ≃L[ℝ] (Fin d → ℂ) := hΘ.mfderiv hq
  have hfl : GLUB.flatDeriv (Θ ∘ Φ) q =
      (L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)).comp (GLUB.flatDeriv Φ q) :=
    mfderiv_comp q (hΘ.mdifferentiableAt hq) hΦ
  refine ⟨L, fun v => rfl, ?_, ?_⟩
  · rw [GLUB.fibreDeriv, hfl, ContinuousLinearMap.comp_assoc]
    rfl
  · rw [GLUB.baseDeriv, hfl, ContinuousLinearMap.comp_assoc]
    rfl

/-- Where a map intertwines two paths and is differentiable with invertible derivative, it keeps
the two coefficients of the equation read in a chart. -/
theorem chart_comp_intertwiner_coefficients
    (hΘ : Θ.MDifferentiable 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ))
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X'}
    {q : (ℝ × ℝ) × (Fin d → ℂ)} (hq : Φ q ∈ Θ.source)
    (hJ : ∀ v, mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Θ (Φ q) (J q.1.1 (Φ q) v) =
      J' q.1.1 (Θ (Φ q)) (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Θ (Φ q) v))
    (hΦ : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ q) :
    GLUB.chartA (Θ ∘ Φ) J' q = GLUB.chartA Φ J q ∧
      GLUB.chartB (Θ ∘ Φ) J' q = GLUB.chartB Φ J q := by
  obtain ⟨L, hL, hf, hb⟩ := fibreDeriv_comp_intertwiner hΘ hq hΦ
  have hJL : ∀ v, GLUB.flatPath J' q.1.1 (Θ (Φ q)) (L v) =
      L (GLUB.flatPath J q.1.1 (Φ q) v) := fun v => by
    rw [hL, hL]
    exact (hJ v).symm
  refine ⟨?_, ?_⟩
  · ext v : 1
    simp [GLUB.chartA, hf, ContinuousLinearMap.inverse_equiv_comp, hJL]
  · simp [GLUB.chartB, hf, hb, ContinuousLinearMap.inverse_equiv_comp, hJL]

variable {Tα Tβ : Set X} {Tα' Tβ' : Set X'} {x y : X} {Φi : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}

/-- The image of a chart family with values in the source of a local diffeomorphism. -/
theorem IsDiscChart.comp_intertwiner (h : IsDiscChart Tα Tβ x y Φ Φi V W ρ R)
    (hV : MapsTo Φ V Θ.source)
    (hΘ : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ Θ Θ.source)
    (hΘ' : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ Θ.symm Θ.target)
    (hα : ∀ z ∈ Θ.source, Θ z ∈ Tα' ↔ z ∈ Tα) (hβ : ∀ z ∈ Θ.source, Θ z ∈ Tβ' ↔ z ∈ Tβ) :
    IsDiscChart Tα' Tβ' (Θ x) (Θ y) (Θ ∘ Φ) (fun q => Φi (q.1, Θ.symm q.2)) V
      ((univ : Set (ℝ × ℝ)) ×ˢ Θ.target ∩
        (fun q : (ℝ × ℝ) × X' => (q.1, Θ.symm q.2)) ⁻¹' W) ρ R where
  radius_pos := h.radius_pos
  time_nonneg := h.time_nonneg
  isOpen_source := h.isOpen_source
  isOpen_target :=
    (continuousOn_fst.prodMk (Θ.continuousOn_symm.comp continuousOn_snd
      fun _ hq => hq.2)).isOpen_inter_preimage (isOpen_univ.prod Θ.open_target) h.isOpen_target
  subset_source := h.subset_source
  contMDiffOn := hΘ.comp h.contMDiffOn hV
  isInvertible q hq := by
    have hd : Θ.MDifferentiable 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) :=
      ⟨hΘ.mdifferentiableOn (by simp), hΘ'.mdifferentiableOn (by simp)⟩
    have hm := ((h.contMDiffOn q hq).contMDiffAt (h.isOpen_source.mem_nhds hq))
    obtain ⟨L, -, hf, -⟩ := fibreDeriv_comp_intertwiner hd (hV hq) (hm.mdifferentiableAt (by simp))
    rw [hf]
    exact ContinuousLinearMap.isInvertible_equiv.comp (h.isInvertible q hq)
  contMDiffOn_inverse := h.contMDiffOn_inverse.comp
    (contMDiffOn_fst.prodMk (hΘ'.comp contMDiffOn_snd fun _ hq => hq.1.2)) fun _ hq => hq.2
  left_inv q hq := by
    have e : Θ.symm (Θ (Φ q)) = Φ q := Θ.left_inv (hV hq)
    refine ⟨⟨⟨mem_univ _, Θ.map_source (hV hq)⟩, ?_⟩, ?_⟩
    · show (q.1, Θ.symm (Θ (Φ q))) ∈ W
      rw [e]
      exact (h.left_inv q hq).1
    · show Φi (q.1, Θ.symm (Θ (Φ q))) = q.2
      rw [e]
      exact (h.left_inv q hq).2
  right_inv q hq := by
    obtain ⟨h1, h2⟩ := h.right_inv _ hq.2
    exact ⟨h1, (congrArg Θ h2).trans (Θ.right_inv hq.1.2)⟩
  static_pos q t hq h1 h2 :=
    ⟨(h.static_pos q t hq h1 h2).1, congrArg Θ (h.static_pos q t hq h1 h2).2⟩
  static_neg q t hq h1 h2 :=
    ⟨(h.static_neg q t hq h1 h2).1, congrArg Θ (h.static_neg q t hq h1 h2).2⟩
  zero_pos q hq hR := congrArg Θ (h.zero_pos q hq hR)
  zero_neg q hq hR := congrArg Θ (h.zero_neg q hq hR)
  edge_zero t v hv :=
    have hq : (((0 : ℝ), t), v) ∈ V :=
      h.subset_source ⟨⟨left_mem_Icc.2 zero_le_one, trivial⟩, hv⟩
    (hβ _ (hV hq)).trans (h.edge_zero t v hv)
  edge_one t v hv :=
    have hq : (((1 : ℝ), t), v) ∈ V :=
      h.subset_source ⟨⟨right_mem_Icc.2 zero_le_one, trivial⟩, hv⟩
    (hα _ (hV hq)).trans (h.edge_one t v hv)

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X'}

/-- **The image of a regular disc under a local intertwiner is regular.** -/
theorem isRegularDisc_of_intertwines (hp : 2 < p) (hp' : p ≠ ⊤)
    (hΘ : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ Θ Θ.source)
    (hΘ' : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ Θ.symm Θ.target)
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Θ.source, ∀ v,
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Θ z (J s z v) =
        J' s (Θ z) (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Θ z v))
    (hα : ∀ z ∈ Θ.source, Θ z ∈ Tα' ↔ z ∈ Tα) (hβ : ∀ z ∈ Θ.source, Θ z ∈ Tβ' ↔ z ∈ Tβ)
    {u : C(closedBall (0 : ℂ) 1, X)} (hu : ∀ z, u z ∈ Θ.source) (hx : x ∈ Θ.source)
    (hy : y ∈ Θ.source) (h : IsRegularDisc p J Tα Tβ x y u)
    (v : C(closedBall (0 : ℂ) 1, X')) (hv : ∀ z, v z = Θ (u z)) :
    IsRegularDisc p J' Tα' Tβ' (Θ x) (Θ y) v := by
  obtain ⟨Φ₀, Ψ₀, V₀, W₀, ρ₀, R₀, hΦ₀, ξ₀, hsec₀, hreg₀⟩ := h
  obtain ⟨Φ, Φi, V, W, ρ, R, hΦ, -, hV, ξ, hsec, hregs⟩ :=
    hΦ₀.exists_recentre hp hp' hsec₀ Θ.open_source hx hy hu one_pos
  have hd : Θ.MDifferentiable 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) :=
    ⟨hΘ.mdifferentiableOn (by simp), hΘ'.mdifferentiableOn (by simp)⟩
  refine ⟨_, _, _, _, ρ, R, hΦ.comp_intertwiner hV hΘ hΘ' hα hβ, ξ, ⟨hsec.1, fun q hq => ?_⟩, ?_⟩
  · refine Eq.trans ?_ (congrArg Θ (hsec.2 q hq))
    simp only [stripForm, diskExtension]
    split_ifs <;> exact hv _
  obtain ⟨hz, hsurj⟩ := hregs J (EuclideanSpace ℝ (Fin 0)) 0 hreg₀
  obtain ⟨r, hr, hle⟩ := hsec.1
  have hev : stripMap (chartLead (Θ ∘ Φ) fun _ : EuclideanSpace ℝ (Fin 0) => J')
      (chartZero (Θ ∘ Φ) fun _ : EuclideanSpace ℝ (Fin 0) => J') =ᶠ[𝓝 (0, ξ)]
      stripMap (chartLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => J)
        (chartZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => J) := by
    filter_upwards [(isOpen_stripDomain (d := d) (P := EuclideanSpace ℝ (Fin 0)) hp hp'
      isOpen_univ ρ).mem_nhds ⟨mem_univ _, r, hr, hle⟩] with z hz'
    obtain ⟨r', hr', hle'⟩ := hz'.2
    refine stripMap_congr ?_
    filter_upwards [CR.rep_ae_eq z.2, ae_mem_stripSet] with q h₃ h₄
    have hqV : (q, (CR.jet z.2 q).1) ∈ V := hΦ.subset_source ⟨h₄, mem_ball_zero_iff.2
      (((congrArg (fun w => ‖w‖) h₃).trans_le (hle' q)).trans_lt hr')⟩
    obtain ⟨hA, hB⟩ := chart_comp_intertwiner_coefficients hd (J := J) (J' := J') (hV hqV)
      (hJ _ h₄.1 _ (hV hqV))
      ((hΦ.contMDiffOn.contMDiffAt (hΦ.isOpen_source.mem_nhds hqV)).mdifferentiableAt (by simp))
    show _ + GLUB.chartA (Θ ∘ Φ) J' (q, _) _ + GLUB.chartB (Θ ∘ Φ) J' (q, _) = _
    rw [hA, hB]
    rfl
  refine ⟨hev.eq_of_nhds.trans hz, ?_⟩
  rw [hev.fderiv_eq]
  exact hsurj

end FloerAnalysis.TR
