/-
A chart along a disc moved to a small neighbourhood of the disc.
-/
import Canon.Lemmas.FloerAnalysis.CR.ModelDensity
import Canon.Lemmas.FloerAnalysis.CR.ModelSection
import Canon.Lemmas.FloerAnalysis.TR.DiscChart
import Canon.Lemmas.FloerAnalysis.TR.SectionSpace.Rep
import Canon.Lemmas.FloerAnalysis.TR.StripMapSmooth

/-!
# Recentring a chart along a disc

A chart family along a disc of which the disc is a section, shifted along the fibres by a smooth
compactly supported map close to the section, is a chart family of small radius with values in
any given neighbourhood of the disc.  The disc is a small section of it, and the two equations
differ by a translation of the sections, so regular zeros correspond.

## Main results

* `FloerAnalysis.TR.stripMap_congr`: equal expressions give equal values of the equation.
* `FloerAnalysis.TR.IsDiscChart.exists_recentre`: the shifted chart.
-/

open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Set Metric Filter HeegaardFloer

noncomputable section

namespace FloerAnalysis.TR

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Two equations whose expressions agree almost everywhere at two points take equal values
there. -/
theorem stripMap_congr {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] {a : LeadCoeff d P} {b : ZeroCoeff d P}
    {a' : LeadCoeff d Q} {b' : ZeroCoeff d Q} {z : P × StripSections d p}
    {w : Q × StripSections d p}
    (h : (fun x => jetExpr a b x (z.1, CR.jet z.2 x)) =ᵐ[volume.restrict strip]
      fun x => jetExpr a' b' x (w.1, CR.jet w.2 x)) :
    stripMap a b z = stripMap a' b' w := by
  unfold stripMap
  by_cases hm : MemLp (fun x => jetExpr a b x (z.1, CR.jet z.2 x)) p (volume.restrict strip)
  · rw [dif_pos hm, dif_pos (hm.ae_eq h)]
    exact MemLp.toLp_congr _ _ h
  · rw [dif_neg hm, dif_neg fun hw => hm (hw.ae_eq h.symm)]

/-- A section is the uniform limit on the strip of smooth compactly supported sections. -/
theorem exists_smooth_section_near (hp : 2 < p) (hp' : p ≠ ⊤) (ξ : StripSections d p) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (f : ℝ × ℝ → Fin d → ℂ) (η : StripSections d p), ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      (∀ t, f (0, t) ∈ realVectors d ∧ f (1, t) ∈ realVectors d) ∧
      (⇑(CR.jet η) =ᵐ[volume.restrict strip]
        fun x => (f x, fderiv ℝ f x (1, 0), fderiv ℝ f x (0, 1))) ∧
      (∀ x ∈ strip, CR.rep η x = f x) ∧ ∀ x ∈ strip, ‖CR.rep (ξ - η) x‖ ≤ ε := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_rep_le (d := d) (p := p)
    (F₀ := fun _ => CR.realSubspace d) (F₁ := fun _ => CR.realSubspace d) hp hp'
  obtain ⟨a, ha, hlim⟩ := CR.exists_jets_tendsto hp' ξ
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / (C + 1)) := ENNReal.ofReal_pos.2 (by positivity)
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hpos)).exists
  obtain ⟨hsm, hsupp, hre⟩ := ha n
  have hd : Continuous fun x => fderiv ℝ (a n) x := hsm.continuous_fderiv (by simp)
  obtain ⟨M, hM⟩ : ∃ M, ∀ x, ‖a n x‖ * Real.exp |x.2| ≤ M ∧
      ‖fderiv ℝ (a n) x‖ * Real.exp |x.2| ≤ M := by
    have he : Continuous fun x : ℝ × ℝ => Real.exp |x.2| := by fun_prop
    obtain ⟨M₁, h₁⟩ := (hsm.continuous.norm.mul he).bounded_above_of_compact_support
      (hsupp.norm.mul_right)
    obtain ⟨M₂, h₂⟩ := (hd.norm.mul he).bounded_above_of_compact_support
      ((hsupp.fderiv ℝ).norm.mul_right)
    exact ⟨max M₁ M₂, fun x => ⟨((le_abs_self _).trans (h₁ x)).trans (le_max_left _ _),
      ((le_abs_self _).trans (h₂ x)).trans (le_max_right _ _)⟩⟩
  have hdec : ∀ (x : ℝ × ℝ) (r : ℝ), r * Real.exp |x.2| ≤ M → r ≤ M * Real.exp (-1 * |x.2|) := by
    intro x r hr
    rw [neg_one_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    exact hr
  obtain ⟨η, hη⟩ := exists_section_of_decay (p := p) (F₀ := fun _ => CR.realSubspace d)
    (F₁ := fun _ => CR.realSubspace d) (hsm.of_le (by simp)) one_pos (C := M)
    (fun x _ => ⟨hdec x _ (hM x).1, hdec x _ (hM x).2⟩)
    fun t => ⟨fun k => (hre t k).1, fun k => (hre t k).2⟩
  have hrep : ∀ x ∈ strip, CR.rep η x = a n x :=
    CR.rep_eqOn η hsm.continuous.continuousOn (hη.mono fun x hx => congrArg Prod.fst hx)
  refine ⟨a n, η, hsm, hsupp, fun t => ⟨fun k => (hre t k).1, fun k => (hre t k).2⟩, hη, hrep,
    fun x hx => ?_⟩
  have hnorm : ‖ξ - η‖ ≤ ε / (C + 1) := by
    have he : ENNReal.ofReal ‖η - ξ‖ = eLpNorm ((fun x => (a n x, fderiv ℝ (a n) x (1, 0),
        fderiv ℝ (a n) x (0, 1))) - ⇑(CR.jet ξ)) p (volume.restrict strip) := by
      rw [Submodule.coe_norm, ofReal_norm, Lp.enorm_def]
      exact eLpNorm_congr_ae ((Lp.coeFn_sub _ _).trans (hη.sub EventuallyEq.rfl))
    rw [norm_sub_rev, ← ENNReal.ofReal_le_ofReal_iff (by positivity), he]
    exact hn.le
  calc ‖CR.rep (ξ - η) x‖ ≤ C * ‖ξ - η‖ := hC _ x hx
    _ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left hnorm hC0
    _ ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] {Tα Tβ : Set X} {x y : X}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}

/-- Values near the section stay in the ball and are carried by the chart into a given open set
around the disc and its ends. -/
theorem IsDiscChart.exists_tube (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (hp : 2 < p)
    (hp' : p ≠ ⊤) {ξ : StripSections d p} {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : IsSectionOf Φ ρ ξ u) {N : Set X} (hN : IsOpen N) (hxN : x ∈ N) (hyN : y ∈ N)
    (huN : ∀ z, u z ∈ N) :
    ∃ δ > 0, ∀ q ∈ strip, ∀ v : Fin d → ℂ, dist v (CR.rep ξ q) < δ →
      ‖v‖ < ρ ∧ (q, v) ∈ V ∧ Φ (q, v) ∈ N := by
  obtain ⟨⟨r, hr, hle⟩, hval⟩ := hu
  set O : Set ((ℝ × ℝ) × (Fin d → ℂ)) := V ∩ Φ ⁻¹' N ∩ Prod.snd ⁻¹' ball 0 ρ with hO
  have hOo : IsOpen O := (h.contMDiffOn.continuousOn.isOpen_inter_preimage h.isOpen_source hN).inter
    (isOpen_ball.preimage continuous_snd)
  have hR := h.time_nonneg
  have hzero : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t : ℝ,
      (((s, t) : ℝ × ℝ), (0 : Fin d → ℂ)) ∈ V := fun s hs t =>
    h.subset_source ⟨⟨hs, trivial⟩, mem_ball_self h.radius_pos⟩
  have hends : ∀ t, t = R + 1 ∨ t = -(R + 1) → ∀ s ∈ Icc (0 : ℝ) 1,
      (((s, t) : ℝ × ℝ), (0 : Fin d → ℂ)) ∈ O := by
    rintro t ht s hs
    refine ⟨⟨hzero s hs t, ?_⟩, mem_ball_self h.radius_pos⟩
    rcases ht with rfl | rfl
    · rw [mem_preimage, h.zero_pos _ (hzero s hs _) (by simp)]
      exact hyN
    · rw [mem_preimage, h.zero_neg _ (hzero s hs _) (by simp)]
      exact hxN
  have hsec : ∀ q ∈ strip, (q, CR.rep ξ q) ∈ O := by
    intro q hq
    refine ⟨⟨h.subset_source ⟨hq, mem_ball_zero_iff.2 ((hle q).trans_lt hr)⟩, ?_⟩,
      mem_ball_zero_iff.2 ((hle q).trans_lt hr)⟩
    rw [mem_preimage, ← hval q hq, stripForm, diskExtension]
    split_ifs <;> exact huN _
  set K₀ : Set ((ℝ × ℝ) × (Fin d → ℂ)) :=
    (Icc (0 : ℝ) 1 ×ˢ ({R + 1, -(R + 1)} : Set ℝ)) ×ˢ {(0 : Fin d → ℂ)}
  have hK₀ : IsCompact K₀ :=
    (isCompact_Icc.prod (toFinite _).isCompact).prod isCompact_singleton
  have hK₀O : K₀ ⊆ O := by
    rintro ⟨⟨s, t⟩, v⟩ ⟨⟨hs, ht⟩, rfl⟩
    exact hends t (by simpa using ht) s hs
  obtain ⟨δ₀, hδ₀, hsub₀⟩ := hK₀.exists_thickening_subset_open hOo hK₀O
  obtain ⟨T₀, hT₀⟩ := exists_norm_rep_le_of_large hp hp' ξ (half_pos hδ₀)
  set T := max T₀ (R + 1)
  set K₁ : Set ((ℝ × ℝ) × (Fin d → ℂ)) :=
    (fun q => (q, CR.rep ξ q)) '' (Icc (0 : ℝ) 1 ×ˢ Icc (-T) T)
  have hsubT : Icc (0 : ℝ) 1 ×ˢ Icc (-T) T ⊆ strip := fun q hq => ⟨hq.1, trivial⟩
  have hK₁ : IsCompact K₁ := (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
    (continuousOn_id.prodMk ((CR.continuousOn_rep ξ).mono hsubT))
  obtain ⟨δ₁, hδ₁, hsub₁⟩ := hK₁.exists_thickening_subset_open hOo (by
    rintro _ ⟨q, hq, rfl⟩
    exact hsec q (hsubT hq))
  refine ⟨min δ₁ (δ₀ / 2), lt_min hδ₁ (half_pos hδ₀), fun q hq v hv => ?_⟩
  rcases le_or_gt |q.2| T with hT | hT
  · have hmem : (q, v) ∈ O := hsub₁ (mem_thickening_iff.2
      ⟨(q, CR.rep ξ q), ⟨q, ⟨hq.1, abs_le.1 hT⟩, rfl⟩, by
        rw [Prod.dist_eq, dist_self, max_lt_iff]
        exact ⟨hδ₁, hv.trans_le (min_le_left _ _)⟩⟩)
    exact ⟨mem_ball_zero_iff.1 hmem.2, hmem.1.1, hmem.1.2⟩
  · have hv0 : dist v 0 < δ₀ := by
      calc dist v 0 ≤ dist v (CR.rep ξ q) + dist (CR.rep ξ q) 0 := dist_triangle _ _ _
        _ < δ₀ / 2 + δ₀ / 2 := by
          refine add_lt_add_of_lt_of_le (hv.trans_le (min_le_right _ _)) ?_
          rw [dist_zero_right]
          exact hT₀ q hq ((le_max_left _ _).trans hT.le)
        _ = δ₀ := add_halves δ₀
    obtain ⟨s, t⟩ := q
    have key : ∀ t', (t' = R + 1 ∨ t' = -(R + 1)) → ((((s, t') : ℝ × ℝ), v) ∈ O) := fun t' ht' =>
      hsub₀ (mem_thickening_iff.2 ⟨((s, t'), 0), ⟨⟨hq.1, by simpa using ht'⟩, rfl⟩, by
        rw [Prod.dist_eq, dist_self, max_lt_iff]
        exact ⟨hδ₀, hv0⟩⟩)
    have hRt : R + 1 < |t| := (le_max_right _ _).trans_lt hT
    rcases le_or_gt 0 t with ht | ht
    · rw [abs_of_nonneg ht] at hRt
      have hm := key _ (Or.inl rfl)
      obtain ⟨hV, heq⟩ := h.static_pos _ t hm.1.1 (by simp) (by linarith)
      exact ⟨mem_ball_zero_iff.1 hm.2, hV, by rw [← heq]; exact hm.1.2⟩
    · rw [abs_of_neg ht] at hRt
      have hm := key _ (Or.inr rfl)
      obtain ⟨hV, heq⟩ := h.static_neg _ t hm.1.1 (by simp) (by linarith)
      exact ⟨mem_ball_zero_iff.1 hm.2, hV, by rw [← heq]; exact hm.1.2⟩

/-- The coefficients of a chart shifted along the fibres. -/
theorem chart_shift_coefficients {f : ℝ × ℝ → Fin d → ℂ} (hf : ContDiff ℝ ∞ f) (q : ℝ × ℝ)
    (v : Fin d → ℂ) (hΦ : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ
      (q, f q + v)) (hinv : (GLUB.fibreDeriv Φ (q, f q + v)).IsInvertible)
    (J : ℝ → ∀ z : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) z →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) z) :
    GLUB.fibreDeriv (fun a => Φ (a.1, f a.1 + a.2)) (q, v) = GLUB.fibreDeriv Φ (q, f q + v) ∧
      GLUB.chartA (fun a => Φ (a.1, f a.1 + a.2)) J (q, v) =
        GLUB.chartA Φ J (q, f q + v) ∧
      GLUB.chartB (fun a => Φ (a.1, f a.1 + a.2)) J (q, v) =
        GLUB.chartB Φ J (q, f q + v) + fderiv ℝ f q (1, 0) +
          GLUB.chartA Φ J (q, f q + v) (fderiv ℝ f q (0, 1)) := by
  set Φ' := fun a : (ℝ × ℝ) × (Fin d → ℂ) => Φ (a.1, f a.1 + a.2)
  set g := fun a : (ℝ × ℝ) × (Fin d → ℂ) => (a.1, f a.1 + a.2)
  have hg : HasFDerivAt g ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) (Fin d → ℂ)).prod
      ((fderiv ℝ f q).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (Fin d → ℂ)) +
        ContinuousLinearMap.snd ℝ (ℝ × ℝ) (Fin d → ℂ))) (q, v) :=
    hasFDerivAt_fst.prodMk ((((hf.differentiable (by simp)) q).hasFDerivAt.comp (q, v)
      hasFDerivAt_fst).add hasFDerivAt_snd)
  have h := mfderiv_comp (I := 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)))
    (I' := 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ))) (I'' := 𝓘(ℝ, Fin d → ℂ)) (q, v) (g := Φ) (f := g)
    hΦ hg.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv, hg.fderiv] at h
  have hfl : ∀ (w : ℝ × ℝ) (u : Fin d → ℂ), GLUB.flatDeriv Φ' (q, v) (w, u) =
      GLUB.flatDeriv Φ (q, f q + v) (w, fderiv ℝ f q w + u) := fun w u =>
    ContinuousLinearMap.ext_iff.1 h (w, u)
  have hfib : GLUB.fibreDeriv Φ' (q, v) = GLUB.fibreDeriv Φ (q, f q + v) :=
    ContinuousLinearMap.ext fun u => by
      show GLUB.flatDeriv Φ' (q, v) (0, u) = GLUB.flatDeriv Φ (q, f q + v) (0, u)
      rw [hfl, map_zero, zero_add]
  have hbase : ∀ w, GLUB.baseDeriv Φ' (q, v) w = GLUB.baseDeriv Φ (q, f q + v) w +
      GLUB.fibreDeriv Φ (q, f q + v) (fderiv ℝ f q w) := fun w => by
    show GLUB.flatDeriv Φ' (q, v) (w, 0) = GLUB.flatDeriv Φ (q, f q + v) (w, 0) +
      GLUB.flatDeriv Φ (q, f q + v) (0, fderiv ℝ f q w)
    rw [hfl, ← map_add, Prod.mk_add_mk, add_zero, add_zero, zero_add]
  refine ⟨hfib, by simp only [GLUB.chartA, hfib]; rfl, ?_⟩
  simp only [GLUB.chartB, GLUB.chartA, hfib, hbase]
  show (GLUB.fibreDeriv Φ (q, f q + v)).inverse
    (_ + GLUB.flatPath J q.1 (Φ (q, f q + v)) _) = _
  simp only [map_add, hinv.inverse_apply_self, ContinuousLinearMap.comp_apply]
  abel

/-- **Recentring.**  A disc that is a section of a chart family is a small section of one with
values in a given neighbourhood of it, and stays regular. -/
theorem IsDiscChart.exists_recentre (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (hp : 2 < p)
    (hp' : p ≠ ⊤) {ξ : StripSections d p} {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : IsSectionOf Φ ρ ξ u) {N : Set X} (hN : IsOpen N) (hxN : x ∈ N) (hyN : y ∈ N)
    (huN : ∀ z, u z ∈ N) {ε : ℝ} (hε : 0 < ε) :
    ∃ Φ' Ψ' V' W' ρ' R', IsDiscChart Tα Tβ x y Φ' Ψ' V' W' ρ' R' ∧ ρ' ≤ ε ∧ MapsTo Φ' V' N ∧
      ∃ ξ' : StripSections d p, IsSectionOf Φ' ρ' ξ' u ∧
        ∀ (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (P : Type) [NormedAddCommGroup P]
          [NormedSpace ℝ P] (c : P),
          IsRegularZero (chartLead Φ fun _ : P => J) (chartZero Φ fun _ : P => J) (c, ξ) →
            IsRegularZero (chartLead Φ' fun _ : P => J) (chartZero Φ' fun _ : P => J)
              (c, ξ') := by
  obtain ⟨δ, hδ, htube⟩ := h.exists_tube hp hp' hu hN hxN hyN huN
  set ρ' := min ε (δ / 2) with hρ'
  have hρ0 : 0 < ρ' := lt_min hε (half_pos hδ)
  obtain ⟨f, η, hf, hfc, hfre, hjet, hrepη, hclose⟩ :=
    exists_smooth_section_near hp hp' ξ (half_pos hρ0)
  obtain ⟨T, hT⟩ : ∃ T, ∀ q : ℝ × ℝ, T < |q.2| → f q = 0 := by
    obtain ⟨T, hT⟩ := hfc.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ)
    refine ⟨T, fun q hq => image_eq_zero_of_notMem_tsupport fun hmem => ?_⟩
    have := mem_closedBall_zero_iff.1 (hT hmem)
    exact absurd ((Real.norm_eq_abs q.2 ▸ norm_snd_le q).trans this) hq.not_ge
  set R' := max R (max T 0)
  set g := fun a : (ℝ × ℝ) × (Fin d → ℂ) => (a.1, f a.1 + a.2)
  have hg : ContDiff ℝ ∞ g := contDiff_fst.prodMk ((hf.comp contDiff_fst).add contDiff_snd)
  set O : Set ((ℝ × ℝ) × (Fin d → ℂ)) := V ∩ Φ ⁻¹' N
  have hOo : IsOpen O := h.contMDiffOn.continuousOn.isOpen_inter_preimage h.isOpen_source hN
  set V' := g ⁻¹' O
  set Φ' := fun a => Φ (g a)
  have hmd : ∀ a ∈ V', MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ (g a) :=
    fun a ha => (h.contMDiffOn.contMDiffAt (h.isOpen_source.mem_nhds ha.1)).mdifferentiableAt
      (by simp)
  have hcoef := fun (a : (ℝ × ℝ) × (Fin d → ℂ)) (ha : a ∈ V') =>
    chart_shift_coefficients hf a.1 a.2 (hmd a ha) (h.isInvertible _ ha.1)
  have hflat : ∀ q : ℝ × ℝ, R' < |q.2| → f q = 0 := fun q hq =>
    hT q (lt_of_le_of_lt ((le_max_left T 0).trans (le_max_right R _)) hq)
  have hin : ∀ q ∈ strip, ∀ v ∈ ball (0 : Fin d → ℂ) ρ',
      (q, v) ∈ V' ∧ ‖f q + v‖ < ρ := by
    intro q hq v hv
    have hd : dist (f q + v) (CR.rep ξ q) < δ := by
      have h1 := hclose q hq
      rw [map_sub, Pi.sub_apply, hrepη q hq] at h1
      have h2 := mem_ball_zero_iff.1 hv
      have h3 : ρ' ≤ δ / 2 := min_le_right _ _
      calc dist (f q + v) (CR.rep ξ q) = ‖v - (CR.rep ξ q - f q)‖ := by
            rw [dist_eq_norm]; congr 1; abel
        _ ≤ ‖v‖ + ‖CR.rep ξ q - f q‖ := norm_sub_le _ _
        _ < δ := by linarith
    obtain ⟨h1, h2, h3⟩ := htube q hq _ hd
    exact ⟨⟨h2, h3⟩, h1⟩
  have hchart : IsDiscChart Tα Tβ x y Φ' (fun b => Ψ b - f b.1) V'
      (W ∩ (univ : Set (ℝ × ℝ)) ×ˢ N) ρ' R' := by
    refine {
      radius_pos := hρ0
      time_nonneg := (le_max_right T 0).trans (le_max_right R _)
      isOpen_source := hOo.preimage hg.continuous
      isOpen_target := h.isOpen_target.inter (isOpen_univ.prod hN)
      subset_source := fun a ha => (hin _ ha.1 _ ha.2).1
      contMDiffOn := h.contMDiffOn.comp hg.contMDiff.contMDiffOn fun a ha => ha.1
      isInvertible := fun a ha => ?_
      contMDiffOn_inverse := (h.contMDiffOn_inverse.mono inter_subset_left).sub
        ((hf.contMDiff.comp contMDiff_fst).contMDiffOn)
      left_inv := fun a ha => ?_
      right_inv := fun a ha => ?_
      static_pos := fun a t ha ht ht' => ?_
      static_neg := fun a t ha ht ht' => ?_
      zero_pos := fun q hq ht => ?_
      zero_neg := fun q hq ht => ?_
      edge_zero := fun t v hv => ?_
      edge_one := fun t v hv => ?_ }
    · rw [(hcoef a ha fun _ _ => 0).1]
      exact h.isInvertible _ ha.1
    · obtain ⟨h1, h2⟩ := h.left_inv _ ha.1
      exact ⟨⟨h1, mem_univ _, ha.2⟩, by
        show Ψ (a.1, Φ (g a)) - f a.1 = a.2
        rw [show Ψ (a.1, Φ (g a)) = f a.1 + a.2 from h2, add_sub_cancel_left]⟩
    · obtain ⟨h1, h2⟩ := h.right_inv _ ha.1
      have e : f a.1 + (Ψ a - f a.1) = Ψ a := add_sub_cancel _ _
      refine ⟨?_, by show Φ (a.1, _) = _; rw [e]; exact h2⟩
      show (a.1, f a.1 + (Ψ a - f a.1)) ∈ O
      rw [e]
      exact ⟨h1, by rw [mem_preimage, h2]; exact ha.2.2⟩
    · have hR : R ≤ R' := le_max_left _ _
      have h0 : f a.1 = 0 := hflat _ (ht.trans_le (le_abs_self _))
      have h0' : f (a.1.1, t) = 0 := hflat _ (ht'.trans_le (le_abs_self _))
      obtain ⟨h1, h2⟩ := h.static_pos _ t ha.1 (hR.trans_lt ht) (hR.trans_lt ht')
      simp only [Φ', V', g, mem_preimage, h0, h0', zero_add] at *
      exact ⟨⟨h1, by rw [mem_preimage, ← h2]; exact ha.2⟩, h2⟩
    · have hR : R ≤ R' := le_max_left _ _
      have h0 : f a.1 = 0 := hflat _ ((lt_neg.2 ht).trans_le (neg_le_abs _))
      have h0' : f (a.1.1, t) = 0 := hflat _ ((lt_neg.2 ht').trans_le (neg_le_abs t))
      obtain ⟨h1, h2⟩ := h.static_neg _ t ha.1 (ht.trans_le (neg_le_neg hR))
        (ht'.trans_le (neg_le_neg hR))
      simp only [Φ', V', g, mem_preimage, h0, h0', zero_add] at *
      exact ⟨⟨h1, by rw [mem_preimage, ← h2]; exact ha.2⟩, h2⟩
    · have h0 : f q = 0 := hflat _ (ht.trans_le (le_abs_self _))
      simp only [Φ', V', g, mem_preimage, h0, zero_add] at *
      exact h.zero_pos q hq.1 ((le_max_left _ _).trans_lt ht)
    · have h0 : f q = 0 := hflat _ ((lt_neg.2 ht).trans_le (neg_le_abs _))
      simp only [Φ', V', g, mem_preimage, h0, zero_add] at *
      exact h.zero_neg q hq.1 (ht.trans_le (neg_le_neg (le_max_left _ _)))
    · refine (h.edge_zero t _ (mem_ball_zero_iff.2
        (hin (0, t) ⟨left_mem_Icc.2 zero_le_one, trivial⟩ v hv).2)).trans (forall_congr' fun k => ?_)
      simp [(hfre t).1 k]
    · refine (h.edge_one t _ (mem_ball_zero_iff.2
        (hin (1, t) ⟨right_mem_Icc.2 zero_le_one, trivial⟩ v hv).2)).trans (forall_congr' fun k => ?_)
      simp [(hfre t).2 k]
  have hbound : ∀ q, ‖CR.rep (ξ - η) q‖ ≤ ρ' / 2 := fun q => by
    by_cases hq : q ∈ strip
    · exact hclose q hq
    · rw [CR.rep_of_notMem _ hq, norm_zero]
      positivity
  refine ⟨Φ', _, V', _, ρ', R', hchart, min_le_left _ _, fun a ha => ha.2, ξ - η,
    ⟨⟨ρ' / 2, half_lt_self hρ0, hbound⟩, fun q hq => ?_⟩, fun J P _ _ c hreg => ?_⟩
  · show _ = Φ (q, f q + CR.rep (ξ - η) q)
    rw [map_sub, Pi.sub_apply, hrepη q hq, add_sub_cancel]
    exact hu.2 q hq
  set a := chartLead Φ fun _ : P => J
  set b := chartZero Φ fun _ : P => J
  set a' := chartLead Φ' fun _ : P => J
  set b' := chartZero Φ' fun _ : P => J
  set w : P × StripSections d p := (0, η)
  have hopen := isOpen_stripDomain (d := d) (P := P) hp hp' isOpen_univ ρ'
  have hev : stripMap a' b' =ᶠ[𝓝 (c, ξ - η)] fun z => stripMap a b (z + w) := by
    filter_upwards [hopen.mem_nhds
      ⟨mem_univ _, ρ' / 2, half_lt_self hρ0, hbound⟩] with z hz
    obtain ⟨r, hr, hle⟩ := hz.2
    refine stripMap_congr ?_
    filter_upwards [hjet, Lp.coeFn_add (CR.jet z.2) (CR.jet η), CR.rep_ae_eq z.2,
      ae_mem_stripSet] with q h₁ h₂ h₃ h₄
    have hV' := (hin q h₄ _ (mem_ball_zero_iff.2 (((congrArg (fun v => ‖v‖) h₃).trans_le
      (hle q)).trans_lt hr))).1
    obtain ⟨-, hA, hB⟩ := hcoef (q, (CR.jet z.2 q).1) hV' J
    have hsum : CR.jet (z + w).2 q = CR.jet z.2 q +
        (f q, fderiv ℝ f q (1, 0), fderiv ℝ f q (0, 1)) := by
      show CR.jet (z.2 + η) q = _
      rw [← h₁]
      exact h₂
    show (CR.jet z.2 q).2.1 + GLUB.chartA Φ' J (q, (CR.jet z.2 q).1) (CR.jet z.2 q).2.2 +
        GLUB.chartB Φ' J (q, (CR.jet z.2 q).1) =
      (CR.jet (z + w).2 q).2.1 + GLUB.chartA Φ J (q, (CR.jet (z + w).2 q).1)
        (CR.jet (z + w).2 q).2.2 + GLUB.chartB Φ J (q, (CR.jet (z + w).2 q).1)
    rw [hsum]
    have hA' : GLUB.chartA Φ' J (q, (CR.jet z.2 q).1) =
        GLUB.chartA Φ J (q, f q + (CR.jet z.2 q).1) := hA
    have hB' : GLUB.chartB Φ' J (q, (CR.jet z.2 q).1) =
        GLUB.chartB Φ J (q, f q + (CR.jet z.2 q).1) + fderiv ℝ f q (1, 0) +
          GLUB.chartA Φ J (q, f q + (CR.jet z.2 q).1) (fderiv ℝ f q (0, 1)) := hB
    rw [hA', hB']
    simp only [Prod.fst_add, Prod.snd_add, map_add, add_comm _ (f q)]
    abel
  have hzw : ((c, ξ - η) : P × StripSections d p) + w = (c, ξ) := by simp [w]
  refine ⟨?_, ?_⟩
  · show stripMap a' b' (c, ξ - η) = 0
    rw [hev.eq_of_nhds]
    show stripMap a b _ = 0
    rw [hzw]
    exact hreg.1
  · rw [hev.fderiv_eq, fderiv_comp_add_right, hzw]
    exact hreg.2

end FloerAnalysis.TR
