/-
The linearised equation at a disc is Fredholm of index the Maslov index.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.RepLimits
import Canon.Lemmas.FloerAnalysis.TR.ChartStripCoeff
import Canon.Lemmas.FloerAnalysis.TR.DiscFrame
import Canon.Lemmas.FloerAnalysis.TR.DiscSection
import Canon.Lemmas.FloerAnalysis.TR.DiscTaming

/-!
# The index of a disc

In every chart family the linearised equation at a disc that is smooth up to the edges with
exponential ends is Fredholm, and its index is the Maslov index of the class of the disc: in the
frame that carries the Maslov index of the disc, the structures along it, scaled towards `i`, form
a tamed family with tamed turned ends.

## Main results

* `FloerAnalysis.TR.contDiffOn_static_framedStructure`: the framed scaled structures as a field.
* `FloerAnalysis.TR.isFredholm_index_linearisation_of_smooth`: the index along smooth discs.
* `FloerAnalysis.TR.hasDiscIndex_of_smooth`: the index of every disc.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter HeegaardFloer

noncomputable section

namespace FloerAnalysis.TR

open Gauge GLUB IndexBridge

variable {D : PointedDiagram} {A : AnalyticData D}

/-- The scaled path at the parameter one is the path. -/
theorem chartA_scaledPath_one (J : A.PathsOf)
    (Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d)
    {z : (ℝ × ℝ) × (Fin D.d → ℂ)} (hz : z.1.1 ∈ Icc (0 : ℝ) 1) :
    chartA Φ (Scaling.scaledPath (fun _ _ => (1 : ℝ)) J.1) z = chartA Φ J.1 z := by
  have h : Scaling.scaleToI 1 (Scaling.modelMap (J.1 z.1.1 (Φ z))) =
      Scaling.modelMap (J.1 z.1.1 (Φ z)) := by
    refine Scaling.scaleToI_one (ContinuousLinearMap.ext fun v => ?_)
      (A.toNearlySymmetricData.isUnit_scaling J.2 hz (Φ z) (right_mem_Icc.2 zero_le_one)).1
    exact J.2.1.1 z.1.1 hz (Φ z) v
  show _ = (fibreDeriv Φ z).inverse.comp _
  rw [← show flatPath (Scaling.scaledPath (fun _ _ => (1 : ℝ)) J.1) z.1.1 (Φ z) =
    flatPath J.1 z.1.1 (Φ z) from h]
  rfl

variable {x y : D.Generator}
  {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))} {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)}
  {ρ R r T : ℝ} {Q : (ℝ × ℝ) × (Fin D.d → ℂ) → (Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ)}

/-- The framed scaled structures are smooth on the cube times a ball and do not depend on `t`
beyond a time from which the frame does not. -/
theorem contDiffOn_static_framedStructure
    (h : IsDiscChart (lowerTorus D) (upperTorus D) x.1 y.1 Φ Ψ V W ρ R) (hr : r < ρ)
    (hQ : ∀ z ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ×ˢ closedBall (0 : Fin D.d → ℂ) r,
      IsUnit (Q z))
    (hQs : ContDiffOn ℝ ∞ Q ((Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ×ˢ closedBall 0 r))
    (hT : R < T) (hQp : ∀ s v t, T ≤ t → Q ((s, t), v) = Q ((s, T), v))
    (hQm : ∀ s v t, t ≤ -T → Q ((s, t), v) = Q ((s, -T), v)) (J : A.PathsOf) :
    ContDiffOn ℝ ∞
        (fun a : (ℝ × ℝ × ℝ) × (Fin D.d → ℂ) => framedStructure Φ Q J a.1.1 (a.1.2, a.2))
        ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) ×ˢ closedBall 0 r) ∧
      (∀ τ : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ≥ T, ∀ v ∈ closedBall (0 : Fin D.d → ℂ) r,
        framedStructure Φ Q J τ ((s, t), v) = framedStructure Φ Q J τ ((s, T), v)) ∧
      ∀ τ : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ≤ -T, ∀ v ∈ closedBall (0 : Fin D.d → ℂ) r,
        framedStructure Φ Q J τ ((s, t), v) = framedStructure Φ Q J τ ((s, -T), v) := by
  have hstat : ∀ {s t T' : ℝ} {v : Fin D.d → ℂ}, s ∈ Icc (0 : ℝ) 1 →
      v ∈ closedBall (0 : Fin D.d → ℂ) r → (R < T' ∧ R < t ∨ T' < -R ∧ t < -R) →
      Q ((s, t), v) = Q ((s, T'), v) → ∀ τ : ℝ,
        framedStructure Φ Q J τ ((s, t), v) = framedStructure Φ Q J τ ((s, T'), v) :=
    fun hs hv ht he τ => by
      rw [framedStructure, framedStructure, he]
      exact congrArg (Ring.inverse _ * · * _)
        ((static_fibreDeriv h (mem_source h hr ⟨⟨hs, trivial⟩, hv⟩) ht).2 _)
  refine ⟨?_, fun τ s hs t ht v hv => hstat hs hv (Or.inl ⟨hT, hT.trans_le ht⟩) (hQp s v t ht) τ,
    fun τ s hs t ht v hv => hstat hs hv
      (Or.inr ⟨neg_lt_neg hT, lt_of_le_of_lt ht (neg_lt_neg hT)⟩) (hQm s v t ht) τ⟩
  set S := (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ×ˢ closedBall (0 : Fin D.d → ℂ) r
  set S' : Set ((ℝ × ℝ) × ℝ × (Fin D.d → ℂ)) :=
    (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ×ˢ (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : Fin D.d → ℂ) r)
  have hlead : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × ℝ × (Fin D.d → ℂ) =>
      chartLead Φ (fun τ : ℝ => Scaling.scaledPath (fun _ _ => τ) J.1) q.1 q.2) S' := by
    refine (contDiffOn_chartLead_and_chartZero h.isOpen_source h.contMDiffOn h.isInvertible
      (U := Icc (0 : ℝ) 1) _ (fun x₀ => ?_)
      fun q hq => ⟨hq.1.1, hq.2.1, mem_source h hr ⟨hq.1, hq.2.2⟩⟩).1
    intro a ha
    obtain ⟨hu₁, hu₂, -⟩ :=
      A.toNearlySymmetricData.coefficients_scaledPath J.2 ha.1 x₀ ha.2
    refine (ContDiffAt.comp_contDiffWithinAt
      (g := fun w : ℝ × ((Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ)) => Scaling.scaleToI w.1 w.2)
      (f := fun a : ℝ × (ℝ × (Fin D.d → ℂ)) => (a.1, PathCoefficients.coefficients J.1 x₀ a.2)) a
      (Scaling.contDiffAt_scaleToI hu₁ hu₂)
      (contDiff_fst.contDiffWithinAt.prodMk
        ((((isAlmostComplexPath_iff_contDiffOn_coefficients.1 J.2.1).2 x₀).comp
          contDiff_snd.contDiffOn fun b hb => hb.2) a ha))).congr (fun b hb => ?_) ?_
    · exact (A.toNearlySymmetricData.coefficients_scaledPath J.2 hb.1 x₀ hb.2).2.2
    · exact (A.toNearlySymmetricData.coefficients_scaledPath J.2 ha.1 x₀ ha.2).2.2
  have hsw : ContDiff ℝ ∞
      fun a : (ℝ × ℝ × ℝ) × (Fin D.d → ℂ) =>
        ((a.1.2, (a.1.1, a.2)) : (ℝ × ℝ) × ℝ × (Fin D.d → ℂ)) :=
    (contDiff_snd.comp contDiff_fst).prodMk
      ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  have hpr : ContDiff ℝ ∞ fun a : (ℝ × ℝ × ℝ) × (Fin D.d → ℂ) => (a.1.2, a.2) :=
    (contDiff_snd.comp contDiff_fst).prodMk contDiff_snd
  exact (((IndexBridge.contDiffOn_ringInverse hQs hQ).comp hpr.contDiffOn
    fun a ha => ⟨ha.1.2, ha.2⟩).clm_comp
      (hlead.comp hsw.contDiffOn fun a ha => ⟨ha.1.2, ha.1.1, ha.2⟩)).clm_comp
    (hQs.comp hpr.contDiffOn fun a ha => ⟨ha.1.2, ha.2⟩)

/-- The operator depends only on the values of the structure on the strip. -/
theorem linOperator_congr_strip {p : ℝ≥0∞} [Fact (1 ≤ p)] {d : ℕ}
    {F₀ F₁ : ℝ → Submodule ℝ (Fin d → ℂ)} {K K' B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (h : EqOn K K' strip) :
    linOperator (F₀ := F₀) (F₁ := F₁) (p := p) K B = linOperator K' B := by
  have hae : (fun x => linJet (K x) (B x)) =ᵐ[MeasureTheory.volume.restrict
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))] fun x => linJet (K' x) (B x) :=
    CR.ae_mem_strip.mono fun x hx => congrArg (linJet · (B x)) (h hx)
  have : CR.coeffMap (p := p) (fun x => linJet (K x) (B x)) =
      CR.coeffMap fun x => linJet (K' x) (B x) := by
    by_cases h' : MeasureTheory.MemLp (fun x => linJet (K x) (B x)) ⊤
        (MeasureTheory.volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))
    · rw [CR.coeffMap, CR.coeffMap, dif_pos h', dif_pos (h'.ae_eq hae),
        (MeasureTheory.MemLp.toLp_eq_toLp_iff h' (h'.ae_eq hae)).2 hae]
    · rw [CR.coeffMap, CR.coeffMap, dif_neg h',
        dif_neg fun e => h' (e.ae_eq hae.symm)]
  rw [linOperator, linOperator, this]

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The index along a smooth disc.**  At a disc, holomorphic or not, that is smooth up to the
edges with exponential ends the linearised equation is Fredholm of index the Maslov index. -/
theorem isFredholm_index_linearisation_of_smooth (hp : 2 < p) (hp' : p ≠ ⊤) (J : A.PathsOf)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : IsWhitneyDisk (lowerTorus D) (upperTorus D) x.1 y.1 u)
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) u)
    (hends : HasExponentialEnds 𝓘(ℝ, Fin D.d → ℂ) u x.1 y.1)
    (h : IsDiscChart (lowerTorus D) (upperTorus D) x.1 y.1 Φ Ψ V W ρ R)
    {ξ : StripSections D.d p} (hξ : IsSectionOf Φ ρ ξ u) :
    (linearisation Φ J.1 ξ).IsFredholm ∧
      ∀ μ : ℤ, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper)
        (Quot.mk _ ⟨u, hu⟩ : WhitneyClass (lowerTorus D) (upperTorus D) x.1 y.1) μ →
        LinearMap.index (linearisation Φ J.1 ξ : StripSections D.d p →ₗ[ℝ]
          MeasureTheory.Lp (Fin D.d → ℂ) p (MeasureTheory.volume.restrict strip)) = μ := by
  obtain ⟨hf, hdec⟩ := hξ.smooth_decay h hsm hends
  obtain ⟨⟨r₀, hr₀, hr₀'⟩, hsec⟩ := hξ
  obtain ⟨r, hr0, hr, hfr⟩ : ∃ r, 0 < r ∧ r < ρ ∧ ∀ q, ‖CR.rep ξ q‖ ≤ r :=
    ⟨max r₀ (ρ / 2), (half_pos h.radius_pos).trans_le (le_max_right _ _),
      max_lt hr₀ (half_lt_self h.radius_pos), fun q => (hr₀' q).trans (le_max_left _ _)⟩
  obtain ⟨Q, T, φp, φm, hT, hQs, hQ, hQp, hQm, hQe, hφ, hend, hindex⟩ :=
    IndexBridge.exists_bridge D ⟨x.2.1, x.2.2⟩ ⟨y.2.1, y.2.2⟩ h hr0.le hr
  obtain ⟨T₁, hT₁, hTR⟩ : ∃ T₁, T ≤ T₁ ∧ R + 1 < T₁ :=
    ⟨max T (R + 2), le_max_left _ _, lt_of_lt_of_le (by linarith) (le_max_right _ _)⟩
  replace hQp : ∀ s v t, T₁ ≤ t → Q ((s, t), v) = Q ((s, T₁), v) := fun s v t ht =>
    (hQp s v t (hT₁.trans ht)).trans (hQp s v T₁ hT₁).symm
  replace hQm : ∀ s v t, t ≤ -T₁ → Q ((s, t), v) = Q ((s, -T₁), v) := fun s v t ht =>
    (hQm s v t (ht.trans (neg_le_neg hT₁))).trans (hQm s v (-T₁) (neg_le_neg hT₁)).symm
  replace hend := fun (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (t : ℝ) (φ : Fin D.d → ℝ)
      (ht : T₁ ≤ t ∧ φ = φp ∨ t ≤ -T₁ ∧ φ = φm) => hend s hs t φ
        (ht.imp (And.imp_left hT₁.trans) (And.imp_left fun e => e.trans (neg_le_neg hT₁)))
  replace hT := hT.trans_le hT₁
  clear hT₁
  obtain ⟨B, hB, hfr'⟩ := exists_framed_linearisation hp hp' (J := J.1)
    (isStripCoeff_const h (EuclideanSpace ℝ (Fin 0)) J) hr0 hr hfr hf hdec hTR hQs
    (fun z hz => (hQ z hz).1) hQp hQm hQe fun s hs t φ ht => hend s hs t φ ht J.1
  obtain ⟨hFs, hFp, hFm⟩ :=
    contDiffOn_static_framedStructure h hr (fun z hz => (hQ z hz).1) hQs hT hQp hQm J
  obtain ⟨hGs, hlim, hdlim⟩ := contDiffOn_hasEndLimits_comp_section hr0 hf (fun q _ => hfr q)
    hdec hFs (fun τ _ => hFp τ) (fun τ _ => hFm τ)
  have h0 : (0 : Fin D.d → ℂ) ∈ closedBall (0 : Fin D.d → ℂ) r := mem_closedBall_self hr0.le
  have hstatic : ∀ t : ℝ, ContDiffOn ℝ ∞
      (fun q : ℝ × ℝ × ℝ => framedStructure Φ Q J q.1 ((q.2.1, t), 0))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) := fun t =>
    hFs.comp (f := fun q : ℝ × ℝ × ℝ => (((q.1, q.2.1, t)), (0 : Fin D.d → ℂ)))
      ((contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk contDiff_const)).prodMk
        contDiff_const).contDiffOn fun q hq => ⟨⟨hq.1, hq.2.1, trivial⟩, h0⟩
  have htamed := isTamedFamily_framedStructure (J := J) h hr hQ hQe
    (g := fun q => (q, CR.rep ξ q)) fun q hq =>
      ⟨rfl, mem_closedBall_zero_iff.2 (hfr q), fun he k => by
        rcases he with e | e <;>
          rw [show q = (q.1, q.2) from rfl, e]
        exacts [CR.rep_mem_left ξ q.2 k, CR.rep_mem_right ξ q.2 k]⟩
  have htamed_end : ∀ t : ℝ, IsTamedFamily fun q : ℝ × ℝ × ℝ =>
      framedStructure Φ Q J q.1 ((q.2.1, t), 0) := fun t =>
    isTamedFamily_framedStructure (J := J) h hr hQ hQe
      (g := fun q => ((q.1, t), 0)) fun q hq => ⟨rfl, h0, fun _ _ => Complex.zero_im⟩
  have htp : ∀ τ ∈ Icc (0 : ℝ) 1,
      IsTurnedTame φp (fun a => framedStructure Φ Q J a.1 ((a.2, T₁), 0)) τ := fun τ hτ =>
    isTurnedTame_framedStructure h hr hQ hQe (Or.inl hT) hr0.le
      (fun s hs => hend s hs T₁ φp (Or.inl ⟨le_rfl, rfl⟩) J.1) hτ
  have htm : ∀ τ ∈ Icc (0 : ℝ) 1,
      IsTurnedTame φm (fun a => framedStructure Φ Q J a.1 ((a.2, -T₁), 0)) τ := fun τ hτ =>
    isTurnedTame_framedStructure h hr hQ hQe (Or.inr (neg_lt_neg hT)) hr0.le
      (fun s hs => hend s hs (-T₁) φm (Or.inr ⟨le_rfl, rfl⟩) J.1) hτ
  have hone : ∀ q ∈ strip, framedStructure Φ Q J 1 (q, CR.rep ξ q) =
      Ring.inverse (Q (q, CR.rep ξ q)) * chartA Φ J.1 (q, CR.rep ξ q) * Q (q, CR.rep ξ q) :=
    fun q hq => by rw [framedStructure, chartA_scaledPath_one J Φ hq.1]
  have hball : IsBallSection ρ (CR.rep ξ) :=
    ⟨CR.continuousOn_rep ξ, fun q _ => mem_ball_zero_iff.2 ((hfr q).trans_lt hr),
      CR.rep_mem_left ξ, CR.rep_mem_right ξ, (GLUB.tendsto_rep_zero hp hp' ξ).1,
      (GLUB.tendsto_rep_zero hp hp' ξ).2⟩
  obtain ⟨hF, hi⟩ := isFredholm_index_linOperator_of_tamedFamily (A := B) (J := fun q =>
    framedStructure Φ Q J q.1 (q.2, CR.rep ξ q.2)) hp hp' htamed hGs (htamed_end T₁) (hstatic T₁)
    (htamed_end (-T₁)) (hstatic (-T₁)) hlim hdlim (fun k n => (hφ k n).1) (fun k n => (hφ k n).2)
    hB htp htm
  rw [linOperator_congr_strip (K' := framedLead Φ J.1 Q ξ) hone] at hF hi
  obtain ⟨hL, hLi⟩ := hfr' hF
  refine ⟨hL, fun μ hμ => (hLi.trans hi).trans ?_⟩
  exact ((hindex ⟨u, hu⟩ _ hball hsec μ).1 hμ).symm

/-- **The index of a disc.** -/
theorem hasDiscIndex_of_smooth (hp : 2 < p) (hp' : p ≠ ⊤)
    (hsmooth : ∀ (x y : D.Generator) (J : A.PathsOf)
      (v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)),
      IsDisc A J x y v → IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) v ∧
        HasExponentialEnds 𝓘(ℝ, Fin D.d → ℂ) v x.1 y.1) :
    HasDiscIndex A p := fun J x y u hu _ _ _ _ _ _ h _ hξ =>
  isFredholm_index_linearisation_of_smooth hp hp' J hu.1 (hsmooth x y J u hu).1
    (hsmooth x y J u hu).2 h hξ

end FloerAnalysis.TR
