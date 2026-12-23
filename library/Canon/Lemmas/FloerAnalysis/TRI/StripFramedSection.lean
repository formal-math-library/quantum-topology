/-
The framed strip along a section of a part of the strip from its ends.
-/
import Canon.Lemmas.FloerAnalysis.TRI.StripFramedEnds
import Canon.Lemmas.FloerAnalysis.TRI.TriangleFrameGauge

/-!
# The framed strip along a section of a part of the strip

Along a section of a chart family over a part of the strip the scaled structures of a family of
nearly symmetric structures, in a frame of the chart family, are smooth and the term of order zero
is continuous.  When the part is the strip without finitely many punctures, the structures have
turned ends and the frame has limits in the ends, they are a framed strip, and the frame and its
inverse change frames of sections.

## Main results

* `FloerAnalysis.IsStripEnd.hasFrameLimits_frame`: the limits of a frame in an end.
* `FloerAnalysis.MultiAnalyticData.contDiffOn_stripStructure`: the structures and the term.
* `FloerAnalysis.MultiAnalyticData.isFramedStrip_strip`: the framed strip and the gauge.
-/

open Set Metric Filter HeegaardFloer HeegaardFloer.PathCoefficients
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis

open Gauge GLUB IndexBridge

/-- The frame along the section has limits in an end with invertible value. -/
theorem IsStripEnd.hasFrameLimits_frame {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] {Dom : Set (ℝ × ℝ)}
    {J : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    {Je : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {l : Filter ℝ} {U : Set ℝ} {W : ℝ × ℝ → ℝ × ℝ} {κ : ℝ × ℝ → ℂ} {θ : ℝ × ℝ → ℝ}
    {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Q : (ℝ × ℝ) × (Fin d → ℂ) → RealLinearMaps d}
    {f : ℝ × ℝ → Fin d → ℂ} {ρ r r' : ℝ} (he : IsStripEnd Dom J Je l U W κ θ)
    (hQ : IsStripFrame Dom Φ Q f ρ r r')
    (hQT : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ U, ∀ t' ∈ U, ∀ v, Q (W (s, t), v) = Q (W (s, t'), v))
    {t₀ : ℝ} (ht₀ : t₀ ∈ U)
    (hf₀ : ∀ s ∈ Icc (0 : ℝ) 1,
      Tendsto (fun w => f (W w)) ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ l) (𝓝 0) ∧
        Tendsto (fderivWithin ℝ (fun w => f (W w)) strip) ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ l) (𝓝 0))
    (hQ' : ∀ s ∈ Icc (0 : ℝ) 1,
      ∃ Q', HasDerivWithinAt (fun a => Q (W (a, t₀), 0)) Q' (Icc 0 1) s) :
    Punctured.HasFrameLimits l fun w => Q (W w, f (W w)) := by
  have key := fun s (hs : s ∈ Icc (0 : ℝ) 1) => (hQ' s hs).imp fun Q' h' =>
    he.tendsto_sectionFrame hQ.smooth hQ.norm_le hQ.value_lt hQ.radius_pos
      hQ.frame_smooth hQT hs (hf₀ s hs).1 (hf₀ s hs).2 ht₀ h'
  refine ⟨fun s hs => (he.eventually_mem s).mono fun w hw => ⟨⟨hw.1, trivial⟩,
      (he.fderivWithin_comp_end (g := fun x => Q (x, f x)) hw
        (he.differentiableWithinAt_strip ((hQ.frame_smooth.comp (f := fun x => (x, f x))
          (contDiffOn_id.prodMk hQ.smooth) fun x hx => ⟨hx, (hQ.mem_ball x).1⟩))
          (he.point w hw).1)).1⟩,
    fun s hs => ?_, fun s hs => ?_⟩
  · obtain ⟨Q', h1, -, -⟩ := key s hs
    exact ⟨_, (hQ.frame _ ⟨(he.point (s, t₀) ⟨hs, ht₀⟩).1,
      mem_closedBall_self hQ.radius_pos.le⟩).1, h1⟩
  · obtain ⟨Q', -, h2, h3⟩ := key s hs
    refine ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight Q', ?_⟩
    have hlin := ((ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) (RealLinearMaps d)
      (ContinuousLinearMap.fst ℝ ℝ ℝ)).continuous.tendsto Q' |>.comp h2).add
        ((ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) (RealLinearMaps d)
          (ContinuousLinearMap.snd ℝ ℝ ℝ)).continuous.tendsto 0 |>.comp h3)
    simp only [map_zero, add_zero, ContinuousLinearMap.smulRightL_apply_apply] at hlin
    refine hlin.congr fun w => ContinuousLinearMap.ext fun z => ?_
    have hz : z = z.1 • ((1 : ℝ), (0 : ℝ)) + z.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    conv_rhs => rw [hz, map_add, map_smul, map_smul]
    rfl

namespace MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D)
  {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
  {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))} {ρ r r' : ℝ} {Dom : Set (ℝ × ℝ)}
  (hV : IsOpen V) (hΦ : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin D.d → ℂ)) 𝓘(ℝ, Fin D.d → ℂ) ∞ Φ V)
  (hinv : ∀ q ∈ V, (fibreDeriv Φ q).IsInvertible) (hsub : Dom ×ˢ ball 0 ρ ⊆ V)
  {J : ℝ × ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
  (hJ : ∀ q ∈ Dom,
    IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric fun _ => J q)
  {Q : (ℝ × ℝ) × (Fin D.d → ℂ) → RealLinearMaps D.d} {f : ℝ × ℝ → Fin D.d → ℂ}
  (hQ : IsStripFrame Dom Φ Q f ρ r r')
  (hJc : ∀ x₀ : SymmetricProductSpace D.Surface D.d, ContDiffOn ℝ ∞
    (fun q : (ℝ × ℝ) × (Fin D.d → ℂ) => coefficients (fun _ => J q.1) x₀ (0, q.2))
    (Dom ×ˢ (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀).target))

include Δ hV hΦ hinv hsub hJ hQ hJc in
/-- **The scaled structures and the term along a section** are smooth, resp. continuous, on a part
of the strip that is relatively open in the strip without the origin. -/
theorem contDiffOn_stripStructure (hUD : UniqueDiffOn ℝ Dom)
    (hset : ∀ q ∈ Dom, Dom =ᶠ[𝓝 q] triangleStrip) :
    ContDiffOn ℝ ∞ (stripStructure Dom Φ Q J f) (Icc (0 : ℝ) 1 ×ˢ Dom) ∧
      ContinuousOn (stripTerm Φ Q J f) Dom := by
  set S := Dom ×ˢ ball (0 : Fin D.d → ℂ) ρ
  have hι : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => (q, f q)) Dom := contDiffOn_id.prodMk hQ.smooth
  have hιS : MapsTo (fun q : ℝ × ℝ => (q, f q)) Dom S := fun q hq => ⟨hq, (hQ.mem_ball q).2⟩
  obtain ⟨ha, hb⟩ := contDiffOn_chartA_chartB_family hV hΦ hinv
    (π := fun q => q) (S := S) contDiffOn_id (fun q hq => hsub hq) (fun q => J q.1) fun x₀ =>
      (hJc x₀).comp (f := fun b : ((ℝ × ℝ) × (Fin D.d → ℂ)) × (Fin D.d → ℂ) => (b.1.1, b.2))
        (((contDiff_fst.comp contDiff_fst).contDiffOn).prodMk contDiffOn_snd)
        fun b hb => ⟨hb.1.1, hb.2⟩
  have hG : ContDiffOn ℝ ∞ (fun q => Q (q, f q)) Dom :=
    hQ.frame_smooth.comp hι fun q hq => ⟨hq, (hQ.mem_ball q).1⟩
  have hGu : ∀ q ∈ Dom, IsUnit (Q (q, f q)) := fun q hq =>
    (hQ.frame (q, f q) ⟨hq, (hQ.mem_ball q).1⟩).1
  refine ⟨?_, ?_⟩
  · refine (Δ.contDiffOn_scaledFrame hV hΦ hinv
      (Ω := Icc (0 : ℝ) 1 ×ˢ Dom) (π := fun a : ℝ × ℝ × ℝ => (a.2, f a.2))
      (hι.comp contDiffOn_snd fun a ha => ha.2) (fun a ha => hsub (hιS ha.2))
      (τ := fun a => a.1) contDiffOn_fst (fun a ha => ha.1)
      (js := fun a => J a.2) (fun a ha => hJ _ ha.2)
      (fun x₀ => (hJc x₀).comp (f := fun b : (ℝ × ℝ × ℝ) × (Fin D.d → ℂ) => (b.1.2, b.2))
        (((contDiff_snd.comp contDiff_fst).contDiffOn).prodMk contDiffOn_snd)
        fun b hb => ⟨hb.1.2, hb.2⟩)
      (hG.comp contDiffOn_snd fun a ha => ha.2) fun a ha => hGu _ ha.2).congr fun a ha => ?_
    exact stripStructure_of_mem ha.2 _
  · have hdG := fun e => (hG.continuousOn_fderivWithin hUD (by simp)).clm_apply
      (continuousOn_const (c := (e : ℝ × ℝ)))
    have hda := (continuousOn_fderiv_section hUD isOpen_ball ha).comp hι.continuousOn hιS
    have hdb := (continuousOn_fderiv_section hUD isOpen_ball hb).comp hι.continuousOn hιS
    have hdf := (hQ.smooth.continuousOn_fderivWithin hUD (by simp)).clm_apply
      (continuousOn_const (c := ((0 : ℝ), (1 : ℝ))))
    refine ((IndexBridge.contDiffOn_ringInverse hG hGu).continuousOn.clm_comp
      (((hdG (1, 0)).add ((ha.continuousOn.comp hι.continuousOn hιS).clm_comp (hdG (0, 1)))).add
        (((((ContinuousLinearMap.apply ℝ (Fin D.d → ℂ)).continuous.comp_continuousOn hdf).clm_comp
          hda).add hdb).clm_comp hG.continuousOn))).congr fun q hq => ?_
    rw [stripTerm, frameTerm, sectionTerm]
    simp only [← fderivWithin_congr_set (hset q hq)]
    rfl

variable {C : Finset ℝ} {φp φm : Fin D.d → ℝ} {ψ : C → Fin D.d → ℝ}

include Δ hV hΦ hinv hsub hJ hQ in
/-- **The framed strip along a section**, with the frame as gauge, from the ends. -/
theorem isFramedStrip_strip (hD : Dom = Punctured.puncturedStrip C)
    (hedge : ∀ q ∈ Dom, q.1 = 0 ∨ q.1 = 1 → ∃ m : Fin N, ∀ w ∈ ball (0 : Fin D.d → ℂ) ρ,
      w ∈ realVectors D.d → Φ (q, w) ∈ torus (range ∘ D.curve m))
    (hK : ContDiffOn ℝ ∞ (stripStructure Dom Φ Q J f) (Icc (0 : ℝ) 1 ×ˢ Dom))
    (hB : ContinuousOn (stripTerm Φ Q J f) Dom)
    (htop : ∃ Jl, Punctured.IsTurnedEnd atTop φp (stripStructure Dom Φ Q J f)
      (stripTerm Φ Q J f) Jl)
    (hbot : ∃ Jl, Punctured.IsTurnedEnd atBot φm (stripStructure Dom Φ Q J f)
      (stripTerm Φ Q J f) Jl)
    (hcor : ∀ c : C, ∃ Jl, Punctured.IsTurnedEnd atBot (ψ c)
      (Punctured.cornerPull c (stripStructure Dom Φ Q J f))
      (Punctured.cornerPullTerm c (stripStructure Dom Φ Q J f) (stripTerm Φ Q J f)) Jl)
    (hgtop : Punctured.HasFrameLimits atTop fun q => Q (q, f q))
    (hgbot : Punctured.HasFrameLimits atBot fun q => Q (q, f q))
    (hgcor : ∀ c ∈ C, Punctured.HasFrameLimits atBot fun w =>
      Q (holoMap (cornerInv c) w, f (holoMap (cornerInv c) w))) :
    Punctured.IsFramedStrip C (stripStructure Dom Φ Q J f) (stripTerm Φ Q J f) φp φm ψ ∧
      Punctured.IsScaledGauge C (fun q => Q (q, f q)) ∧
      Punctured.IsScaledGauge C fun q => Ring.inverse (Q (q, f q)) := by
  subst hD
  have hGu : ∀ q ∈ Punctured.puncturedStrip C, IsUnit (Q (q, f q)) := fun q hq =>
    (hQ.frame (q, f q) ⟨hq, (hQ.mem_ball q).1⟩).1
  have hq : ∀ q ∈ Punctured.puncturedStrip C, (q, f q) ∈ V := fun q hq =>
    hsub ⟨hq, (hQ.mem_ball q).2⟩
  have hfr : ∀ q ∈ Punctured.puncturedStrip C,
      Q (q, f q) * mulI D.d = chartI Φ (q, f q) * Q (q, f q) := fun q hq =>
    (hQ.frame (q, f q) ⟨hq, (hQ.mem_ball q).1⟩).2
  have hG : ContDiffOn ℝ ∞ (fun q => Q (q, f q)) (Punctured.puncturedStrip C) :=
    hQ.frame_smooth.comp (contDiffOn_id.prodMk hQ.smooth) fun q hq => ⟨hq, (hQ.mem_ball q).1⟩
  have hgauge := Punctured.isScaledGauge_of_frameLimits (G := fun q => Q (q, f q)) hG hGu
    (fun q hq he w => hQ.frame_real q hq he (f q) (hQ.mem_ball q).1 (hQ.real q hq he) w)
    hgtop hgbot hgcor
  refine ⟨⟨fun τ hτ q hq' w => ?_, fun q => ?_, fun τ hτ q hq' => ?_, hK, hB, htop, hbot, hcor⟩,
    hgauge⟩
  · rw [stripStructure_of_mem hq']
    exact Δ.scaledFrame_sq (hJ _ hq') (hinv _ (hq q hq')) (hGu q hq') (hfr q hq') hτ w
  · by_cases hq' : q ∈ Punctured.puncturedStrip C
    · rw [stripStructure_of_mem hq']
      exact scaledFrame_zero (hinv _ (hq q hq')) (hGu q hq') (hfr q hq')
    · exact if_neg hq'
  · rw [stripStructure_of_mem hq']
    exact Δ.exists_scaledFrame_form (hJ _ hq') (hinv _ (hq q hq')) (hGu q hq') (hfr q hq')
      hτ (P := q.1 = 0 ∨ q.1 = 1) (ρ := ρ)
      (fun he => ⟨(hQ.mem_ball q).2, hQ.real q hq' he,
        mdifferentiableAt_of_contMDiffOn hV hΦ (hq q hq'), hedge q hq' he⟩)
      fun he w hw => (hQ.frame_real q hq' he (f q) (hQ.mem_ball q).1 (hQ.real q hq' he) w).2 hw

end MultiAnalyticData

end FloerAnalysis
