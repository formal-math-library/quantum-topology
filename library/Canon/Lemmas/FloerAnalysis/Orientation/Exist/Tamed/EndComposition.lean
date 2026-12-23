/-
Families made of a field with limits at the ends and a parameter.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.EndCalculus
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeFill
import Canon.Lemmas.FloerAnalysis.TR.LinearisedFredholm

/-!
# Fields with a parameter

A field of the strip with smooth limits at both ends, put with a parameter `τ` into a smooth
function, is a family on the cube that has, with its derivative, limits at both ends.

## Main results

* `FloerAnalysis.Orientation.contDiffOn_hasEndLimits_comp_of_tendsto`: the family of a field that
  tends to functions of `s`.
* `FloerAnalysis.Orientation.contDiffOn_hasEndLimits_comp`: that of a field with limits.
-/

open Set Filter HeegaardFloer
open scoped ContDiff Topology

noncomputable section

namespace FloerAnalysis.Orientation

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
  [NormedSpace ℝ G] {f : ℝ × ℝ → E} {l : ℝ → E}

/-- Far out at an end a field with a limit tends to it. -/
theorem EndLimit.tendsto {σ : ℤˣ} (h : EndLimit f l σ) {L : Filter ℝ}
    (hL : Tendsto (fun t : ℝ => ((σ : ℤ) : ℝ) * t) L atTop) {τ₀ s₀ : ℝ}
    (hs : s₀ ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun q : ℝ × ℝ × ℝ => f q.2) (Gauge.endFilter τ₀ s₀ L) (𝓝 (l s₀)) := by
  have hsn : Tendsto (fun q : ℝ × ℝ × ℝ => q.2.1) (Gauge.endFilter τ₀ s₀ L) (𝓝[Icc (0 : ℝ) 1] s₀) :=
    tendsto_fst.comp tendsto_snd
  have h2 : Tendsto (fun q : ℝ × ℝ × ℝ => f q.2 - l q.2.1) (Gauge.endFilter τ₀ s₀ L) (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨T, hT⟩ := h.exists_norm_sub_le (half_pos hε)
    filter_upwards [Gauge.eventually_mem_endFilter τ₀ s₀ L,
      (hL.comp (tendsto_snd.comp tendsto_snd)).eventually (eventually_ge_atTop T)] with q hq hqT
    rw [dist_zero_right]
    exact (hT q.2 hq.2 hqT).trans_lt (half_lt_self hε)
  simpa using h2.add ((h.contDiffOn_limit.continuousOn _ hs).tendsto.comp hsn)

/-- The derivative of a field with a limit tends to that of the limit. -/
theorem EndLimit.tendsto_fderivWithin {σ : ℤˣ} (h : EndLimit f l σ) {L : Filter ℝ}
    (hL : Tendsto (fun t : ℝ => ((σ : ℤ) : ℝ) * t) L atTop) {τ₀ s₀ : ℝ}
    (hs : s₀ ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun q : ℝ × ℝ × ℝ => fderivWithin ℝ f HeegaardFloer.strip q.2)
      (Gauge.endFilter τ₀ s₀ L)
      (𝓝 ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (derivWithin l (Icc 0 1) s₀))) := by
  set e₁ := ContinuousLinearMap.fst ℝ ℝ ℝ
  set e₂ := ContinuousLinearMap.snd ℝ ℝ ℝ
  have key : ∀ A : ℝ × ℝ →L[ℝ] E, A = e₁.smulRight (A (1, 0)) + e₂.smulRight (A (0, 1)) := fun A =>
    ContinuousLinearMap.ext fun v => by
      conv_lhs => rw [show v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) by ext <;> simp]
      rw [map_add, map_smul, map_smul]
      rfl
  have h1 := (h.fderivWithin_apply (1, 0)).tendsto hL (τ₀ := τ₀) hs
  have h2 := (h.fderivWithin_apply (0, 1)).tendsto hL (τ₀ := τ₀) hs
  rw [show ((1 : ℝ), (0 : ℝ)).1 • derivWithin l (Icc 0 1) s₀ = derivWithin l (Icc 0 1) s₀ from
    one_smul ℝ _] at h1
  rw [show ((0 : ℝ), (1 : ℝ)).1 • derivWithin l (Icc 0 1) s₀ = 0 from zero_smul ℝ _] at h2
  have hc : ∀ e : ℝ × ℝ →L[ℝ] ℝ, Continuous fun v : E => e.smulRight v := fun e =>
    (ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) E e).continuous
  have hsum := ((hc e₁).continuousAt.tendsto.comp h1).add ((hc e₂).continuousAt.tendsto.comp h2)
  rw [show e₂.smulRight (0 : E) = 0 from ContinuousLinearMap.ext fun v => by simp, add_zero] at hsum
  exact hsum.congr fun q => (key _).symm

variable {Φ : ℝ × E → G}

/-- One end of the family, for a field that tends there with its derivative to a function of
`s`. -/
theorem tendsto_comp_end (hlc : ContDiffOn ℝ ∞ l (Icc 0 1))
    (hf : ContDiffOn ℝ ∞ f HeegaardFloer.strip)
    (hΦ : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p ∈ HeegaardFloer.strip, ContDiffAt ℝ ∞ Φ (τ, f p))
    (hΦl : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ Φ (τ, l s))
    {L : Filter ℝ} {τ₀ s₀ : ℝ} (hτ : τ₀ ∈ Icc (0 : ℝ) 1) (hs : s₀ ∈ Icc (0 : ℝ) 1)
    (hv : Tendsto (fun q : ℝ × ℝ × ℝ => f q.2) (Gauge.endFilter τ₀ s₀ L) (𝓝 (l s₀)))
    (hd : Tendsto (fun q : ℝ × ℝ × ℝ => fderivWithin ℝ f HeegaardFloer.strip q.2)
      (Gauge.endFilter τ₀ s₀ L)
      (𝓝 ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (derivWithin l (Icc 0 1) s₀)))) :
    Tendsto (fun q : ℝ × ℝ × ℝ => Φ (q.1, f q.2)) (Gauge.endFilter τ₀ s₀ L)
        (𝓝 (Φ (τ₀, l s₀))) ∧
      Tendsto (fderivWithin ℝ (fun q : ℝ × ℝ × ℝ => Φ (q.1, f q.2))
          (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ)) (Gauge.endFilter τ₀ s₀ L)
        (𝓝 (fderivWithin ℝ (fun q : ℝ × ℝ × ℝ => Φ (q.1, l q.2.1))
          (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) (τ₀, s₀, 0))) := by
  set Q : Set (ℝ × ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ
  set P₂ : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ := ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)
  set P₁ : ℝ × ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  have hτn : Tendsto (fun q : ℝ × ℝ × ℝ => q.1) (Gauge.endFilter τ₀ s₀ L) (𝓝 τ₀) :=
    tendsto_fst.mono_right nhdsWithin_le_nhds
  have hk : Tendsto (fun q : ℝ × ℝ × ℝ => (q.1, f q.2)) (Gauge.endFilter τ₀ s₀ L) (𝓝 (τ₀, l s₀)) :=
    hτn.prodMk_nhds hv
  have hat := hΦl τ₀ hτ s₀ hs
  refine ⟨hat.continuousAt.tendsto.comp hk, ?_⟩
  have hder : ∀ q ∈ Q, fderivWithin ℝ (fun q : ℝ × ℝ × ℝ => Φ (q.1, f q.2)) Q q =
      (fderiv ℝ Φ (q.1, f q.2)).comp
        (P₁.prod ((fderivWithin ℝ f HeegaardFloer.strip q.2).comp P₂)) := fun q hq =>
    ((((hΦ q.1 hq.1 q.2 hq.2).differentiableAt (by simp)).hasFDerivAt).comp_hasFDerivWithinAt q
      ((hasFDerivWithinAt_fst (p := q)).prodMk
        (((hf.differentiableOn (by simp) q.2 hq.2).hasFDerivWithinAt).comp q
          hasFDerivWithinAt_snd fun a ha => ha.2))).fderivWithin (Gauge.uniqueDiffOn_domain q hq)
  have hlim : fderivWithin ℝ (fun q : ℝ × ℝ × ℝ => Φ (q.1, l q.2.1)) Q (τ₀, s₀, 0) =
      (fderiv ℝ Φ (τ₀, l s₀)).comp (P₁.prod
        (((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (derivWithin l (Icc 0 1) s₀)).comp P₂)) := by
    have h1 : HasFDerivWithinAt (fun p : ℝ × ℝ => l p.1)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (derivWithin l (Icc 0 1) s₀))
        HeegaardFloer.strip (s₀, 0) := by
      have h0 := ((hlc.differentiableOn (by simp) s₀
        hs).hasDerivWithinAt.hasFDerivWithinAt).comp (f := fun p : ℝ × ℝ => p.1) (s₀, (0 : ℝ))
        (hasFDerivWithinAt_fst (s := HeegaardFloer.strip))
        (fun p (hp : p ∈ HeegaardFloer.strip) => hp.1)
      exact h0.congr_fderiv (ContinuousLinearMap.ext fun v => by simp)
    exact ((hat.differentiableAt (by simp)).hasFDerivAt.comp_hasFDerivWithinAt (τ₀, s₀, (0 : ℝ))
      ((hasFDerivWithinAt_fst (p := (τ₀, s₀, (0 : ℝ)))).prodMk
        (h1.comp (f := fun a : ℝ × ℝ × ℝ => a.2) (τ₀, s₀, (0 : ℝ))
          (hasFDerivWithinAt_snd (s := Q)) fun a ha => ha.2))).fderivWithin
      (Gauge.uniqueDiffOn_domain _ ⟨hτ, hs, mem_univ _⟩)
  rw [hlim]
  have hD : Tendsto (fun q : ℝ × ℝ × ℝ => fderiv ℝ Φ (q.1, f q.2)) (Gauge.endFilter τ₀ s₀ L)
      (𝓝 (fderiv ℝ Φ (τ₀, l s₀))) :=
    (hat.continuousAt_fderiv (by simp)).tendsto.comp hk
  have hc : Continuous fun A : ℝ × ℝ →L[ℝ] E => P₁.prod (A.comp P₂) := by
    rw [show (fun A : ℝ × ℝ →L[ℝ] E => P₁.prod (A.comp P₂)) = fun A =>
        (ContinuousLinearMap.inl ℝ ℝ E).comp P₁ +
          (ContinuousLinearMap.inr ℝ ℝ E).comp (A.comp P₂) from
      funext fun A => ContinuousLinearMap.ext fun v => by simp]
    exact continuous_const.add
      (continuous_const.clm_comp (continuous_id.clm_comp continuous_const))
  refine ((isBoundedBilinearMap_comp.continuous.tendsto
    (fderiv ℝ Φ (τ₀, l s₀), P₁.prod (((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
      (derivWithin l (Icc 0 1) s₀)).comp P₂))).comp
    (hD.prodMk_nhds ((hc.tendsto _).comp hd))).congr' ?_
  filter_upwards [Gauge.eventually_mem_endFilter τ₀ s₀ L] with q hq
  exact (hder q hq).symm

/-- **Fields tending to functions of `s`.** With a parameter the family is smooth and has limits,
with its derivative, at both ends, when the field tends there with its derivative to functions of
`s`. -/
theorem contDiffOn_hasEndLimits_comp_of_tendsto {lp lm : ℝ → E}
    (hf : ContDiffOn ℝ ∞ f HeegaardFloer.strip) (hlp : ContDiffOn ℝ ∞ lp (Icc 0 1))
    (hlm : ContDiffOn ℝ ∞ lm (Icc 0 1))
    (hΦ : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p ∈ HeegaardFloer.strip, ContDiffAt ℝ ∞ Φ (τ, f p))
    (hΦp : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ Φ (τ, lp s))
    (hΦm : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ Φ (τ, lm s))
    (hp : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      Tendsto (fun q : ℝ × ℝ × ℝ => f q.2) (Gauge.endFilter τ s atTop) (𝓝 (lp s)) ∧
        Tendsto (fun q : ℝ × ℝ × ℝ => fderivWithin ℝ f HeegaardFloer.strip q.2)
          (Gauge.endFilter τ s atTop)
          (𝓝 ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (derivWithin lp (Icc 0 1) s))))
    (hm : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      Tendsto (fun q : ℝ × ℝ × ℝ => f q.2) (Gauge.endFilter τ s atBot) (𝓝 (lm s)) ∧
        Tendsto (fun q : ℝ × ℝ × ℝ => fderivWithin ℝ f HeegaardFloer.strip q.2)
          (Gauge.endFilter τ s atBot)
          (𝓝 ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (derivWithin lm (Icc 0 1) s)))) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => Φ (q.1, f q.2))
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) ∧
      TR.HasEndLimits (fun q : ℝ × ℝ × ℝ => Φ (q.1, f q.2)) (fun a => Φ (a.1, lp a.2))
        (fun a => Φ (a.1, lm a.2)) ∧
      TR.HasEndLimits (fderivWithin ℝ (fun q : ℝ × ℝ × ℝ => Φ (q.1, f q.2))
          (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ))
        (fun a => fderivWithin ℝ (fun q : ℝ × ℝ × ℝ => Φ (q.1, lp q.2.1))
          (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) (a.1, a.2, 0))
        (fun a => fderivWithin ℝ (fun q : ℝ × ℝ × ℝ => Φ (q.1, lm q.2.1))
          (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) (a.1, a.2, 0)) := by
  have hG : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => Φ (q.1, f q.2))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) := fun q hq =>
    (hΦ q.1 hq.1 q.2 hq.2).comp_contDiffWithinAt q
      (contDiffWithinAt_fst.prodMk ((hf q.2 hq.2).comp q contDiffWithinAt_snd fun a ha => ha.2))
  have ht := fun τ (hτ : τ ∈ Icc (0 : ℝ) 1) s (hs : s ∈ Icc (0 : ℝ) 1) =>
    tendsto_comp_end hlp hf hΦ hΦp hτ hs (hp τ hτ s hs).1 (hp τ hτ s hs).2
  have hb := fun τ (hτ : τ ∈ Icc (0 : ℝ) 1) s (hs : s ∈ Icc (0 : ℝ) 1) =>
    tendsto_comp_end hlm hf hΦ hΦm hτ hs (hm τ hτ s hs).1 (hm τ hτ s hs).2
  exact ⟨hG, ⟨hG.continuousOn, fun τ hτ s hs => (ht τ hτ s hs).1,
      fun τ hτ s hs => (hb τ hτ s hs).1⟩,
    ⟨hG.continuousOn_fderivWithin Gauge.uniqueDiffOn_domain (by simp),
      fun τ hτ s hs => (ht τ hτ s hs).2, fun τ hτ s hs => (hb τ hτ s hs).2⟩⟩

/-- **Fields with a parameter.** The family is smooth and has limits, with its derivative, at
both ends. -/
theorem contDiffOn_hasEndLimits_comp {lp lm : ℝ → E}
    (hf : ContDiffOn ℝ ∞ f HeegaardFloer.strip) (hp : EndLimit f lp 1) (hm : EndLimit f lm (-1))
    (hΦ : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p ∈ HeegaardFloer.strip, ContDiffAt ℝ ∞ Φ (τ, f p))
    (hΦp : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ Φ (τ, lp s))
    (hΦm : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ Φ (τ, lm s)) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => Φ (q.1, f q.2))
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) ∧
      TR.HasEndLimits (fun q : ℝ × ℝ × ℝ => Φ (q.1, f q.2)) (fun a => Φ (a.1, lp a.2))
        (fun a => Φ (a.1, lm a.2)) ∧
      TR.HasEndLimits (fderivWithin ℝ (fun q : ℝ × ℝ × ℝ => Φ (q.1, f q.2))
          (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ))
        (fun a => fderivWithin ℝ (fun q : ℝ × ℝ × ℝ => Φ (q.1, lp q.2.1))
          (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) (a.1, a.2, 0))
        (fun a => fderivWithin ℝ (fun q : ℝ × ℝ × ℝ => Φ (q.1, lm q.2.1))
          (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) (a.1, a.2, 0)) := by
  have hpos : Tendsto (fun t : ℝ => (((1 : ℤˣ) : ℤ) : ℝ) * t) atTop atTop :=
    tendsto_id.congr fun t => by simp
  have hneg : Tendsto (fun t : ℝ => (((-1 : ℤˣ) : ℤ) : ℝ) * t) atBot atTop := by
    simpa using tendsto_neg_atBot_atTop
  exact contDiffOn_hasEndLimits_comp_of_tendsto hf hp.contDiffOn_limit hm.contDiffOn_limit hΦ hΦp
    hΦm (fun τ _ s hs => ⟨hp.tendsto hpos hs, hp.tendsto_fderivWithin hpos hs⟩)
    fun τ _ s hs => ⟨hm.tendsto hneg hs, hm.tendsto_fderivWithin hneg hs⟩

end FloerAnalysis.Orientation
