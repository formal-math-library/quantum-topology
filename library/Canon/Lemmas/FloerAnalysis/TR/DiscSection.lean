/-
The section of a disc, and coefficients along it.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.ChartTranslation
import Canon.Lemmas.FloerAnalysis.TR.LinearisedFredholm
import Canon.Lemmas.FloerAnalysis.TR.NearbySections

/-!
# The section of a disc and coefficients along it

In a chart family the section of a disc that is smooth up to the edges and converges
exponentially is smooth and becomes small, with its derivative, at both ends.  A smooth field
on `(τ, s, t, v)` that does not depend on `t` beyond a time, read along such a section, has
limits with its derivative at both ends.

## Main results

* `FloerAnalysis.TR.IsSectionOf.smooth_decay`: the section.
* `FloerAnalysis.TR.contDiffOn_hasEndLimits_comp_section`: fields along the section.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter HeegaardFloer

noncomputable section

namespace FloerAnalysis.TR

open Gauge

section Section

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The section of a smooth disc with exponential ends is smooth up to the edges and tends to zero
with its derivative at both ends. -/
theorem IsSectionOf.smooth_decay (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    {u : C(closedBall (0 : ℂ) 1, X)} (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u)
    (hends : HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) u x y) {ξ : StripSections d p}
    (hξ : IsSectionOf Φ ρ ξ u) :
    ContDiffOn ℝ ∞ (CR.rep ξ) strip ∧ ∀ ε > 0, ∃ T, ∀ q ∈ strip, T ≤ |q.2| →
      ‖CR.rep ξ q‖ ≤ ε ∧ ‖fderivWithin ℝ (CR.rep ξ) strip q‖ ≤ ε := by
  have hsv := contMDiffOn_stripForm_of_smooth hsm
  have hnear : ∀ q ∈ strip, (q, stripForm u q) ∈ W := fun q hq => (hξ.eq_inverse h hq).1
  have heq : EqOn (CR.rep ξ) (fun q => Ψ (q, stripForm u q)) strip :=
    fun q hq => (hξ.eq_inverse h hq).2.symm
  have hf : ContDiffOn ℝ ∞ (fun q => Ψ (q, stripForm u q)) strip := contMDiffOn_iff_contDiffOn.1
    (h.contMDiffOn_inverse.comp (contMDiffOn_id.prodMk hsv) hnear)
  obtain ⟨-, C, δ, hδ, hC⟩ :=
    GLUB.hasDecayingJet_chart_section h hsv hnear hends.1 hends.2
  refine ⟨hf.congr heq, fun ε hε => ?_⟩
  have hlim : Tendsto (fun t : ℝ => C * Real.exp (-δ * t)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))).const_mul C
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hlim.eventually_le_const hε)
  refine ⟨T, fun q hq hTq => ⟨?_, ?_⟩⟩
  · rw [heq hq]
    exact (hC q hq).1.trans (hT _ hTq)
  · rw [fderivWithin_congr heq (heq hq)]
    exact (hC q hq).2.trans (hT _ hTq)

end Section

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {f : ℝ × ℝ → E} {r : ℝ} {F : (ℝ × ℝ × ℝ) × E → W}

/-- The limit at one end of a field along a small map, with the limit of its derivative. -/
theorem tendsto_comp_section_end (hr : 0 < r) (hf : ContDiffOn ℝ ∞ f strip)
    (hfr : ∀ q ∈ strip, ‖f q‖ ≤ r)
    (hF : ContDiffOn ℝ ∞ F
      ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) ×ˢ closedBall (0 : E) r))
    {l : Filter ℝ} {T : ℝ}
    (hstat : ∀ᶠ t in l, ∀ᶠ t' in 𝓝 t, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ v ∈ closedBall (0 : E) r, F ((τ, s, t'), v) = F ((τ, s, T), v))
    (hl : Tendsto (fun t : ℝ => |t|) l atTop)
    (hdec : ∀ ε > 0, ∃ T, ∀ q ∈ strip, T ≤ |q.2| → ‖f q‖ ≤ ε ∧ ‖fderivWithin ℝ f strip q‖ ≤ ε)
    {τ₀ s₀ : ℝ} (hτ : τ₀ ∈ Icc (0 : ℝ) 1) (hs : s₀ ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun q : ℝ × ℝ × ℝ => F (q, f q.2)) (endFilter τ₀ s₀ l)
        (𝓝 (F ((τ₀, s₀, T), 0))) ∧
      Tendsto (fderivWithin ℝ (fun q : ℝ × ℝ × ℝ => F (q, f q.2))
          (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ)) (endFilter τ₀ s₀ l)
        (𝓝 (fderivWithin ℝ (fun q : ℝ × ℝ × ℝ => F ((q.1, q.2.1, T), 0))
          (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) (τ₀, s₀, 0))) := by
  set Q : Set (ℝ × ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ
  have hQ : UniqueDiffOn ℝ Q := (uniqueDiffOn_Icc zero_lt_one).prod
    ((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ)
  set S := Q ×ˢ closedBall (0 : E) r
  have hS : UniqueDiffOn ℝ S := hQ.prod (uniqueDiffOn_convex (convex_closedBall 0 r)
    ((nonempty_ball.2 hr).mono ball_subset_interior_closedBall))
  set L : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod 0)
  set k : ℝ × ℝ × ℝ → (ℝ × ℝ × ℝ) × E := fun q => ((q.1, q.2.1, T), f q.2)
  have hL : ∀ q, HasFDerivAt (fun q : ℝ × ℝ × ℝ => (q.1, q.2.1, T)) L q := fun q =>
    hasFDerivAt_fst.prodMk ((hasFDerivAt_fst.comp q hasFDerivAt_snd).prodMk
      (hasFDerivAt_const T q))
  set J : ℝ × ℝ × ℝ → (ℝ × ℝ × ℝ →L[ℝ] (ℝ × ℝ × ℝ) × E) := fun q =>
    L.prod ((fderivWithin ℝ f strip q.2).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
  have hkJ : ∀ q ∈ Q, HasFDerivWithinAt k (J q) Q q := fun q hq =>
    (hL q).hasFDerivWithinAt.prodMk
      (((hf.differentiableOn (by simp) q.2 hq.2).hasFDerivWithinAt).comp q
        hasFDerivWithinAt_snd fun a ha => ha.2)
  have hkS : MapsTo k Q S := fun q hq =>
    ⟨⟨hq.1, hq.2.1, mem_univ _⟩, mem_closedBall_zero_iff.2 (hfr q.2 hq.2)⟩
  have hmem := eventually_mem_endFilter τ₀ s₀ l
  have ht : Tendsto (fun q : ℝ × ℝ × ℝ => q.2.2) (endFilter τ₀ s₀ l) l :=
    tendsto_snd.comp tendsto_snd
  have hsmall : ∀ ε > 0, ∀ᶠ q in endFilter τ₀ s₀ l,
      ‖f q.2‖ ≤ ε ∧ ‖fderivWithin ℝ f strip q.2‖ ≤ ε := fun ε hε => by
    obtain ⟨T', hT'⟩ := hdec ε hε
    filter_upwards [hmem, (hl.comp ht).eventually (eventually_ge_atTop T')] with q hq hq'
    exact hT' q.2 hq.2 hq'
  have hzero : Tendsto (fun q : ℝ × ℝ × ℝ => f q.2) (endFilter τ₀ s₀ l) (𝓝 0) ∧
      Tendsto (fun q : ℝ × ℝ × ℝ => fderivWithin ℝ f strip q.2) (endFilter τ₀ s₀ l) (𝓝 0) := by
    constructor <;> refine Metric.tendsto_nhds.2 fun ε hε => ?_ <;>
      filter_upwards [hsmall (ε / 2) (half_pos hε)] with q hq <;> rw [dist_zero_right]
    exacts [by linarith [hq.1], by linarith [hq.2]]
  have h₀ : ((τ₀, s₀, T), (0 : E)) ∈ S :=
    ⟨⟨hτ, hs, mem_univ _⟩, mem_closedBall_self hr.le⟩
  have hk : Tendsto k (endFilter τ₀ s₀ l) (𝓝[S] ((τ₀, s₀, T), 0)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hmem.mono fun q hq => hkS hq⟩
    refine Tendsto.prodMk_nhds (Tendsto.prodMk_nhds ?_ (Tendsto.prodMk_nhds ?_ tendsto_const_nhds))
      hzero.1
    · exact tendsto_fst.mono_right nhdsWithin_le_nhds
    · exact (tendsto_fst.comp tendsto_snd).mono_right nhdsWithin_le_nhds
  have hagree : ∀ᶠ q in endFilter τ₀ s₀ l, q ∈ Q ∧
      (fun q : ℝ × ℝ × ℝ => F (q, f q.2)) =ᶠ[𝓝[Q] q] F ∘ k := by
    filter_upwards [hmem, ht.eventually hstat] with q hq hq'
    refine ⟨hq, ?_⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      ((((continuous_snd.comp continuous_snd).tendsto q).eventually hq'))] with a ha ha'
    exact ha' a.1 ha.1 a.2.1 ha.2.1 (f a.2) (mem_closedBall_zero_iff.2 (hfr a.2 ha.2))
  refine ⟨((hF.continuousOn _ h₀).tendsto.comp hk).congr' (hagree.mono fun q hq => ?_), ?_⟩
  · exact (hq.2.eq_of_nhdsWithin hq.1).symm
  set DF := fderivWithin ℝ F S
  have hlim : fderivWithin ℝ (fun q : ℝ × ℝ × ℝ => F ((q.1, q.2.1, T), 0)) Q (τ₀, s₀, 0) =
      (DF ((τ₀, s₀, T), 0)).comp (L.prod 0) :=
    ((hF.differentiableOn (by simp) _ h₀).hasFDerivWithinAt.comp
      (f := fun q : ℝ × ℝ × ℝ => ((q.1, q.2.1, T), (0 : E))) (τ₀, s₀, (0 : ℝ))
      ((hL _).hasFDerivWithinAt.prodMk (hasFDerivWithinAt_const 0 _ _))
      fun a ha => ⟨⟨ha.1, ha.2.1, mem_univ _⟩, mem_closedBall_self hr.le⟩).fderivWithin
      (hQ _ ⟨hτ, hs, mem_univ _⟩)
  set P₁ : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) × E :=
    (ContinuousLinearMap.inl ℝ (ℝ × ℝ × ℝ) E).comp L
  set P₂ : E →L[ℝ] (ℝ × ℝ × ℝ) × E := ContinuousLinearMap.inr ℝ (ℝ × ℝ × ℝ) E
  have hJeq : J = fun q => P₁ + P₂.comp
      ((fderivWithin ℝ f strip q.2).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) :=
    funext fun q => ContinuousLinearMap.ext fun a => by simp [J, P₁, P₂]
  have hJ : Tendsto J (endFilter τ₀ s₀ l) (𝓝 (L.prod 0)) := by
    rw [hJeq, show L.prod 0 = P₁ + P₂.comp ((0 : ℝ × ℝ →L[ℝ] E).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) from
        ContinuousLinearMap.ext fun a => by simp [P₁, P₂]]
    have hc : Continuous fun A : ℝ × ℝ →L[ℝ] E =>
        P₂.comp (A.comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) :=
      continuous_const.clm_comp (continuous_id.clm_comp continuous_const)
    exact tendsto_const_nhds.add ((hc.tendsto 0).comp hzero.2)
  rw [hlim]
  refine ((isBoundedBilinearMap_comp.continuous.tendsto (DF ((τ₀, s₀, T), 0), L.prod 0)).comp
    ((((hF.continuousOn_fderivWithin hS (by simp)) _ h₀).tendsto.comp hk).prodMk_nhds hJ)).congr'
      (hagree.mono fun q hq => ?_)
  rw [hq.2.fderivWithin_eq (hq.2.eq_of_nhdsWithin hq.1)]
  exact (((hF.differentiableOn (by simp) _ (hkS hq.1)).hasFDerivWithinAt.comp q (hkJ q hq.1)
    hkS).fderivWithin (hQ _ hq.1)).symm

/-- **Fields along a section.**  A smooth field on the cube times a ball that does not depend on
`t` beyond `T`, read along a smooth map into the ball that tends to zero with its derivative, is
smooth and has limits, with its derivative, at both ends. -/
theorem contDiffOn_hasEndLimits_comp_section (hr : 0 < r) (hf : ContDiffOn ℝ ∞ f strip)
    (hfr : ∀ q ∈ strip, ‖f q‖ ≤ r)
    (hdec : ∀ ε > 0, ∃ T, ∀ q ∈ strip, T ≤ |q.2| → ‖f q‖ ≤ ε ∧ ‖fderivWithin ℝ f strip q‖ ≤ ε)
    (hF : ContDiffOn ℝ ∞ F
      ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) ×ˢ closedBall (0 : E) r)) {T : ℝ}
    (hpos : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ≥ T, ∀ v ∈ closedBall (0 : E) r,
      F ((τ, s, t), v) = F ((τ, s, T), v))
    (hneg : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ≤ -T, ∀ v ∈ closedBall (0 : E) r,
      F ((τ, s, t), v) = F ((τ, s, -T), v)) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => F (q, f q.2))
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) ∧
      HasEndLimits (fun q : ℝ × ℝ × ℝ => F (q, f q.2)) (fun a => F ((a.1, a.2, T), 0))
        (fun a => F ((a.1, a.2, -T), 0)) ∧
      HasEndLimits (fderivWithin ℝ (fun q : ℝ × ℝ × ℝ => F (q, f q.2))
          (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ))
        (fun a => fderivWithin ℝ (fun q : ℝ × ℝ × ℝ => F ((q.1, q.2.1, T), 0))
          (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) (a.1, a.2, 0))
        (fun a => fderivWithin ℝ (fun q : ℝ × ℝ × ℝ => F ((q.1, q.2.1, -T), 0))
          (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) (a.1, a.2, 0)) := by
  have hQ : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :=
    (uniqueDiffOn_Icc zero_lt_one).prod ((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ)
  have hG : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => F (q, f q.2))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) :=
    hF.comp (contDiffOn_id.prodMk (hf.comp contDiffOn_snd fun a ha => ha.2))
      fun a ha => ⟨ha, mem_closedBall_zero_iff.2 (hfr a.2 ha.2)⟩
  have htop := fun τ (hτ : τ ∈ Icc (0 : ℝ) 1) s (hs : s ∈ Icc (0 : ℝ) 1) =>
    tendsto_comp_section_end hr hf hfr hF (l := atTop) (T := T)
      ((eventually_gt_atTop T).mono fun t ht => (eventually_gt_nhds ht).mono
        fun t' ht' τ hτ s hs v hv => hpos τ hτ s hs t' ht'.le v hv)
      tendsto_abs_atTop_atTop hdec hτ hs
  have hbot := fun τ (hτ : τ ∈ Icc (0 : ℝ) 1) s (hs : s ∈ Icc (0 : ℝ) 1) =>
    tendsto_comp_section_end hr hf hfr hF (l := atBot) (T := -T)
      ((eventually_lt_atBot (-T)).mono fun t ht => (eventually_lt_nhds ht).mono
        fun t' ht' τ hτ s hs v hv => hneg τ hτ s hs t' ht'.le v hv)
      tendsto_abs_atBot_atTop hdec hτ hs
  exact ⟨hG, ⟨hG.continuousOn, fun τ hτ s hs => (htop τ hτ s hs).1,
      fun τ hτ s hs => (hbot τ hτ s hs).1⟩,
    ⟨hG.continuousOn_fderivWithin hQ (by simp), fun τ hτ s hs => (htop τ hτ s hs).2,
      fun τ hτ s hs => (hbot τ hτ s hs).2⟩⟩

end FloerAnalysis.TR
