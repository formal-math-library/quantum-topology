/-
Linearised operators with variable tamed structures are Fredholm, with an index found by homotopy.
-/
import Canon.Lemmas.Analysis.EndomorphismInverse
import Canon.Lemmas.FloerAnalysis.CR.EquicontinuousReps
import Canon.Lemmas.FloerAnalysis.CR.ModelFredholm
import Canon.Lemmas.FloerAnalysis.LP.StripComplete
import Canon.Lemmas.FloerAnalysis.TR.EndLimits
import Canon.Lemmas.FloerAnalysis.TR.GaugeLimits
import Canon.Lemmas.FloerAnalysis.TR.StructureGauge

/-!
# Fredholm property and index of linearised operators

Let `J(τ, s, t)` be a tamed family of complex structures of `ℂ^d` that starts at `i`, and
`B(τ, s, t)` a term of order zero, both with limits as `t → ±∞`, `J` also with its derivative.  If
for each `τ` the operators of the limits are bounded below, the operators
`∂_s + J(τ) ∂_t + B(τ)` on sections with real boundary values are semi-Fredholm, being conjugate by
the gauge of the family to Cauchy-Riemann operators; they form a norm continuous path, so they
are Fredholm with one index, that of the Cauchy-Riemann operator at `τ = 0`.

## Main results

* `FloerAnalysis.TR.isFredholm_index_linOperator_eq`: the theorem.
-/

open scoped ENNReal ContDiff Topology
open MeasureTheory Set Filter

noncomputable section

namespace FloerAnalysis.TR

open Gauge

variable {d : ℕ}

/-- `F` is continuous for `(τ, s)` in the square and every `t`, and tends to `Fp (τ₀, s₀)` resp.
`Fm (τ₀, s₀)` as `(τ, s) → (τ₀, s₀)` and `t → ∞` resp. `-∞`. -/
structure HasEndLimits {X : Type*} [TopologicalSpace X] (F : ℝ × ℝ × ℝ → X)
    (Fp Fm : ℝ × ℝ → X) : Prop where
  /-- Continuity on the domain. -/
  continuousOn : ContinuousOn F (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ)
  /-- The limits at `∞`. -/
  top : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
    Tendsto F (endFilter τ s atTop) (𝓝 (Fp (τ, s)))
  /-- The limits at `-∞`. -/
  bot : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
    Tendsto F (endFilter τ s atBot) (𝓝 (Fm (τ, s)))

/-- A map that does not depend on `t` has itself as limits. -/
theorem hasEndLimits_static {X : Type*} [TopologicalSpace X] {P : ℝ × ℝ → X}
    (hP : ContinuousOn P (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :
    HasEndLimits (fun q => P (q.1, q.2.1)) P P := by
  have h : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ l : Filter ℝ,
      Tendsto (fun q : ℝ × ℝ × ℝ => P (q.1, q.2.1)) (endFilter τ s l) (𝓝 (P (τ, s))) := by
    intro τ hτ s hs l
    refine (hP (τ, s) ⟨hτ, hs⟩).tendsto.comp (f := fun q : ℝ × ℝ × ℝ => (q.1, q.2.1)) ?_
    rw [nhdsWithin_prod_eq]
    exact tendsto_fst.prodMk (tendsto_fst.comp tendsto_snd)
  exact ⟨hP.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
    fun q hq => ⟨hq.1, hq.2.1⟩, fun τ hτ s hs => h τ hτ s hs _, fun τ hτ s hs => h τ hτ s hs _⟩

section Limits

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {F : ℝ × ℝ × ℝ → V →L[ℝ] W} {Fp Fm : ℝ × ℝ → V →L[ℝ] W}

/-- The filters at the ends in the variables `((τ, s), t)`. -/
theorem tendsto_end {l : Filter ℝ} {g : ℝ × ℝ → V →L[ℝ] W}
    (h : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, Tendsto F (endFilter τ s l) (𝓝 (g (τ, s)))) :
    ∀ a ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, Tendsto (fun b : (ℝ × ℝ) × ℝ => F (b.1.1, b.1.2, b.2))
      ((𝓝[Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1] a) ×ˢ l) (𝓝 (g a)) := fun a ha => by
  refine (h a.1 ha.1 a.2 ha.2).comp ?_
  rw [show a = (a.1, a.2) from rfl, nhdsWithin_prod_eq]
  exact (tendsto_fst.comp tendsto_fst).prodMk ((tendsto_snd.comp tendsto_fst).prodMk tendsto_snd)

variable (h : HasEndLimits F Fp Fm)

include h

/-- Continuity in the variables `((τ, s), t)`. -/
theorem HasEndLimits.continuousOn_pair :
    ContinuousOn (fun b : (ℝ × ℝ) × ℝ => F (b.1.1, b.1.2, b.2))
      ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ univ) :=
  h.continuousOn.comp ((continuous_fst.comp continuous_fst).prodMk
    ((continuous_snd.comp continuous_fst).prodMk continuous_snd)).continuousOn
    fun _ hb => ⟨hb.1.1, hb.1.2, trivial⟩

/-- A map with limits at both ends is bounded on the domain. -/
theorem HasEndLimits.exists_bound :
    ∃ C, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖F q‖ ≤ C := by
  obtain ⟨C, hC⟩ := exists_bound_of_ends (isCompact_Icc.prod isCompact_Icc) h.continuousOn_pair
    (tendsto_end h.top) (tendsto_end h.bot)
  exact ⟨C, fun q hq => hC (q.1, q.2.1) ⟨hq.1, hq.2.1⟩ q.2.2⟩

/-- The limits are continuous on the square. -/
theorem HasEndLimits.continuousOn_limits :
    ContinuousOn Fp (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∧
      ContinuousOn Fm (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
  ⟨continuousOn_of_tendsto_end (tendsto_end h.top), continuousOn_of_tendsto_end (tendsto_end h.bot)⟩

/-- The limits are uniform in `s`, for each `τ`. -/
theorem HasEndLimits.uniform {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    (∃ R, ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), R ≤ x.2 →
        ‖F (τ, x.1, x.2) - Fp (τ, x.1)‖ ≤ ε) ∧
      ∃ R, ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), x.2 ≤ R →
        ‖F (τ, x.1, x.2) - Fm (τ, x.1)‖ ≤ ε := by
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨R, hR⟩ := eventually_atTop.1
    (eventually_forall_norm_sub_le_of_tendsto hK (tendsto_end h.top) hε)
  obtain ⟨R', hR'⟩ := eventually_atBot.1
    (eventually_forall_norm_sub_le_of_tendsto hK (tendsto_end h.bot) hε)
  exact ⟨⟨R, fun x hx hxR => hR _ hxR (τ, x.1) ⟨hτ, hx.1⟩⟩,
    ⟨R', fun x hx hxR => hR' _ hxR (τ, x.1) ⟨hτ, hx.1⟩⟩⟩

/-- The slices depend continuously on `τ`, uniformly on the strip. -/
theorem HasEndLimits.uniform_slices {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ τ' ∈ Icc (0 : ℝ) 1, dist τ τ' < δ →
      ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖F (τ, x.1, x.2) - F (τ', x.1, x.2)‖ ≤ ε := by
  obtain ⟨δ, hδ, hδ'⟩ := eventually_forall_norm_sub_le_of_ends (isCompact_Icc.prod isCompact_Icc)
    h.continuousOn_pair (tendsto_end h.top) (tendsto_end h.bot) hε
  refine ⟨δ, hδ, fun τ hτ τ' hτ' hd x hx => hδ' (τ, x.1) ⟨hτ, hx.1⟩ (τ', x.1) ⟨hτ', hx.1⟩ ?_ x.2⟩
  simpa [Prod.dist_eq] using hd

end Limits

variable {J B : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {Jp Jm Bp Bm : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- The term of order zero of `∂_s + J ∂_t + B` in the gauge of the family. -/
def gaugeTerm (J B : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (q : ℝ × ℝ × ℝ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  (Ring.inverse (familyGauge J q)).comp
    (fderivWithin ℝ (familyGauge J) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) q (0, 1, 0) +
      (J q).comp
        (fderivWithin ℝ (familyGauge J) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) q (0, 0, 1)) +
      (B q).comp (familyGauge J q))

/-- The inverse gauge is as smooth as the family. -/
theorem contDiffOn_inverse_familyGauge {n : ℕ∞} (hJ : IsTamedFamily J)
    (hJs : ContDiffOn ℝ n J (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ)) :
    ContDiffOn ℝ n (fun q => Ring.inverse (familyGauge J q))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) := fun q hq => by
  obtain ⟨u, hu⟩ := hJ.isUnit_familyGauge hq.1 hq.2.1 q.2.2
  have hd := u.contDiffAt_ringInverse (n := n)
  rw [hu] at hd
  exact hd.comp_contDiffWithinAt q (contDiffOn_familyGauge hJ hJs q hq)

/-- The four fields made of the gauge have limits at the ends. -/
theorem hasEndLimits_gauge (hJ : IsTamedFamily J)
    (hJs : ContDiffOn ℝ ∞ J (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ))
    (hJp : IsTamedFamily fun q => Jp (q.1, q.2.1))
    (hJps : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => Jp (q.1, q.2.1))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ))
    (hJm : IsTamedFamily fun q => Jm (q.1, q.2.1))
    (hJms : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => Jm (q.1, q.2.1))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ))
    (hlim : HasEndLimits J Jp Jm)
    (hdlim : HasEndLimits (fderivWithin ℝ J (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ))
      (fun a => fderivWithin ℝ (fun q => Jp (q.1, q.2.1))
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) (a.1, a.2, 0))
      (fun a => fderivWithin ℝ (fun q => Jm (q.1, q.2.1))
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) (a.1, a.2, 0))) :
    (HasEndLimits (familyGauge J)
        (fun a => familyGauge (fun q => Jp (q.1, q.2.1)) (a.1, a.2, 0))
        (fun a => familyGauge (fun q => Jm (q.1, q.2.1)) (a.1, a.2, 0)) ∧
      HasEndLimits (fderivWithin ℝ (familyGauge J) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ))
        (fun a => fderivWithin ℝ (familyGauge fun q => Jp (q.1, q.2.1))
          (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) (a.1, a.2, 0))
        (fun a => fderivWithin ℝ (familyGauge fun q => Jm (q.1, q.2.1))
          (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) (a.1, a.2, 0))) ∧
    (HasEndLimits (fun q => Ring.inverse (familyGauge J q))
        (fun a => Ring.inverse (familyGauge (fun q => Jp (q.1, q.2.1)) (a.1, a.2, 0)))
        (fun a => Ring.inverse (familyGauge (fun q => Jm (q.1, q.2.1)) (a.1, a.2, 0))) ∧
      HasEndLimits (fderivWithin ℝ (fun q => Ring.inverse (familyGauge J q))
          (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ))
        (fun a => fderivWithin ℝ (fun q => Ring.inverse (familyGauge (fun q => Jp (q.1, q.2.1)) q))
          (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) (a.1, a.2, 0))
        (fun a => fderivWithin ℝ (fun q => Ring.inverse (familyGauge (fun q => Jm (q.1, q.2.1)) q))
          (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) (a.1, a.2, 0))) := by
  have h1 : ∀ {F : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)},
      ContDiffOn ℝ ∞ F (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) →
      ContDiffOn ℝ 1 F (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) := fun hF =>
    hF.of_le (by simp)
  have hp := fun τ (hτ : τ ∈ Icc (0 : ℝ) 1) s (hs : s ∈ Icc (0 : ℝ) 1) =>
    tendsto_familyGauge hJ (h1 hJs) hJp (h1 hJps) (l := atTop)
      (fun a ha b hb => ⟨hlim.top a ha b hb, hdlim.top a ha b hb⟩) hτ hs
  have hm := fun τ (hτ : τ ∈ Icc (0 : ℝ) 1) s (hs : s ∈ Icc (0 : ℝ) 1) =>
    tendsto_familyGauge hJ (h1 hJs) hJm (h1 hJms) (l := atBot)
      (fun a ha b hb => ⟨hlim.bot a ha b hb, hdlim.bot a ha b hb⟩) hτ hs
  have hG := contDiffOn_familyGauge (n := ⊤) hJ hJs
  have hG' := contDiffOn_inverse_familyGauge (n := ⊤) hJ hJs
  exact ⟨⟨⟨hG.continuousOn, fun τ hτ s hs => (hp τ hτ s hs).1.1,
      fun τ hτ s hs => (hm τ hτ s hs).1.1⟩,
    ⟨hG.continuousOn_fderivWithin uniqueDiffOn_domain (by simp),
      fun τ hτ s hs => (hp τ hτ s hs).1.2, fun τ hτ s hs => (hm τ hτ s hs).1.2⟩⟩,
    ⟨hG'.continuousOn, fun τ hτ s hs => (hp τ hτ s hs).2.1, fun τ hτ s hs => (hm τ hτ s hs).2.1⟩,
    ⟨hG'.continuousOn_fderivWithin uniqueDiffOn_domain (by simp),
      fun τ hτ s hs => (hp τ hτ s hs).2.2, fun τ hτ s hs => (hm τ hτ s hs).2.2⟩⟩

/-- The derivative of a slice `τ = const`. -/
theorem fderivWithin_slice {F : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hF : ContDiffOn ℝ ∞ F (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ)) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) {x : ℝ × ℝ} (hx : x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :
    fderivWithin ℝ (fun y : ℝ × ℝ => F (τ, y.1, y.2)) (Icc (0 : ℝ) 1 ×ˢ univ) x =
      (fderivWithin ℝ F (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) (τ, x.1, x.2)).comp
        (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) :=
  (((hF.differentiableOn (by simp)) (τ, x.1, x.2) ⟨hτ, hx.1, trivial⟩).hasFDerivWithinAt.comp x
    (hasFDerivAt_prodMk_right τ x).hasFDerivWithinAt fun _ hy => ⟨hτ, hy.1, trivial⟩).fderivWithin
      (uniqueDiffOn_stripSet x hx)

/-- The derivative of a map that does not depend on `t` does not depend on `t`. -/
theorem fderivWithin_static {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {P : ℝ × ℝ → W} (hP : DifferentiableOn ℝ P (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    {q : ℝ × ℝ × ℝ} (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :
    fderivWithin ℝ (fun y : ℝ × ℝ × ℝ => P (y.1, y.2.1))
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) q =
      fderivWithin ℝ (fun y : ℝ × ℝ × ℝ => P (y.1, y.2.1))
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) (q.1, q.2.1, 0) := by
  set π : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) with hπ
  have h : ∀ r ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      fderivWithin ℝ (fun y : ℝ × ℝ × ℝ => P (y.1, y.2.1))
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) r =
      (fderivWithin ℝ P (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (r.1, r.2.1)).comp π := fun r hr =>
    ((hP (r.1, r.2.1) ⟨hr.1, hr.2.1⟩).hasFDerivWithinAt.comp r π.hasFDerivAt.hasFDerivWithinAt
      fun y hy => show (y.1, y.2.1) ∈ _ ×ˢ _ from ⟨hy.1, hy.2.1⟩).fderivWithin
        (uniqueDiffOn_domain r hr)
  rw [h q hq, h (q.1, q.2.1, 0) ⟨hq.1, hq.2.1, trivial⟩]

/-- The gauged term of families that do not depend on `t` does not depend on `t`. -/
theorem gaugeTerm_static (hJp : IsTamedFamily fun q => Jp (q.1, q.2.1))
    (hJps : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => Jp (q.1, q.2.1))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ))
    (Bp : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) {q : ℝ × ℝ × ℝ}
    (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :
    gaugeTerm (fun q => Jp (q.1, q.2.1)) (fun q => Bp (q.1, q.2.1)) q =
      gaugeTerm (fun q => Jp (q.1, q.2.1)) (fun q => Bp (q.1, q.2.1)) (q.1, q.2.1, 0) := by
  have hP : ContDiffOn ℝ ∞ (fun a : ℝ × ℝ => familyGauge (fun q => Jp (q.1, q.2.1)) (a.1, a.2, 0))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    (contDiffOn_familyGauge (n := ⊤) hJp hJps).comp
      (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contDiffOn
      fun a ha => ⟨ha.1, ha.2, trivial⟩
  simp only [gaugeTerm]
  rw [show familyGauge (fun q : ℝ × ℝ × ℝ => Jp (q.1, q.2.1)) =
      fun y => familyGauge (fun q => Jp (q.1, q.2.1)) (y.1, y.2.1, 0) from rfl,
    fderivWithin_static (hP.differentiableOn (by simp)) hq]

/-- The gauged term has as limits the gauged terms of the limits. -/
theorem hasEndLimits_gaugeTerm (hJ : IsTamedFamily J)
    (hJs : ContDiffOn ℝ ∞ J (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ))
    (hJp : IsTamedFamily fun q => Jp (q.1, q.2.1))
    (hJps : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => Jp (q.1, q.2.1))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ))
    (hJm : IsTamedFamily fun q => Jm (q.1, q.2.1))
    (hJms : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => Jm (q.1, q.2.1))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ))
    (hlim : HasEndLimits J Jp Jm)
    (hdlim : HasEndLimits (fderivWithin ℝ J (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ))
      (fun a => fderivWithin ℝ (fun q => Jp (q.1, q.2.1))
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) (a.1, a.2, 0))
      (fun a => fderivWithin ℝ (fun q => Jm (q.1, q.2.1))
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) (a.1, a.2, 0)))
    (hB : HasEndLimits B Bp Bm) :
    HasEndLimits (gaugeTerm J B)
      (fun a => gaugeTerm (fun q => Jp (q.1, q.2.1)) (fun q => Bp (q.1, q.2.1)) (a.1, a.2, 0))
      (fun a => gaugeTerm (fun q => Jm (q.1, q.2.1)) (fun q => Bm (q.1, q.2.1)) (a.1, a.2, 0)) := by
  obtain ⟨⟨g, dg⟩, g', -⟩ := hasEndLimits_gauge hJ hJs hJp hJps hJm hJms hlim hdlim
  have happ : ∀ {α : Type} {F : Filter α} {f : α → ℝ × ℝ × ℝ →L[ℝ] ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ))}
      {a : ℝ × ℝ × ℝ →L[ℝ] ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ))} (v : ℝ × ℝ × ℝ),
      Tendsto f F (𝓝 a) → Tendsto (fun q => f q v) F (𝓝 (a v)) := fun v h =>
    ((ContinuousLinearMap.apply ℝ ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) v).continuous.tendsto _).comp h
  refine ⟨?_, fun τ hτ s hs => ?_, fun τ hτ s hs => ?_⟩
  · exact g'.continuousOn.clm_comp (((dg.continuousOn.clm_apply continuousOn_const).add
      (hlim.continuousOn.clm_comp (dg.continuousOn.clm_apply continuousOn_const))).add
      (hB.continuousOn.clm_comp g.continuousOn))
  · exact tendsto_clm_comp (g'.top τ hτ s hs) (((happ _ (dg.top τ hτ s hs)).add
      (tendsto_clm_comp (hlim.top τ hτ s hs) (happ _ (dg.top τ hτ s hs)))).add
      (tendsto_clm_comp (hB.top τ hτ s hs) (g.top τ hτ s hs)))
  · exact tendsto_clm_comp (g'.bot τ hτ s hs) (((happ _ (dg.bot τ hτ s hs)).add
      (tendsto_clm_comp (hlim.bot τ hτ s hs) (happ _ (dg.bot τ hτ s hs)))).add
      (tendsto_clm_comp (hB.bot τ hτ s hs) (g.bot τ hτ s hs)))

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- On each slice the gauge conjugates the operator to the Cauchy-Riemann operator of the gauged
term. -/
theorem exists_conjugation (hJ : IsTamedFamily J)
    (hJs : ContDiffOn ℝ ∞ J (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ))
    (hJp : IsTamedFamily fun q => Jp (q.1, q.2.1))
    (hJps : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => Jp (q.1, q.2.1))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ))
    (hJm : IsTamedFamily fun q => Jm (q.1, q.2.1))
    (hJms : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => Jm (q.1, q.2.1))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ))
    (hlim : HasEndLimits J Jp Jm)
    (hdlim : HasEndLimits (fderivWithin ℝ J (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ))
      (fun a => fderivWithin ℝ (fun q => Jp (q.1, q.2.1))
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) (a.1, a.2, 0))
      (fun a => fderivWithin ℝ (fun q => Jm (q.1, q.2.1))
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) (a.1, a.2, 0)))
    (hB : HasEndLimits B Bp Bm) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ∃ (e : stripBoundarySpace (fun _ => CR.realSubspace d) (fun _ => CR.realSubspace d) p ≃L[ℝ]
        stripBoundarySpace (fun _ => CR.realSubspace d) (fun _ => CR.realSubspace d) p)
      (e' : Lp (Fin d → ℂ) p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) ≃L[ℝ]
        Lp (Fin d → ℂ) p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))),
      ∀ η, linOperator (fun x => J (τ, x.1, x.2)) (fun x => B (τ, x.1, x.2)) (e η) =
        e' (CR.crOperator (fun x => gaugeTerm J B (τ, x.1, x.2)) η) := by
  obtain ⟨⟨g, dg⟩, g', dg'⟩ := hasEndLimits_gauge hJ hJs hJp hJps hJm hJms hlim hdlim
  obtain ⟨a₁, ha₁⟩ := g.exists_bound
  obtain ⟨a₂, ha₂⟩ := dg.exists_bound
  obtain ⟨a₃, ha₃⟩ := g'.exists_bound
  obtain ⟨a₄, ha₄⟩ := dg'.exists_bound
  obtain ⟨a₅, ha₅⟩ := hlim.exists_bound
  obtain ⟨a₆, ha₆⟩ := hB.exists_bound
  have hmaps : MapsTo (fun x : ℝ × ℝ => (τ, x.1, x.2)) (Icc (0 : ℝ) 1 ×ˢ univ)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) := fun x hx => ⟨hτ, hx.1, trivial⟩
  have hG := contDiffOn_familyGauge (n := ⊤) hJ hJs
  have hG' := contDiffOn_inverse_familyGauge (n := ⊤) hJ hJs
  have hsl : ∀ {F : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)},
      ContDiffOn ℝ ∞ F (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) →
      ContDiffOn ℝ ∞ (fun x : ℝ × ℝ => F (τ, x.1, x.2)) (Icc (0 : ℝ) 1 ×ˢ univ) := fun hF =>
    hF.comp (contDiff_const.prodMk contDiff_id).contDiffOn hmaps
  have hcs : ∀ {F : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)},
      ContinuousOn F (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) →
      ContinuousOn (fun x : ℝ × ℝ => F (τ, x.1, x.2)) (Icc (0 : ℝ) 1 ×ˢ univ) := fun hF =>
    hF.comp (continuous_const.prodMk continuous_id).continuousOn hmaps
  have hinv : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ v,
      Ring.inverse (familyGauge J (τ, x.1, x.2)) (familyGauge J (τ, x.1, x.2) v) = v ∧
      familyGauge J (τ, x.1, x.2) (Ring.inverse (familyGauge J (τ, x.1, x.2)) v) = v := by
    intro x hx v
    have hu := hJ.isUnit_familyGauge hτ hx.1 x.2
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def, Ring.inverse_mul_cancel _ hu,
      Ring.mul_inverse_cancel _ hu]
    simp
  have hd : ∀ {F : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {a : ℝ},
      ContDiffOn ℝ ∞ F (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) →
      (∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
        ‖fderivWithin ℝ F (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) q‖ ≤ a) →
      ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖fderivWithin ℝ (fun y : ℝ × ℝ => F (τ, y.1, y.2))
        (Icc (0 : ℝ) 1 ×ˢ univ) x‖ ≤ a := fun {F a} hF ha x hx => by
    rw [fderivWithin_slice hF hτ hx]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp)).trans
        (ha _ (hmaps hx)))
  have hedge : ∀ s ∈ Icc (0 : ℝ) 1, (∀ t v, (∀ k, (v k).im = 0) → familyGauge J (τ, s, t) v = v) →
      ∀ t v, familyGauge J (τ, s, t) v ∈ CR.realSubspace d ↔ v ∈ CR.realSubspace d := by
    intro s hs hfix t v
    refine ⟨fun hv => ?_, fun hv => by rwa [hfix t v hv]⟩
    have h := congrArg ⇑(Ring.inverse (familyGauge J (τ, s, t))) (hfix t _ hv)
    have e : ∀ w, Ring.inverse (familyGauge J (τ, s, t)) (familyGauge J (τ, s, t) w) = w :=
      fun w => (hinv (s, t) ⟨hs, trivial⟩ w).1
    rw [e, e] at h
    rwa [← h]
  obtain ⟨e, e', S, hS, hSb, hSeq, hconj⟩ := exists_structureGaugeEquiv (p := p)
    (F₀ := fun _ => CR.realSubspace d) (F₁ := fun _ => CR.realSubspace d)
    (F₀' := fun _ => CR.realSubspace d) (F₁' := fun _ => CR.realSubspace d)
    (G := fun x => familyGauge J (τ, x.1, x.2))
    (G' := fun x => Ring.inverse (familyGauge J (τ, x.1, x.2)))
    (J := fun x => J (τ, x.1, x.2)) (J' := fun _ => mulI d)
    (A := fun x => B (τ, x.1, x.2)) (hsl hG) (hsl hG') hinv
    (fun x hx v => by rw [mulI_apply]; exact hJ.familyGauge_I hτ hx.1 x.2 v)
    (C := max (max a₁ a₂) (max a₃ a₄))
    (fun x hx => ⟨(ha₁ _ (hmaps hx)).trans (le_max_of_le_left (le_max_left _ _)),
      (hd hG ha₂ x hx).trans (le_max_of_le_left (le_max_right _ _))⟩)
    (fun x hx => ⟨(ha₃ _ (hmaps hx)).trans (le_max_of_le_right (le_max_left _ _)),
      (hd hG' ha₄ x hx).trans (le_max_of_le_right (le_max_right _ _))⟩)
    (hedge 0 (left_mem_Icc.2 zero_le_one) fun t v hv => (hJ.familyGauge_real hτ t hv).1)
    (hedge 1 (right_mem_Icc.2 zero_le_one) fun t v hv => (hJ.familyGauge_real hτ t hv).2)
    (hcs hJs.continuousOn) continuousOn_const (hcs hB.continuousOn)
    ⟨max (max a₅ a₆) ‖mulI d‖, fun x hx =>
      ⟨(ha₅ _ (hmaps hx)).trans (le_max_of_le_left (le_max_left _ _)), le_max_right _ _,
        (ha₆ _ (hmaps hx)).trans (le_max_of_le_left (le_max_right _ _))⟩⟩
  have heq : EqOn S (fun x => gaugeTerm J B (τ, x.1, x.2)) (Icc (0 : ℝ) 1 ×ˢ univ) := fun x hx => by
    rw [hSeq, fderivWithin_slice hG hτ hx]
    simp [gaugeTerm]
  refine ⟨e, e', fun η => ?_⟩
  rw [hconj, linOperator_eq_crOperator (fun x _ v => mulI_apply v) hS hSb]
  refine congrArg e' (Lp.ext ?_)
  obtain ⟨CS, hCS⟩ := hSb
  filter_upwards [CR.isCauchyRiemannOperator_crOperator hS ⟨CS, hCS⟩ η,
    CR.isCauchyRiemannOperator_crOperator (hS.congr heq.symm)
      ⟨CS, fun x hx => (congrArg norm (heq hx)).symm.trans_le (hCS x hx)⟩ η,
    CR.ae_mem_strip] with x h₁ h₂ hx
  rw [h₁, h₂, heq hx]

/-- The Cauchy-Riemann operator of the gauged limit term is bounded below with the operator of
the limit. -/
theorem exists_norm_le_gaugeTerm_static {K C' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hK : IsTamedFamily fun q => K (q.1, q.2.1))
    (hKs : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => K (q.1, q.2.1))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ))
    (hC' : ContinuousOn C' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    (hlow : ∃ C,
      ∀ ξ : stripBoundarySpace (fun _ => CR.realSubspace d) (fun _ => CR.realSubspace d) p,
        ‖ξ‖ ≤ C * ‖linOperator (fun x => K (τ, x.1)) (fun x => C' (τ, x.1)) ξ‖) :
    ∃ C, ∀ η : stripBoundarySpace (fun _ => CR.realSubspace d) (fun _ => CR.realSubspace d) p,
      ‖η‖ ≤ C * ‖CR.crOperator (fun x =>
        gaugeTerm (fun q => K (q.1, q.2.1)) (fun q => C' (q.1, q.2.1)) (τ, x.1, 0)) η‖ := by
  have hKc : ContinuousOn K (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    hKs.continuousOn.comp (f := fun a : ℝ × ℝ => (a.1, a.2, (0 : ℝ)))
      (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).continuousOn
      fun a ha => ⟨ha.1, ha.2, trivial⟩
  have hdK : HasEndLimits (fderivWithin ℝ (fun q : ℝ × ℝ × ℝ => K (q.1, q.2.1))
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ))
      (fun a => fderivWithin ℝ (fun q => K (q.1, q.2.1))
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) (a.1, a.2, 0))
      (fun a => fderivWithin ℝ (fun q => K (q.1, q.2.1))
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) (a.1, a.2, 0)) := by
    have hd : DifferentiableOn ℝ K (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
      (hKs.comp (f := fun a : ℝ × ℝ => (a.1, a.2, (0 : ℝ)))
        (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contDiffOn
        fun a ha => ⟨ha.1, ha.2, trivial⟩).differentiableOn
          (f := K) (by simp)
    have hc := hKs.continuousOn_fderivWithin uniqueDiffOn_domain (by simp)
    have h := hasEndLimits_static (hc.comp (f := fun a : ℝ × ℝ => (a.1, a.2, (0 : ℝ)))
      (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).continuousOn
      (s := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) fun a ha => ⟨ha.1, ha.2, trivial⟩)
    refine ⟨hc, fun a ha b hb => (h.top a ha b hb).congr' ?_,
      fun a ha b hb => (h.bot a ha b hb).congr' ?_⟩ <;>
    · filter_upwards [eventually_mem_endFilter a b _] with q hq
      exact (fderivWithin_static hd hq).symm
  obtain ⟨u, u', hu⟩ := exists_conjugation (p := p) hK hKs hK hKs hK hKs
    (hasEndLimits_static hKc) hdK (hasEndLimits_static hC') hτ
  obtain ⟨C, hC⟩ := hlow
  refine ⟨‖u.symm.toContinuousLinearMap‖ * (|C| * ‖u'.toContinuousLinearMap‖), fun η => ?_⟩
  have heq : CR.crOperator (F₀ := fun _ => CR.realSubspace d) (F₁ := fun _ => CR.realSubspace d)
      (p := p) (fun x => gaugeTerm (fun q => K (q.1, q.2.1)) (fun q => C' (q.1, q.2.1))
        (τ, x.1, 0)) η =
      CR.crOperator (fun x => gaugeTerm (fun q => K (q.1, q.2.1)) (fun q => C' (q.1, q.2.1))
        (τ, x.1, x.2)) η := by
    have hT := hasEndLimits_gaugeTerm hK hKs hK hKs hK hKs
      (hasEndLimits_static hKc) hdK (hasEndLimits_static hC')
    obtain ⟨a, ha⟩ := hT.exists_bound
    refine Lp.ext ?_
    filter_upwards [CR.isCauchyRiemannOperator_crOperator
        (hT.continuousOn.comp (f := fun x : ℝ × ℝ => (τ, x.1, x.2))
          (continuous_const.prodMk continuous_id).continuousOn
          fun x hx => ⟨hτ, hx.1, trivial⟩)
        ⟨a, fun x hx => ha _ ⟨hτ, hx.1, trivial⟩⟩ η,
      CR.isCauchyRiemannOperator_crOperator
        (hT.continuousOn.comp (f := fun x : ℝ × ℝ => (τ, x.1, (0 : ℝ)))
          (continuous_const.prodMk (continuous_fst.prodMk continuous_const)).continuousOn
          fun x hx => ⟨hτ, hx.1, trivial⟩)
        ⟨a, fun x hx => ha _ ⟨hτ, hx.1, trivial⟩⟩ η,
      CR.ae_mem_strip] with x h₁ h₂ hx
    refine h₂.trans (Eq.trans ?_ h₁.symm)
    simp only [Function.comp_apply]
    rw [gaugeTerm_static hK hKs C' (q := (τ, x.1, x.2)) ⟨hτ, hx.1, trivial⟩]
  have h1 : ‖η‖ ≤ ‖u.symm.toContinuousLinearMap‖ * ‖u η‖ := by
    simpa using u.symm.toContinuousLinearMap.le_opNorm (u η)
  refine h1.trans ?_
  rw [mul_assoc, heq]
  refine mul_le_mul_of_nonneg_left ((hC _).trans ?_) (ContinuousLinearMap.opNorm_nonneg _)
  rw [mul_assoc]
  refine mul_le_mul (le_abs_self _) ?_ (norm_nonneg _) (abs_nonneg _)
  exact (congrArg norm (hu η)).trans_le (u'.toContinuousLinearMap.le_opNorm _)

/-- The estimate of a slice of a term with limits whose operators are bounded below. -/
theorem exists_slice_estimate (hp : 2 < p) (hp' : p ≠ ⊤)
    {T : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {Tp Tm : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hT : HasEndLimits T Tp Tm) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1)
    (hlp : ∃ C,
      ∀ η : stripBoundarySpace (fun _ => CR.realSubspace d) (fun _ => CR.realSubspace d) p,
        ‖η‖ ≤ C * ‖CR.crOperator (fun x => Tp (τ, x.1)) η‖)
    (hlm : ∃ C,
      ∀ η : stripBoundarySpace (fun _ => CR.realSubspace d) (fun _ => CR.realSubspace d) p,
        ‖η‖ ≤ C * ‖CR.crOperator (fun x => Tm (τ, x.1)) η‖) :
    ∃ K : stripBoundarySpace (fun _ => CR.realSubspace d) (fun _ => CR.realSubspace d) p →L[ℝ]
        Lp (Fin d → ℂ) p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))),
      IsCompactOperator K ∧ ∃ C, ∀ η,
        ‖η‖ ≤ C * (‖CR.crOperator (fun x => T (τ, x.1, x.2)) η‖ + ‖K η‖) := by
  obtain ⟨a, ha⟩ := hT.exists_bound
  obtain ⟨hTp, hTm⟩ := hT.continuousOn_limits
  obtain ⟨w, hw, ⟨W, hW⟩, hw0, C, hC⟩ := CR.exists_ends_estimate (p := p)
    (S := fun x => T (τ, x.1, x.2)) (Sp := fun s => Tp (τ, s)) (Sm := fun s => Tm (τ, s))
    (hT.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun x hx => ⟨hτ, hx.1, trivial⟩)
    ⟨a, fun x hx => ha _ ⟨hτ, hx.1, trivial⟩⟩
    (hTp.comp (continuous_const.prodMk continuous_id).continuousOn fun s hs => ⟨hτ, hs⟩)
    (hTm.comp (continuous_const.prodMk continuous_id).continuousOn fun s hs => ⟨hτ, hs⟩)
    (fun ε hε => (hT.uniform hτ hε).1) (fun ε hε => (hT.uniform hτ hε).2)
    (CR.exists_norm_le_dbar_add hp.le hp') hlp hlm
  have hn : ∀ x, ‖w x • ContinuousLinearMap.id ℝ (Fin d → ℂ)‖ ≤ |w x| := fun x => by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le
  refine ⟨_, CR.isCompactOperator_zeroOrder
    (CR.hasEquicontinuousReps hp hp' (fun _ => CR.realSubspace d) fun _ => CR.realSubspace d)
    (hw.smul continuousOn_const) ⟨W, fun x hx => (hn x).trans (hW x hx)⟩ fun ε hε => ?_, C, hC⟩
  obtain ⟨R, hR⟩ := hw0 ε hε
  exact ⟨R, fun x hx h => (hn x).trans (hR x hx h)⟩

/-- For each `τ` the operator has finite dimensional kernel and closed range, when the operators
of the limits are bounded below. -/
theorem semiFredholm_linOperator (hp : 2 < p) (hp' : p ≠ ⊤) (hJ : IsTamedFamily J)
    (hJs : ContDiffOn ℝ ∞ J (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ))
    (hJp : IsTamedFamily fun q => Jp (q.1, q.2.1))
    (hJps : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => Jp (q.1, q.2.1))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ))
    (hJm : IsTamedFamily fun q => Jm (q.1, q.2.1))
    (hJms : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => Jm (q.1, q.2.1))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ))
    (hlim : HasEndLimits J Jp Jm)
    (hdlim : HasEndLimits (fderivWithin ℝ J (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ))
      (fun a => fderivWithin ℝ (fun q => Jp (q.1, q.2.1))
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) (a.1, a.2, 0))
      (fun a => fderivWithin ℝ (fun q => Jm (q.1, q.2.1))
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) (a.1, a.2, 0)))
    (hB : HasEndLimits B Bp Bm) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    (hendp : ∃ C,
      ∀ ξ : stripBoundarySpace (fun _ => CR.realSubspace d) (fun _ => CR.realSubspace d) p,
        ‖ξ‖ ≤ C * ‖linOperator (fun x => Jp (τ, x.1)) (fun x => Bp (τ, x.1)) ξ‖)
    (hendm : ∃ C,
      ∀ ξ : stripBoundarySpace (fun _ => CR.realSubspace d) (fun _ => CR.realSubspace d) p,
        ‖ξ‖ ≤ C * ‖linOperator (fun x => Jm (τ, x.1)) (fun x => Bm (τ, x.1)) ξ‖) :
    FiniteDimensional ℝ
        (linOperator (F₀ := fun _ => CR.realSubspace d) (F₁ := fun _ => CR.realSubspace d) (p := p)
          (fun x => J (τ, x.1, x.2)) (fun x => B (τ, x.1, x.2))).ker ∧
      IsClosed ((linOperator (F₀ := fun _ => CR.realSubspace d) (F₁ := fun _ => CR.realSubspace d)
          (p := p) (fun x => J (τ, x.1, x.2)) (fun x => B (τ, x.1, x.2))).range :
        Set (Lp (Fin d → ℂ) p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))))) := by
  have := completeSpace_stripBoundarySpace hp hp' (fun _ : ℝ => CR.realSubspace d)
    fun _ => CR.realSubspace d
  have hS := hasEndLimits_gaugeTerm hJ hJs hJp hJps hJm hJms hlim hdlim hB
  obtain ⟨e, e', hconj⟩ :=
    exists_conjugation (p := p) hJ hJs hJp hJps hJm hJms hlim hdlim hB hτ
  obtain ⟨hBp, hBm⟩ := hB.continuousOn_limits
  obtain ⟨K, hKc, C, hC⟩ := exists_slice_estimate (p := p) hp hp' hS hτ
    (exists_norm_le_gaugeTerm_static hJp hJps hBp hτ hendp)
    (exists_norm_le_gaugeTerm_static hJm hJms hBm hτ hendm)
  refine semiFredholm_of_norm_le _ (K.comp e.symm.toContinuousLinearMap)
    (hKc.comp_clm e.symm.toContinuousLinearMap)
    (C := ‖e.toContinuousLinearMap‖ * (|C| * (‖e'.symm.toContinuousLinearMap‖ + 1))) fun ξ => ?_
  have h1 : ‖ξ‖ ≤ ‖e.toContinuousLinearMap‖ * ‖e.symm ξ‖ := by
    simpa using e.toContinuousLinearMap.le_opNorm (e.symm ξ)
  refine h1.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((hC _).trans ?_) (ContinuousLinearMap.opNorm_nonneg _)
  rw [mul_assoc]
  refine mul_le_mul (le_abs_self _) ?_ (add_nonneg (norm_nonneg _) (norm_nonneg _)) (abs_nonneg _)
  rw [add_mul, mul_add, one_mul]
  refine add_le_add ((le_trans ?_ (e'.symm.toContinuousLinearMap.le_opNorm _)).trans
    (le_add_of_nonneg_right (by positivity))) (le_add_of_nonneg_left (norm_nonneg _))
  have h := hconj (e.symm ξ)
  rw [e.apply_symm_apply] at h
  simp [h]

/-- The difference of two operators is bounded by the differences of their coefficients. -/
theorem norm_linOperator_sub_le {F₀ F₁ : ℝ → Submodule ℝ (Fin d → ℂ)}
    {K K' A A' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hK : ContinuousOn K (Icc (0 : ℝ) 1 ×ˢ univ)) (hK' : ContinuousOn K' (Icc (0 : ℝ) 1 ×ˢ univ))
    (hA : ContinuousOn A (Icc (0 : ℝ) 1 ×ˢ univ)) (hA' : ContinuousOn A' (Icc (0 : ℝ) 1 ×ˢ univ))
    {C ε : ℝ} (hε : 0 ≤ ε) (hb : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      ‖K x‖ ≤ C ∧ ‖A x‖ ≤ C ∧ ‖K' x‖ ≤ C ∧ ‖A' x‖ ≤ C)
    (hd : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖K x - K' x‖ ≤ ε ∧ ‖A x - A' x‖ ≤ ε) :
    ‖linOperator (F₀ := F₀) (F₁ := F₁) (p := p) K A - linOperator K' A'‖ ≤ 2 * ε := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ξ => ?_
  rw [sub_apply]
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [Lp.coeFn_sub (linOperator K A ξ) (linOperator K' A' ξ),
    linOperator_ae_eq hK hA ⟨C, fun x hx => ⟨(hb x hx).1, (hb x hx).2.1⟩⟩ ξ,
    linOperator_ae_eq hK' hA' ⟨C, fun x hx => (hb x hx).2.2⟩ ξ, CR.ae_mem_strip] with x h₁ h₂ h₃ hx
  rw [h₁, Pi.sub_apply, h₂, h₃]
  have hsplit : ∀ (a : Fin d → ℂ) (b c b' c' : Fin d → ℂ),
      a + b + c - (a + b' + c') = (b - b') + (c - c') := fun a b c b' c' => by abel
  rw [hsplit, ← sub_apply, ← sub_apply, two_mul, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact ((K x - K' x).le_of_opNorm_le (hd x hx).1 _).trans
      (mul_le_mul_of_nonneg_left ((norm_snd_le (CR.jet ξ x).2).trans (norm_snd_le _)) hε)
  · exact ((A x - A' x).le_of_opNorm_le (hd x hx).2 _).trans
      (mul_le_mul_of_nonneg_left (norm_fst_le _) hε)

/-- **The linearised operators are Fredholm.**  Let `J` be a tamed family that starts at `i`, and
`B` continuous, with limits at both ends, those of `J` also for the derivative.  If for each `τ` the
operators of the limits are bounded below, the operator at `τ = 1` is Fredholm when the
Cauchy-Riemann operator at `τ = 0` is, with the same index. -/
theorem isFredholm_index_linOperator_eq (hp : 2 < p) (hp' : p ≠ ⊤) (hJ : IsTamedFamily J)
    (hJs : ContDiffOn ℝ ∞ J (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ))
    (hJp : IsTamedFamily fun q => Jp (q.1, q.2.1))
    (hJps : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => Jp (q.1, q.2.1))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ))
    (hJm : IsTamedFamily fun q => Jm (q.1, q.2.1))
    (hJms : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => Jm (q.1, q.2.1))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ))
    (hlim : HasEndLimits J Jp Jm)
    (hdlim : HasEndLimits (fderivWithin ℝ J (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ))
      (fun a => fderivWithin ℝ (fun q => Jp (q.1, q.2.1))
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) (a.1, a.2, 0))
      (fun a => fderivWithin ℝ (fun q => Jm (q.1, q.2.1))
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) (a.1, a.2, 0)))
    (hB : HasEndLimits B Bp Bm)
    (hendp : ∀ τ ∈ Icc (0 : ℝ) 1, ∃ C,
      ∀ ξ : stripBoundarySpace (fun _ => CR.realSubspace d) (fun _ => CR.realSubspace d) p,
        ‖ξ‖ ≤ C * ‖linOperator (fun x => Jp (τ, x.1)) (fun x => Bp (τ, x.1)) ξ‖)
    (hendm : ∀ τ ∈ Icc (0 : ℝ) 1, ∃ C,
      ∀ ξ : stripBoundarySpace (fun _ => CR.realSubspace d) (fun _ => CR.realSubspace d) p,
        ‖ξ‖ ≤ C * ‖linOperator (fun x => Jm (τ, x.1)) (fun x => Bm (τ, x.1)) ξ‖)
    (h0 : (CR.crOperator (F₀ := fun _ => CR.realSubspace d) (F₁ := fun _ => CR.realSubspace d)
      (p := p) fun x => B (0, x.1, x.2)).IsFredholm) :
    (linOperator (F₀ := fun _ => CR.realSubspace d) (F₁ := fun _ => CR.realSubspace d) (p := p)
        (fun x => J (1, x.1, x.2)) (fun x => B (1, x.1, x.2))).IsFredholm ∧
      (linOperator (F₀ := fun _ => CR.realSubspace d) (F₁ := fun _ => CR.realSubspace d) (p := p)
          (fun x => J (1, x.1, x.2)) (fun x => B (1, x.1, x.2))).toLinearMap.index =
        (CR.crOperator (F₀ := fun _ => CR.realSubspace d) (F₁ := fun _ => CR.realSubspace d)
          (p := p) fun x => B (0, x.1, x.2)).toLinearMap.index := by
  have := completeSpace_stripBoundarySpace hp hp' (fun _ : ℝ => CR.realSubspace d)
    fun _ => CR.realSubspace d
  obtain ⟨a, ha⟩ := hlim.exists_bound
  obtain ⟨b, hb⟩ := hB.exists_bound
  have hsl : ∀ {F : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)},
      ContinuousOn F (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) → ∀ τ ∈ Icc (0 : ℝ) 1,
      ContinuousOn (fun x : ℝ × ℝ => F (τ, x.1, x.2)) (Icc (0 : ℝ) 1 ×ˢ univ) := fun hF τ hτ =>
    hF.comp (continuous_const.prodMk continuous_id).continuousOn fun x hx => ⟨hτ, hx.1, trivial⟩
  set u := fun τ : Icc (0 : ℝ) 1 => linOperator (F₀ := fun _ => CR.realSubspace d)
    (F₁ := fun _ => CR.realSubspace d) (p := p) (fun x => J (τ, x.1, x.2))
    (fun x => B (τ, x.1, x.2)) with hu
  have huc : Continuous u := Metric.continuous_iff.2 fun τ ε hε => by
    obtain ⟨δ, hδ, h₁⟩ := hlim.uniform_slices (show 0 < ε / 3 by positivity)
    obtain ⟨δ', hδ', h₂⟩ := hB.uniform_slices (show 0 < ε / 3 by positivity)
    refine ⟨min δ δ', lt_min hδ hδ', fun τ' hd => ?_⟩
    rw [dist_eq_norm (u τ') (u τ)]
    refine lt_of_le_of_lt (norm_linOperator_sub_le (hsl hlim.continuousOn _ τ'.2)
      (hsl hlim.continuousOn _ τ.2) (hsl hB.continuousOn _ τ'.2) (hsl hB.continuousOn _ τ.2)
      (C := max a b) (ε := ε / 3) (by positivity) (fun x hx => ?_) fun x hx => ?_) (by linarith)
    · exact ⟨(ha _ ⟨τ'.2, hx.1, trivial⟩).trans (le_max_left _ _),
        (hb _ ⟨τ'.2, hx.1, trivial⟩).trans (le_max_right _ _),
        (ha _ ⟨τ.2, hx.1, trivial⟩).trans (le_max_left _ _),
        (hb _ ⟨τ.2, hx.1, trivial⟩).trans (le_max_right _ _)⟩
    · exact ⟨h₁ _ τ'.2 _ τ.2 (hd.trans_le (min_le_left _ _)) x hx,
        h₂ _ τ'.2 _ τ.2 (hd.trans_le (min_le_right _ _)) x hx⟩
  have hu0 : u ⟨0, left_mem_Icc.2 zero_le_one⟩ =
      CR.crOperator (fun x => B (0, x.1, x.2)) :=
    linOperator_eq_crOperator (fun x hx v => hJ.start x.1 hx.1 x.2 v)
      (hsl hB.continuousOn _ (left_mem_Icc.2 zero_le_one))
      ⟨b, fun x hx => hb _ ⟨left_mem_Icc.2 zero_le_one, hx.1, trivial⟩⟩
  have hs : ∀ τ, FiniteDimensional ℝ (u τ).ker ∧ IsClosed ((u τ).range :
      Set (Lp (Fin d → ℂ) p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))))) := fun τ =>
    semiFredholm_linOperator hp hp' hJ hJs hJp hJps hJm hJms hlim hdlim hB τ.2 (hendp _ τ.2)
      (hendm _ τ.2)
  have : PreconnectedSpace (Icc (0 : ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
  obtain ⟨hF, hi⟩ := isFredholm_index_eq_of_preconnected huc hs
    (t₀ := ⟨0, left_mem_Icc.2 zero_le_one⟩) (by rw [hu0]; exact h0)
    ⟨1, right_mem_Icc.2 zero_le_one⟩
  exact ⟨hF, hi.trans (by rw [hu0])⟩

end FloerAnalysis.TR
