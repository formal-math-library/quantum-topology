/-
Exponential decay at an end of a half strip with two transverse Lagrangian edge conditions.
-/
import Canon.Lemmas.FloerAnalysis.REG.DecayDerivatives
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The action at an end

Let `u` map the half strip `[0, 1] × [R, ∞)` into a finite-dimensional space with the edges in two
transverse linear subspaces, both isotropic for a constant alternating form `ω`, and suppose
`c ‖u_s‖² ≤ ω (u_s, u_t)`, as for a solution of `u_s + J u_t = 0` with `J` tamed by `ω`.  The
action `A(t) = ½ ∫₀¹ ω (u, u_s) ds` has derivative minus the energy density `g(t)`, and
transversality gives `κ |A| ≤ g`.  So a bounded solution has `A ≥ 0`, both decay exponentially,
and so does `u`, with constants that depend only on the bounds on the map.

## Main results

* `FloerAnalysis.hasDerivAt_endAction`: the derivative of the action.
* `FloerAnalysis.exists_norm_le_exp_at_end`: the decay, uniform over all maps with given bounds.
* `FloerAnalysis.le_apply_of_tamed_equation`: the equation gives the taming inequality.
-/

open Set Filter MeasureTheory
open scoped Topology

namespace FloerAnalysis

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The derivative in `s` of a map of the half strip, up to the edges. -/
noncomputable def stripDs (u : ℝ × ℝ → V) (R : ℝ) (p : ℝ × ℝ) : V :=
  fderivWithin ℝ u (halfStrip R) p (1, 0)

/-- The derivative in `t` of a map of the half strip, up to the edges. -/
noncomputable def stripDt (u : ℝ × ℝ → V) (R : ℝ) (p : ℝ × ℝ) : V :=
  fderivWithin ℝ u (halfStrip R) p (0, 1)

/-- The action `½ ∫₀¹ ω (u, ∂u/∂s) ds` of the segment at time `t`. -/
noncomputable def endAction (ω : V →L[ℝ] V →L[ℝ] ℝ) (u : ℝ × ℝ → V) (R t : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..1, ω (u (s, t)) (stripDs u R (s, t))) / 2

/-- The energy density `∫₀¹ ω (∂u/∂s, ∂u/∂t) ds` at time `t`. -/
noncomputable def endDensity (ω : V →L[ℝ] V →L[ℝ] ℝ) (u : ℝ × ℝ → V) (R t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, ω (stripDs u R (s, t)) (stripDt u R (s, t))

/-- A map of a half strip with a derivative of order two up to the edges, bounded together with
the two derivatives, whose edges lie in `L₀` and `L₁` and which satisfies the taming inequality
for `ω` and `c`. -/
structure IsTamedEnd (L₀ L₁ : Submodule ℝ V) (ω : V →L[ℝ] V →L[ℝ] ℝ) (c M : ℝ)
    (u : ℝ × ℝ → V) (R : ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ 2 u (halfStrip R)
  mem_left : ∀ t, R ≤ t → u (0, t) ∈ L₀
  mem_right : ∀ t, R ≤ t → u (1, t) ∈ L₁
  tamed : ∀ p ∈ halfStrip R, c * ‖stripDs u R p‖ ^ 2 ≤ ω (stripDs u R p) (stripDt u R p)
  bound : ∀ p ∈ halfStrip R, ‖u p‖ ≤ M
  bound_deriv : ∀ p ∈ halfStrip R, ‖fderivWithin ℝ u (halfStrip R) p‖ ≤ M
  bound_deriv₂ : ∀ p ∈ halfStrip R,
    ‖fderivWithin ℝ (fderivWithin ℝ u (halfStrip R)) (halfStrip R) p‖ ≤ M

/-- At a time after `R`, the moving point `(s, τ)` stays in the half strip. -/
theorem eventually_mem_halfStrip {R s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : R < t) :
    ∀ᶠ τ in 𝓝 t, (s, τ) ∈ halfStrip R :=
  (eventually_gt_nhds ht).mono fun _ hτ => ⟨hs, hτ.le⟩

/-- The derivative in `t` along a line `s = const` of a map differentiable within the half strip. -/
theorem hasDerivAt_line {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : ℝ × ℝ → G}
    {R s t : ℝ} (hf : DifferentiableOn ℝ f (halfStrip R)) (hs : s ∈ Icc (0 : ℝ) 1) (ht : R < t) :
    HasDerivAt (fun τ => f (s, τ)) (fderivWithin ℝ f (halfStrip R) (s, t) (0, 1)) t :=
  ((hf (s, t) ⟨hs, ht.le⟩).hasFDerivWithinAt).comp_hasDerivAt t
    ((hasDerivAt_const t s).prodMk (hasDerivAt_id' t)) (eventually_mem_halfStrip hs ht)

/-- The derivative in `s` along a segment `t = const`, away from the edges. -/
theorem hasDerivAt_segment {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : ℝ × ℝ → G}
    {R s t : ℝ} (hf : DifferentiableOn ℝ f (halfStrip R)) (hs : s ∈ Ioo (0 : ℝ) 1) (ht : R ≤ t) :
    HasDerivAt (fun σ => f (σ, t)) (fderivWithin ℝ f (halfStrip R) (s, t) (1, 0)) s :=
  ((hf (s, t) ⟨Ioo_subset_Icc_self hs, ht⟩).hasFDerivWithinAt).comp_hasDerivAt s
    ((hasDerivAt_id' s).prodMk (hasDerivAt_const s t))
    (eventually_of_mem (Icc_mem_nhds hs.1 hs.2) fun σ (h : σ ∈ Icc (0 : ℝ) 1) =>
      (show (σ, t) ∈ halfStrip R from ⟨h, ht⟩))

/-- A continuous function on the half strip is continuous along each segment. -/
theorem continuousOn_segment {G : Type*} [TopologicalSpace G] {f : ℝ × ℝ → G} {R t : ℝ}
    (hf : ContinuousOn f (halfStrip R)) (ht : R ≤ t) :
    ContinuousOn (fun s => f (s, t)) (Icc 0 1) :=
  hf.comp (Continuous.continuousOn (by fun_prop)) fun _ hs => ⟨hs, ht⟩

/-- A velocity of a curve in a closed subspace lies in it. -/
theorem mem_of_hasDerivAt {L : Submodule ℝ V} (hL : IsClosed (L : Set V)) {f : ℝ → V} {v : V}
    {t : ℝ} (hf : HasDerivAt f v t) (hmem : ∀ᶠ τ in 𝓝 t, f τ ∈ L) : v ∈ L := by
  refine hL.mem_of_tendsto (hasDerivAt_iff_tendsto_slope.1 hf) ?_
  filter_upwards [hmem.filter_mono nhdsWithin_le_nhds] with τ hτ
  exact L.smul_mem _ (L.sub_mem hτ hmem.self_of_nhds)

/-- The square of the mean is at most the mean of the squares. -/
theorem sq_integral_le_integral_sq {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    (∫ s in (0 : ℝ)..1, f s) ^ 2 ≤ ∫ s in (0 : ℝ)..1, f s ^ 2 := by
  set m := ∫ s in (0 : ℝ)..1, f s
  have h : ContinuousOn f (uIcc 0 1) := by rwa [uIcc_of_le zero_le_one]
  have h0 : 0 ≤ ∫ s in (0 : ℝ)..1, (f s - m) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun s _ => sq_nonneg _
  have h1 : ∫ s in (0 : ℝ)..1, (f s - m) ^ 2 =
      (∫ s in (0 : ℝ)..1, f s ^ 2) - (2 * m) * m + m ^ 2 := by
    have hexp : (fun s => (f s - m) ^ 2) = fun s => (f s ^ 2 - (2 * m) * f s) + m ^ 2 :=
      funext fun s => by ring
    have h2 : IntervalIntegrable (fun s => f s ^ 2) volume 0 1 := (h.pow 2).intervalIntegrable
    have h3 : IntervalIntegrable (fun s => 2 * m * f s) volume 0 1 :=
      (h.intervalIntegrable).const_mul _
    rw [hexp, intervalIntegral.integral_add (h2.sub h3) intervalIntegrable_const,
      intervalIntegral.integral_sub h2 h3, intervalIntegral.integral_const_mul]
    simp [m]
  nlinarith

/-- Two subspaces that meet only in `0` are uniformly transverse. -/
theorem exists_norm_le_norm_sub [FiniteDimensional ℝ V] {L₀ L₁ : Submodule ℝ V}
    (h : Disjoint L₀ L₁) : ∃ K ≥ 0, ∀ a ∈ L₀, ∀ b ∈ L₁, ‖a‖ ≤ K * ‖b - a‖ := by
  let T : L₀ × L₁ →ₗ[ℝ] V := L₁.subtype.comp (LinearMap.snd ℝ L₀ L₁) -
    L₀.subtype.comp (LinearMap.fst ℝ L₀ L₁)
  have hker : LinearMap.ker T = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun x hx => ?_
    have he : (x.2 : V) = x.1 := by simpa [T, sub_eq_zero] using hx
    have h0 : (x.1 : V) = 0 :=
      Submodule.disjoint_def.1 h _ x.1.2 (he ▸ x.2.2)
    ext <;> simp [h0, he]
  obtain ⟨K, _, hK⟩ := T.exists_antilipschitzWith hker
  refine ⟨K, K.coe_nonneg, fun a ha b hb => ?_⟩
  have := ZeroHomClass.bound_of_antilipschitz T hK (⟨a, ha⟩, ⟨b, hb⟩)
  refine le_trans ?_ (this.trans_eq (by simp [T]))
  exact le_max_left _ _

namespace IsTamedEnd

variable {L₀ L₁ : Submodule ℝ V} {ω : V →L[ℝ] V →L[ℝ] ℝ} {c M R : ℝ} {u : ℝ × ℝ → V}

/-- The map is differentiable up to the edges. -/
theorem differentiableOn (h : IsTamedEnd L₀ L₁ ω c M u R) :
    DifferentiableOn ℝ u (halfStrip R) :=
  h.contDiffOn.differentiableOn two_ne_zero

/-- The derivative is differentiable up to the edges. -/
theorem differentiableOn_fderivWithin (h : IsTamedEnd L₀ L₁ ω c M u R) :
    DifferentiableOn ℝ (fderivWithin ℝ u (halfStrip R)) (halfStrip R) :=
  (h.contDiffOn.fderivWithin (uniqueDiffOn_halfStrip R) (m := 1) le_rfl).differentiableOn
    one_ne_zero

/-- The derivative in `s` is continuous up to the edges. -/
theorem continuousOn_stripDs (h : IsTamedEnd L₀ L₁ ω c M u R) :
    ContinuousOn (stripDs u R) (halfStrip R) :=
  h.differentiableOn_fderivWithin.continuousOn.clm_apply continuousOn_const

/-- The derivative in `t` is continuous up to the edges. -/
theorem continuousOn_stripDt (h : IsTamedEnd L₀ L₁ ω c M u R) :
    ContinuousOn (stripDt u R) (halfStrip R) :=
  h.differentiableOn_fderivWithin.continuousOn.clm_apply continuousOn_const

/-- The bound is nonnegative. -/
theorem nonneg (h : IsTamedEnd L₀ L₁ ω c M u R) : 0 ≤ M :=
  (norm_nonneg _).trans (h.bound (0, R) ⟨left_mem_Icc.2 zero_le_one, self_mem_Ici⟩)

/-- The bound on the derivative in `s`. -/
theorem norm_stripDs_le (h : IsTamedEnd L₀ L₁ ω c M u R) {p : ℝ × ℝ} (hp : p ∈ halfStrip R) :
    ‖stripDs u R p‖ ≤ M :=
  ((fderivWithin ℝ u (halfStrip R) p).le_opNorm _).trans
    ((mul_le_mul_of_nonneg_right (h.bound_deriv p hp) (norm_nonneg _)).trans_eq
      (by simp [Prod.norm_def]))

/-- The bound on the derivative in `t`. -/
theorem norm_stripDt_le (h : IsTamedEnd L₀ L₁ ω c M u R) {p : ℝ × ℝ} (hp : p ∈ halfStrip R) :
    ‖stripDt u R p‖ ≤ M :=
  ((fderivWithin ℝ u (halfStrip R) p).le_opNorm _).trans
    ((mul_le_mul_of_nonneg_right (h.bound_deriv p hp) (norm_nonneg _)).trans_eq
      (by simp [Prod.norm_def]))

end IsTamedEnd

variable {L₀ L₁ : Submodule ℝ V} {ω : V →L[ℝ] V →L[ℝ] ℝ} {c M R : ℝ} {u : ℝ × ℝ → V}

/-- The action decreases at the rate of the energy density. -/
theorem hasDerivAt_endAction [FiniteDimensional ℝ V] (h : IsTamedEnd L₀ L₁ ω c M u R)
    (hω : ∀ v w, ω v w = -ω w v) (h₀ : ∀ v ∈ L₀, ∀ w ∈ L₀, ω v w = 0)
    (h₁ : ∀ v ∈ L₁, ∀ w ∈ L₁, ω v w = 0) {t : ℝ} (ht : R < t) :
    HasDerivAt (endAction ω u R) (-endDensity ω u R t) t := by
  set D := fderivWithin ℝ u (halfStrip R)
  set D₂ := fderivWithin ℝ D (halfStrip R)
  set F' : ℝ → ℝ → ℝ := fun τ s => ω (stripDt u R (s, τ)) (stripDs u R (s, τ)) +
    ω (u (s, τ)) (D₂ (s, τ) (0, 1) (1, 0))
  have hcD₂ : ContinuousOn D₂ (halfStrip R) :=
    ((h.contDiffOn.fderivWithin (uniqueDiffOn_halfStrip R) (m := 1) le_rfl).fderivWithin
      (uniqueDiffOn_halfStrip R) (m := 0) le_rfl).continuousOn
  have hcu : ContinuousOn u (halfStrip R) := h.contDiffOn.continuousOn
  have hF : ∀ τ, R ≤ τ → IntervalIntegrable
      (fun s => ω (u (s, τ)) (stripDs u R (s, τ))) volume 0 1 := fun τ hτ =>
    ((continuousOn_segment (ω.continuous.comp_continuousOn hcu) hτ).clm_apply
      (continuousOn_segment h.continuousOn_stripDs hτ)).intervalIntegrable_of_Icc zero_le_one
  have hF'c : ContinuousOn (fun s => F' t s) (Icc 0 1) :=
    ((continuousOn_segment (ω.continuous.comp_continuousOn h.continuousOn_stripDt) ht.le).clm_apply
      (continuousOn_segment h.continuousOn_stripDs ht.le)).add
    ((continuousOn_segment (ω.continuous.comp_continuousOn hcu) ht.le).clm_apply
      (((continuousOn_segment hcD₂ ht.le).clm_apply continuousOn_const).clm_apply
        continuousOn_const))
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := (0 : ℝ)) (b := 1) (F := fun τ s => ω (u (s, τ)) (stripDs u R (s, τ)))
    (F' := F') (bound := fun _ => ‖ω‖ * M * M + ‖ω‖ * M * M) (Ioi_mem_nhds ht)
    ((eventually_gt_nhds ht).mono fun τ hτ =>
      (intervalIntegrable_iff.1 (hF τ hτ.le)).aestronglyMeasurable)
    (hF t ht.le)
    (intervalIntegrable_iff.1 (hF'c.intervalIntegrable_of_Icc zero_le_one)).aestronglyMeasurable
    (Eventually.of_forall fun s hs τ hτ => ?_) intervalIntegrable_const
    (Eventually.of_forall fun s hs τ hτ => ?_)
  rotate_left
  · rw [uIoc_of_le zero_le_one] at hs
    have hp : (s, τ) ∈ halfStrip R := ⟨Ioc_subset_Icc_self hs, mem_Ici.2 (le_of_lt (mem_Ioi.1 hτ))⟩
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (ω.le_opNorm₂ _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left
        (h.norm_stripDt_le hp) (norm_nonneg ω)) (h.norm_stripDs_le hp) (norm_nonneg _)
        (mul_nonneg (norm_nonneg ω) h.nonneg))
    · refine (ω.le_opNorm₂ _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left
        (h.bound _ hp) (norm_nonneg ω)) ?_ (norm_nonneg _)
        (mul_nonneg (norm_nonneg ω) h.nonneg))
      refine ((D₂ (s, τ)).le_opNorm₂ _ _).trans ?_
      simpa [Prod.norm_def] using h.bound_deriv₂ _ hp
  · rw [uIoc_of_le zero_le_one] at hs
    have hs' := Ioc_subset_Icc_self hs
    have h2 : HasDerivAt (fun σ => stripDs u R (s, σ)) (D₂ (s, τ) (0, 1) (1, 0)) τ := by
      simpa [stripDs] using (hasDerivAt_line h.differentiableOn_fderivWithin hs' hτ).clm_apply
        (hasDerivAt_const τ ((1 : ℝ), (0 : ℝ)))
    exact (ω.hasFDerivAt.comp_hasDerivAt τ (hasDerivAt_line h.differentiableOn hs' hτ)).clm_apply
      h2
  -- the part of the derivative that is a total derivative in `s`
  set φ' : ℝ → ℝ := fun s => ω (stripDs u R (s, t)) (stripDt u R (s, t)) +
    ω (u (s, t)) (D₂ (s, t) (0, 1) (1, 0))
  have hg : ContinuousOn (fun s => ω (stripDs u R (s, t)) (stripDt u R (s, t))) (Icc 0 1) :=
    (continuousOn_segment (ω.continuous.comp_continuousOn h.continuousOn_stripDs) ht.le).clm_apply
      (continuousOn_segment h.continuousOn_stripDt ht.le)
  have hφ' : ContinuousOn φ' (Icc 0 1) := hg.add
    ((continuousOn_segment (ω.continuous.comp_continuousOn hcu) ht.le).clm_apply
      (((continuousOn_segment hcD₂ ht.le).clm_apply continuousOn_const).clm_apply
        continuousOn_const))
  have hftc : ∫ s in (0 : ℝ)..1, φ' s =
      ω (u (1, t)) (stripDt u R (1, t)) - ω (u (0, t)) (stripDt u R (0, t)) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f := fun s => ω (u (s, t)) (stripDt u R (s, t))) zero_le_one
      ((continuousOn_segment (ω.continuous.comp_continuousOn hcu) ht.le).clm_apply
        (continuousOn_segment h.continuousOn_stripDt ht.le))
      (fun s hs => ?_) (hφ'.intervalIntegrable_of_Icc zero_le_one)
    have hp : (s, t) ∈ halfStrip R := ⟨Ioo_subset_Icc_self hs, ht.le⟩
    have hint : (s, t) ∈ interior (halfStrip R) :=
      interior_maximal (Set.prod_mono Ioo_subset_Icc_self Ioi_subset_Ici_self)
        (isOpen_Ioo.prod isOpen_Ioi) ⟨hs, ht⟩
    have hsymm := (h.contDiffOn _ hp).isSymmSndFDerivWithinAt
      (minSmoothness_of_isRCLikeNormedField.trans_le le_rfl) (uniqueDiffOn_halfStrip R)
      (subset_closure hint) hp
    have h2 : HasDerivAt (fun σ => stripDt u R (σ, t)) (D₂ (s, t) (1, 0) (0, 1)) s := by
      simpa [stripDt] using (hasDerivAt_segment h.differentiableOn_fderivWithin hs ht.le).clm_apply
        (hasDerivAt_const s ((0 : ℝ), (1 : ℝ)))
    have := (ω.hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_segment h.differentiableOn hs ht.le)).clm_apply h2
    rw [hsymm.eq (1, 0) (0, 1)] at this
    exact this
  have hedge : ∀ s, ∀ L : Submodule ℝ V, s ∈ Icc (0 : ℝ) 1 →
      (∀ τ, R ≤ τ → u (s, τ) ∈ L) → (∀ v ∈ L, ∀ w ∈ L, ω v w = 0) →
      ω (u (s, t)) (stripDt u R (s, t)) = 0 := fun s L hs hL hLω =>
    hLω _ (hL t ht.le) _ (mem_of_hasDerivAt L.closed_of_finiteDimensional
      (hasDerivAt_line h.differentiableOn hs ht)
      ((eventually_gt_nhds ht).mono fun τ hτ => hL τ hτ.le))
  rw [hedge 1 L₁ (right_mem_Icc.2 zero_le_one) h.mem_right h₁,
    hedge 0 L₀ (left_mem_Icc.2 zero_le_one) h.mem_left h₀, sub_zero] at hftc
  have hval : ∫ s in (0 : ℝ)..1, F' t s = -2 * endDensity ω u R t := by
    have : (fun s => F' t s) =
        fun s => φ' s - 2 * ω (stripDs u R (s, t)) (stripDt u R (s, t)) :=
      funext fun s => by simp only [F', φ']; rw [hω (stripDt u R (s, t))]; ring
    rw [this, intervalIntegral.integral_sub (hφ'.intervalIntegrable_of_Icc zero_le_one)
      ((hg.intervalIntegrable_of_Icc zero_le_one).const_mul 2), hftc,
      intervalIntegral.integral_const_mul, endDensity]
    ring
  have := key.2.div_const 2
  rw [hval] at this
  refine this.congr_deriv ?_
  ring

/-- The sup of the map on a segment is at most a constant times the `L¹` norm of its velocity. -/
theorem norm_le_integral_norm_stripDs [FiniteDimensional ℝ V] (h : IsTamedEnd L₀ L₁ ω c M u R)
    {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ a ∈ L₀, ∀ b ∈ L₁, ‖a‖ ≤ K * ‖b - a‖) {p : ℝ × ℝ}
    (hp : p ∈ halfStrip R) :
    ‖u p‖ ≤ (K + 1) * ∫ s in (0 : ℝ)..1, ‖stripDs u R (s, p.2)‖ := by
  have := FiniteDimensional.complete ℝ V
  set m := ∫ s in (0 : ℝ)..1, ‖stripDs u R (s, p.2)‖
  have hc := continuousOn_segment h.continuousOn_stripDs hp.2
  have hn : IntervalIntegrable (fun σ => ‖stripDs u R (σ, p.2)‖) volume 0 1 :=
    hc.norm.intervalIntegrable_of_Icc zero_le_one
  have hftc : ∀ s ∈ Icc (0 : ℝ) 1, ‖u (s, p.2) - u (0, p.2)‖ ≤ m := by
    intro s hs
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun σ => u (σ, p.2)) hs.1
      ((continuousOn_segment h.contDiffOn.continuousOn hp.2).mono (Icc_subset_Icc le_rfl hs.2))
      (fun σ hσ => hasDerivAt_segment h.differentiableOn ⟨hσ.1, hσ.2.trans_le hs.2⟩ hp.2)
      ((hc.mono (Icc_subset_Icc le_rfl hs.2)).intervalIntegrable_of_Icc hs.1)]
    exact (intervalIntegral.norm_integral_le_integral_norm hs.1).trans
      (intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
        (Eventually.of_forall fun σ => norm_nonneg _) hn)
  have h0 : ‖u (0, p.2)‖ ≤ K * m := (hK _ (h.mem_left _ hp.2) _ (h.mem_right _ hp.2)).trans
    (mul_le_mul_of_nonneg_left (hftc 1 (right_mem_Icc.2 zero_le_one)) hK0)
  calc ‖u p‖ = ‖u (0, p.2) + (u (p.1, p.2) - u (0, p.2))‖ := by rw [add_sub_cancel]
    _ ≤ ‖u (0, p.2)‖ + ‖u (p.1, p.2) - u (0, p.2)‖ := norm_add_le _ _
    _ ≤ (K + 1) * m := by linarith [hftc p.1 hp.1]

/-- The square of that `L¹` norm is at most the energy density divided by the taming constant. -/
theorem sq_integral_norm_stripDs_le (h : IsTamedEnd L₀ L₁ ω c M u R) (hc : 0 < c) {t : ℝ}
    (ht : R ≤ t) :
    (∫ s in (0 : ℝ)..1, ‖stripDs u R (s, t)‖) ^ 2 ≤ endDensity ω u R t / c := by
  have hcs := (continuousOn_segment h.continuousOn_stripDs ht).norm
  refine (sq_integral_le_integral_sq hcs).trans ((le_div_iff₀ hc).2 ?_)
  rw [mul_comm, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on zero_le_one
    (((hcs.pow 2).intervalIntegrable_of_Icc zero_le_one).const_mul c)
    (((continuousOn_segment (ω.continuous.comp_continuousOn h.continuousOn_stripDs) ht).clm_apply
      (continuousOn_segment h.continuousOn_stripDt ht)).intervalIntegrable_of_Icc zero_le_one)
    fun s hs => h.tamed (s, t) ⟨hs, ht⟩

/-- The action is at most a constant times the energy density. -/
theorem abs_endAction_le [FiniteDimensional ℝ V] (h : IsTamedEnd L₀ L₁ ω c M u R) (hc : 0 < c)
    {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ a ∈ L₀, ∀ b ∈ L₁, ‖a‖ ≤ K * ‖b - a‖) {t : ℝ} (ht : R ≤ t) :
    |endAction ω u R t| ≤ ‖ω‖ * (K + 1) / (2 * c) * endDensity ω u R t := by
  set m := ∫ s in (0 : ℝ)..1, ‖stripDs u R (s, t)‖
  have hcs := (continuousOn_segment h.continuousOn_stripDs ht).norm
  have h1 : ‖∫ s in (0 : ℝ)..1, ω (u (s, t)) (stripDs u R (s, t))‖ ≤ ‖ω‖ * ((K + 1) * m) * m := by
    calc ‖∫ s in (0 : ℝ)..1, ω (u (s, t)) (stripDs u R (s, t))‖
        ≤ ∫ s in (0 : ℝ)..1, ‖ω‖ * ((K + 1) * m) * ‖stripDs u R (s, t)‖ :=
          intervalIntegral.norm_integral_le_of_norm_le zero_le_one
            (Eventually.of_forall fun s hs => (ω.le_opNorm₂ _ _).trans
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                (norm_le_integral_norm_stripDs h hK0 hK (p := (s, t))
                  ⟨Ioc_subset_Icc_self hs, ht⟩) (norm_nonneg ω)) (norm_nonneg _)))
            ((hcs.intervalIntegrable_of_Icc zero_le_one).const_mul _)
      _ = ‖ω‖ * ((K + 1) * m) * m := by rw [intervalIntegral.integral_const_mul]
  have h2 := sq_integral_norm_stripDs_le h hc ht
  rw [endAction, abs_div, abs_two, ← Real.norm_eq_abs]
  calc ‖∫ s in (0 : ℝ)..1, ω (u (s, t)) (stripDs u R (s, t))‖ / 2
      ≤ ‖ω‖ * (K + 1) * m ^ 2 / 2 := by rw [sq]; linarith
    _ ≤ ‖ω‖ * (K + 1) * (endDensity ω u R t / c) / 2 := by
        have := mul_le_mul_of_nonneg_left h2 (mul_nonneg (norm_nonneg ω) (by linarith : 0 ≤ K + 1))
        linarith
    _ = ‖ω‖ * (K + 1) / (2 * c) * endDensity ω u R t := by ring

/-- A bound on the action that does not use the edges. -/
theorem abs_endAction_le_bound (h : IsTamedEnd L₀ L₁ ω c M u R) {t : ℝ} (ht : R ≤ t) :
    |endAction ω u R t| ≤ ‖ω‖ * M * M := by
  have h0 : 0 ≤ ‖ω‖ * M * M := mul_nonneg (mul_nonneg (norm_nonneg ω) h.nonneg) h.nonneg
  have h1 : ‖∫ s in (0 : ℝ)..1, ω (u (s, t)) (stripDs u R (s, t))‖ ≤
      ‖ω‖ * M * M * |(1 : ℝ) - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
    rw [uIoc_of_le zero_le_one] at hs
    exact (ω.le_opNorm₂ _ _).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (h.bound (s, t) ⟨Ioc_subset_Icc_self hs, ht⟩) (norm_nonneg ω))
      (h.norm_stripDs_le ⟨Ioc_subset_Icc_self hs, ht⟩) (norm_nonneg _)
      (mul_nonneg (norm_nonneg ω) h.nonneg))
  rw [endAction, abs_div, abs_two, ← Real.norm_eq_abs]
  norm_num at h1
  rw [← Real.norm_eq_abs] at *
  linarith

/-- The energy density moves at a bounded speed. -/
theorem abs_endDensity_sub_le (h : IsTamedEnd L₀ L₁ ω c M u R) {t t' : ℝ} (ht : R ≤ t)
    (ht' : R ≤ t') :
    |endDensity ω u R t - endDensity ω u R t'| ≤ 2 * ‖ω‖ * M * M * |t - t'| := by
  have hint : ∀ τ, R ≤ τ → IntervalIntegrable
      (fun s => ω (stripDs u R (s, τ)) (stripDt u R (s, τ))) volume 0 1 := fun τ hτ =>
    ((continuousOn_segment (ω.continuous.comp_continuousOn h.continuousOn_stripDs) hτ).clm_apply
      (continuousOn_segment h.continuousOn_stripDt hτ)).intervalIntegrable_of_Icc zero_le_one
  rw [endDensity, endDensity, ← intervalIntegral.integral_sub (hint t ht) (hint t' ht'),
    ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := 2 * ‖ω‖ * M * M * |t - t'|) fun s hs => ?_).trans_eq (by simp)
  rw [uIoc_of_le zero_le_one] at hs
  have hs' := Ioc_subset_Icc_self hs
  have hp : (s, t) ∈ halfStrip R := ⟨hs', ht⟩
  have hp' : (s, t') ∈ halfStrip R := ⟨hs', ht'⟩
  have hD := (convex_halfStrip R).norm_image_sub_le_of_norm_fderivWithin_le
    h.differentiableOn_fderivWithin h.bound_deriv₂ hp' hp
  have hd : ‖(s, t) - (s, t')‖ = |t - t'| := by simp [Prod.norm_def]
  rw [hd] at hD
  have hdiff : ∀ v : ℝ × ℝ, ‖v‖ = 1 → ‖fderivWithin ℝ u (halfStrip R) (s, t) v -
      fderivWithin ℝ u (halfStrip R) (s, t') v‖ ≤ M * |t - t'| := fun v hv =>
    ((fderivWithin ℝ u (halfStrip R) (s, t) - fderivWithin ℝ u (halfStrip R) (s, t')).le_opNorm
      v).trans (by rw [hv, mul_one]; exact hD)
  have hs₁ : ‖stripDs u R (s, t) - stripDs u R (s, t')‖ ≤ M * |t - t'| :=
    hdiff _ (by simp [Prod.norm_def])
  have ht₁ : ‖stripDt u R (s, t) - stripDt u R (s, t')‖ ≤ M * |t - t'| :=
    hdiff _ (by simp [Prod.norm_def])
  have hM := h.nonneg
  calc ‖ω (stripDs u R (s, t)) (stripDt u R (s, t)) -
        ω (stripDs u R (s, t')) (stripDt u R (s, t'))‖
      = ‖ω (stripDs u R (s, t) - stripDs u R (s, t')) (stripDt u R (s, t)) +
          ω (stripDs u R (s, t')) (stripDt u R (s, t) - stripDt u R (s, t'))‖ := by
        congr 1; simp only [map_sub, sub_apply]; abel
    _ ≤ ‖ω‖ * (M * |t - t'|) * M + ‖ω‖ * M * (M * |t - t'|) :=
        (norm_add_le _ _).trans (add_le_add
          ((ω.le_opNorm₂ _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left hs₁ (norm_nonneg ω))
            (h.norm_stripDt_le hp) (norm_nonneg _) (by positivity)))
          ((ω.le_opNorm₂ _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left
            (h.norm_stripDs_le hp') (norm_nonneg ω)) ht₁ (norm_nonneg _) (by positivity))))
    _ = 2 * ‖ω‖ * M * M * |t - t'| := by ring

/-- The energy density is bounded. -/
theorem endDensity_le_bound (h : IsTamedEnd L₀ L₁ ω c M u R) {t : ℝ} (ht : R ≤ t) :
    endDensity ω u R t ≤ ‖ω‖ * M * M := by
  refine (le_abs_self _).trans ?_
  rw [endDensity, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖ω‖ * M * M)
    fun s hs => ?_).trans_eq (by simp)
  rw [uIoc_of_le zero_le_one] at hs
  exact (ω.le_opNorm₂ _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left
    (h.norm_stripDs_le ⟨Ioc_subset_Icc_self hs, ht⟩) (norm_nonneg ω))
    (h.norm_stripDt_le ⟨Ioc_subset_Icc_self hs, ht⟩) (norm_nonneg _)
    (mul_nonneg (norm_nonneg ω) h.nonneg))

/-- A bounded function with derivative `-g`, where `κ |A| ≤ g`, is nonnegative and decays at the
rate `κ`. -/
theorem nonneg_and_le_exp_of_deriv {A g : ℝ → ℝ} {R κ B : ℝ} (hκ : 0 < κ)
    (hA : ∀ t, R < t → HasDerivAt A (-g t) t) (hg : ∀ t, R < t → κ * |A t| ≤ g t)
    (hB : ∀ t, R < t → |A t| ≤ B) :
    (∀ t, R < t → 0 ≤ A t) ∧
      ∀ T t, R < T → T ≤ t → A t ≤ A T * Real.exp (-κ * (t - T)) := by
  have hanti : ∀ k : ℝ, |k| = κ → AntitoneOn (fun t => A t * Real.exp (k * t)) (Ioi R) := by
    intro k hk
    have hd : ∀ t ∈ Ioi R, HasDerivAt (fun t => A t * Real.exp (k * t))
        (-g t * Real.exp (k * t) + A t * (Real.exp (k * t) * (k * 1))) t := fun t ht =>
      (hA t ht).mul (((hasDerivAt_id' t).const_mul k).exp)
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi R)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt) fun t ht => ?_
    have h1 : k * A t ≤ g t := (le_abs_self _).trans (by
      rw [abs_mul, hk]; exact hg t (interior_subset ht))
    nlinarith [Real.exp_pos (k * t)]
  have hmove : ∀ k : ℝ, |k| = κ → ∀ T t, R < T → T ≤ t →
      A t ≤ A T * Real.exp (-k * (t - T)) := by
    intro k hk T t hT htT
    have h : A t * Real.exp (k * t) ≤ A T * Real.exp (k * T) :=
      hanti k hk hT (hT.trans_le htT) htT
    rw [show -k * (t - T) = k * T - k * t by ring, Real.exp_sub, ← mul_div_assoc,
      le_div_iff₀ (Real.exp_pos _)]
    exact h
  refine ⟨fun t ht => ?_, hmove κ (abs_of_pos hκ)⟩
  by_contra hneg
  push Not at hneg
  set x := (B + 1) / -A t
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB t ht)
  have hx0 : 0 ≤ x := div_nonneg (by linarith) (by linarith)
  have hx : x * -A t = B + 1 := div_mul_cancel₀ _ (by linarith)
  have hle : t ≤ t + x / κ := le_add_of_nonneg_right (div_nonneg hx0 hκ.le)
  have h := hmove (-κ) (by rw [abs_neg, abs_of_pos hκ]) t (t + x / κ) ht hle
  rw [show - -κ * (t + x / κ - t) = x by field_simp; ring] at h
  have h1 := mul_le_mul_of_nonpos_left (Real.add_one_le_exp x) hneg.le
  have h2 := hB (t + x / κ) (ht.trans_le hle)
  have := neg_abs_le (A (t + x / κ))
  nlinarith

/-- Exponential decay at an end: a rate and a constant serve every map with the given bounds on
every half strip. -/
theorem exists_norm_le_exp_at_end [FiniteDimensional ℝ V] (L₀ L₁ : Submodule ℝ V)
    (hd : Disjoint L₀ L₁) (ω : V →L[ℝ] V →L[ℝ] ℝ) (hω : ∀ v w, ω v w = -ω w v)
    (h₀ : ∀ v ∈ L₀, ∀ w ∈ L₀, ω v w = 0) (h₁ : ∀ v ∈ L₁, ∀ w ∈ L₁, ω v w = 0)
    {c : ℝ} (hc : 0 < c) (M : ℝ) :
    ∃ δ > 0, ∃ C : ℝ, ∀ (u : ℝ × ℝ → V) (R : ℝ), IsTamedEnd L₀ L₁ ω c M u R →
      ∀ p ∈ halfStrip R, ‖u p‖ ≤ C * Real.exp (-δ * (p.2 - R)) := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_le_norm_sub hd
  set κ : ℝ := 1 / (‖ω‖ * (K + 1) / (2 * c) + 1) with hκdef
  have hκ : 0 < κ := by positivity
  set L : ℝ := 2 * ‖ω‖ * |M| * |M| + ‖ω‖ * |M| * |M| + 1
  set B : ℝ := ‖ω‖ * |M| * |M|
  set D : ℝ := (K + 1) ^ 4 / c ^ 2 * (4 * L * B) * Real.exp (2 * κ)
  refine ⟨κ / 4, by positivity, |M| * Real.exp (κ / 4 * 2) + D + 1, fun u R h p hp => ?_⟩
  have hM : |M| = M := abs_of_nonneg h.nonneg
  have hD : 0 ≤ D := by positivity
  have hexp := Real.exp_pos (-(κ / 4) * (p.2 - R))
  rcases lt_or_ge p.2 (R + 2) with hlt | hge
  · have h1 : 1 ≤ Real.exp (κ / 4 * 2) * Real.exp (-(κ / 4) * (p.2 - R)) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
    calc ‖u p‖ ≤ |M| * 1 := by rw [mul_one, hM]; exact h.bound p hp
      _ ≤ |M| * (Real.exp (κ / 4 * 2) * Real.exp (-(κ / 4) * (p.2 - R))) :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg M)
      _ ≤ _ := by nlinarith
  set t := p.2
  set g := endDensity ω u R with hgdef
  have hgnn : ∀ τ, R ≤ τ → 0 ≤ g τ := fun τ hτ =>
    intervalIntegral.integral_nonneg zero_le_one fun s hs =>
      le_trans (by positivity) (h.tamed (s, τ) ⟨hs, hτ⟩)
  obtain ⟨hA0, hAdec⟩ := nonneg_and_le_exp_of_deriv (A := endAction ω u R) (g := g) (B := B) hκ
    (fun τ hτ => hasDerivAt_endAction h hω h₀ h₁ hτ)
    (fun τ hτ => by
      have h1 := abs_endAction_le h hc hK0 hK hτ.le
      rw [hκdef, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
      nlinarith [hgnn τ hτ.le])
    (fun τ hτ => by simpa [B, hM] using abs_endAction_le_bound h hτ.le)
  have hanti : ∀ a b, R < a → a ≤ b → endAction ω u R b ≤ endAction ω u R a := by
    intro a b ha hab
    refine (hAdec a b ha hab).trans (mul_le_of_le_one_right (hA0 a ha) ?_)
    exact Real.exp_le_one_iff.2 (by nlinarith)
  -- the density is controlled by the drop of the action on a short interval before `t`
  have hg2 : g t ^ 2 ≤ 4 * L * endAction ω u R (t - 1) := by
    have hLpos : 0 < L := by positivity
    have hgt := hgnn t (by linarith)
    have hgb : g t ≤ L := by
      have h1 : g t ≤ ‖ω‖ * M * M := endDensity_le_bound h (by linarith)
      have h2 : 0 ≤ 2 * ‖ω‖ * M * M := by have := h.nonneg; positivity
      simp only [L, hM]; linarith
    rcases hgt.eq_or_lt with h0 | hpos
    · rw [← h0, zero_pow two_ne_zero]
      exact mul_nonneg (by positivity) (hA0 (t - 1) (by linarith))
    set η := g t / (2 * L)
    have hη : 0 < η := by positivity
    have hη1 : η ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (endAction ω u R) (fun τ => -g τ)
      (by linarith : t - η < t)
      (fun τ hτ => (hasDerivAt_endAction h hω h₀ h₁
        (by linarith [hτ.1] : R < τ)).continuousAt.continuousWithinAt)
      (fun τ hτ => hasDerivAt_endAction h hω h₀ h₁ (by linarith [hτ.1]))
    have hlip : g t - g ξ ≤ L * η := by
      refine (le_abs_self _).trans ((abs_endDensity_sub_le h (by linarith) (by linarith [hξ.1])).trans ?_)
      rw [abs_of_nonneg (by linarith [hξ.2] : 0 ≤ t - ξ)]
      have h2 : 2 * ‖ω‖ * M * M ≤ L := by
        have h3 : 0 ≤ ‖ω‖ * M * M := by have := h.nonneg; positivity
        simp only [L, hM]; linarith
      exact mul_le_mul h2 (by linarith [hξ.1]) (by linarith [hξ.2]) hLpos.le
    have hLη : L * η = g t / 2 := by simp only [η]; field_simp
    have hslope' : g ξ * η = endAction ω u R (t - η) - endAction ω u R t := by
      rw [sub_sub_cancel, eq_div_iff hη.ne'] at hslope
      linarith
    have hAt := hA0 t (by linarith)
    have hA1 := hanti (t - 1) (t - η) (by linarith) (by linarith)
    have h4 : g t / 2 * η ≤ endAction ω u R (t - 1) := by nlinarith
    calc g t ^ 2 = 4 * L * (g t / 2 * η) := by simp only [η]; field_simp; ring
      _ ≤ 4 * L * endAction ω u R (t - 1) := mul_le_mul_of_nonneg_left h4 (by positivity)
  have hA1 : endAction ω u R (t - 1) ≤ B * (Real.exp (2 * κ) * Real.exp (-κ * (t - R))) := by
    refine (hAdec (R + 1) (t - 1) (by linarith) (by linarith)).trans ?_
    rw [← Real.exp_add, show -κ * (t - 1 - (R + 1)) = 2 * κ + -κ * (t - R) by ring]
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans
      (by simpa [B, hM] using abs_endAction_le_bound h (t := R + 1) (by linarith)))
      (Real.exp_pos _).le
  set m := ∫ s in (0 : ℝ)..1, ‖stripDs u R (s, t)‖
  have hm0 : 0 ≤ m := intervalIntegral.integral_nonneg zero_le_one fun s _ => norm_nonneg _
  have hm : m ^ 2 ≤ g t / c := sq_integral_norm_stripDs_le h hc hp.2
  have hu : ‖u p‖ ≤ (K + 1) * m := norm_le_integral_norm_stripDs h hK0 hK hp
  have h4 : ‖u p‖ ^ 4 ≤ D * Real.exp (-κ * (t - R)) := by
    calc ‖u p‖ ^ 4 ≤ ((K + 1) * m) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hu 4
      _ = (K + 1) ^ 4 * (m ^ 2) ^ 2 := by ring
      _ ≤ (K + 1) ^ 4 * (g t / c) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg m) hm 2) (by positivity)
      _ = (K + 1) ^ 4 / c ^ 2 * g t ^ 2 := by ring
      _ ≤ (K + 1) ^ 4 / c ^ 2 * (4 * L * (B * (Real.exp (2 * κ) * Real.exp (-κ * (t - R))))) :=
          mul_le_mul_of_nonneg_left (hg2.trans (mul_le_mul_of_nonneg_left hA1 (by positivity)))
            (by positivity)
      _ = D * Real.exp (-κ * (t - R)) := by simp only [D]; ring
  have h5 : ‖u p‖ ≤ (D + 1) * Real.exp (-(κ / 4) * (t - R)) := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) four_ne_zero).1 (h4.trans ?_)
    rw [mul_pow, ← Real.exp_nat_mul,
      show ((4 : ℕ) : ℝ) * (-(κ / 4) * (t - R)) = -κ * (t - R) by push_cast; ring]
    exact mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_right zero_le_one).trans (le_self_pow₀ (by linarith) four_ne_zero))
      (Real.exp_pos _).le
  refine h5.trans (mul_le_mul_of_nonneg_right ?_ hexp.le)
  have : 0 ≤ |M| * Real.exp (κ / 4 * 2) := by positivity
  linarith

/-- For a solution of `u_s + J u_t = 0` with `J² = -1` and `ω` taming `J`, the taming inequality
of `IsTamedEnd` holds. -/
theorem le_apply_of_tamed_equation {J : V →L[ℝ] V} {v w : V} (hJ : ∀ x, J (J x) = -x)
    (heq : v + J w = 0) (htame : c * ‖v‖ ^ 2 ≤ ω v (J v)) : c * ‖v‖ ^ 2 ≤ ω v w := by
  have hw : J v = w := by rw [eq_neg_of_add_eq_zero_left heq, map_neg, hJ, neg_neg]
  rwa [hw] at htame

end FloerAnalysis
