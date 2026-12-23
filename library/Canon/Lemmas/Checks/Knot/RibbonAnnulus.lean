/-
Ribbon concordances by closed annuli with any behaviour at the ends.
-/
import Canon.Lemmas.Analysis.SecondDerivative
import Canon.Lemmas.Checks.Knot.ConcordanceOrientedEnds
import Canon.Lemmas.Checks.Knot.RibbonDistance
import Canon.Lemmas.Checks.RibbonConcordance

/-!
# Ribbon concordances without product ends

A ribbon concordance from a knot `K` to a knot `K'` is a smoothly and properly embedded annulus in
`M × [0, 1]` from `K` to `K'` whose height is a Morse function without local maxima inside.
`Knot.IsRibbonConcordanceWith` asks in addition that the annulus is parametrized and a product near
its ends.  This makes no difference: the annulus can be bent to a product within any distance of its
ends (`Checks.AnnulusEnds.exists_bent_annuli`).  Near its ends the height has no critical points, so
the critical points of the bent annulus are the old ones, with their kinds.

## Main results

* `Checks.AnnulusEnds.IsProfile.critical_bentHeight`: the critical points after bending.
* `Checks.AnnulusEnds.IsRibbonAnnulus.exists_isRibbonConcordanceWith` and
  `Checks.AnnulusEnds.exists_isRibbonAnnulus`: the two kinds of ribbon concordances.
* `Checks.AnnulusEnds.ribbonDistance_eq`: Sarkar's ribbon distance in the words of the source.
-/

open Set Filter Topology Knot
open scoped Manifold ContDiff

noncomputable section

namespace Checks.AnnulusEnds

section Height

variable {g : ℝ × ℝ → ℝ} {φ ψ : ℝ → ℝ} {c δ : ℝ} {r : ℝ × ℝ}

/-- The height of a bent annulus, for an annulus of height `g`. -/
def bentHeight (φ ψ : ℝ → ℝ) (c : ℝ) (g : ℝ × ℝ → ℝ) (r : ℝ × ℝ) : ℝ :=
  c * g (r.1, φ r.2) + ψ r.2

namespace IsProfile

/-- The differential of the height of a bent annulus. -/
theorem hasFDerivAt_bentHeight (hp : IsProfile δ φ ψ c) (hg : ContDiffOn ℝ ∞ g strip)
    (r : ℝ × ℝ) : HasFDerivAt (bentHeight φ ψ c g)
      (c • (fderivWithin ℝ g strip (r.1, φ r.2)).comp ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (deriv φ r.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)) +
          deriv ψ r.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) r := by
  have h1 : HasDerivAt φ (deriv φ r.2) r.2 :=
    (hp.contDiff_param.differentiable (by simp) _).hasDerivAt
  have h2 : HasDerivAt ψ (deriv ψ r.2) r.2 :=
    (hp.contDiff_height.differentiable (by simp) _).hasDerivAt
  have h3 : HasFDerivAt (fun z : ℝ × ℝ => ((z.1, φ z.2) : ℝ × ℝ))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (deriv φ r.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)) r :=
    hasFDerivAt_fst.prodMk (h1.comp_hasFDerivAt r hasFDerivAt_snd)
  have h4 : HasFDerivWithinAt g (fderivWithin ℝ g strip (r.1, φ r.2)) strip (r.1, φ r.2) :=
    (hg.differentiableOn (by simp) _ ⟨mem_univ _, hp.mem_Icc _⟩).hasFDerivWithinAt
  exact ((h4.comp_hasFDerivAt r h3 (Eventually.of_forall fun w =>
    (⟨mem_univ _, hp.mem_Icc _⟩ : ((w.1, φ w.2) : ℝ × ℝ) ∈ strip))).const_mul c).add
      (h2.comp_hasFDerivAt r hasFDerivAt_snd)

/-- Where the old annulus rises, the bent one rises too. -/
theorem fderiv_bentHeight_ne_zero (hp : IsProfile δ φ ψ c) (hg : ContDiffOn ℝ ∞ g strip)
    (h : 0 < fderivWithin ℝ g strip (r.1, φ r.2) (0, 1)) :
    fderiv ℝ (bentHeight φ ψ c g) r ≠ 0 := by
  intro h0
  rw [(hp.hasFDerivAt_bentHeight hg r).fderiv] at h0
  have h1 := congrArg (fun A : ℝ × ℝ →L[ℝ] ℝ => A (0, 1)) h0
  have h2 : ((0 : ℝ), deriv φ r.2) = deriv φ r.2 • ((0 : ℝ), (1 : ℝ)) := by simp
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, mul_one, zero_apply] at h1
  rw [h2, map_smul, smul_eq_mul] at h1
  have h3 : 0 ≤ deriv φ r.2 := hp.monotone_param.deriv_nonneg
  have h4 : 0 ≤ deriv ψ r.2 := hp.monotone_height.deriv_nonneg
  rcases hp.deriv_pos r.2 with h5 | h5
  · have := mul_pos hp.pos (mul_pos h5 h)
    linarith
  · have := mul_nonneg hp.pos.le (mul_nonneg h3 h.le)
    linarith

/-- Away from the ends the parameter has positive slope. -/
theorem deriv_param_pos (hp : IsProfile δ φ ψ c) {u : ℝ} (hu : φ u ∈ Ioo δ (1 - δ)) :
    0 < deriv φ u :=
  (hp.deriv_pos u).resolve_right fun h => (hp.of_deriv_pos u h).elim hu.1.not_ge hu.2.not_ge

/-- Away from the ends the parameter is injective. -/
theorem injOn_param (hp : IsProfile δ φ ψ c) : InjOn φ (φ ⁻¹' Ioo δ (1 - δ)) := by
  have key : ∀ u v, φ u ∈ Ioo δ (1 - δ) → φ v ∈ Ioo δ (1 - δ) → φ u = φ v → ¬ u < v :=
    fun u v hu hv h huv => (hp.lt_or_lt u v huv).elim h.not_lt fun h' =>
      (hp.le_or_le u v h').elim hu.1.not_ge hv.2.not_ge
  exact fun u hu v hv h =>
    le_antisymm (not_lt.1 (key v u hv hu h.symm)) (not_lt.1 (key u v hu hv h))

/-- Away from the ends no height is added. -/
theorem eventuallyEq_bentHeight (hp : IsProfile δ φ ψ c) (hr : φ r.2 ∈ Ioo δ (1 - δ)) :
    bentHeight φ ψ c g =ᶠ[𝓝 r] (fun x => c * g x + ψ r.2) ∘ Prod.map id φ := by
  have h1 : ∀ᶠ r' in 𝓝 r, φ r'.2 ∈ Ioo δ (1 - δ) :=
    (hp.contDiff_param.continuous.comp continuous_snd).continuousAt.eventually_mem
      (isOpen_Ioo.mem_nhds hr)
  filter_upwards [h1] with r' hr'
  have h2 : ψ r'.2 = ψ r.2 := by
    refine le_antisymm (not_lt.1 fun h => ?_) (not_lt.1 fun h => ?_)
    · exact (hp.le_or_le _ _ h).elim hr.1.not_ge hr'.2.not_ge
    · exact (hp.le_or_le _ _ h).elim hr'.1.not_ge hr.2.not_ge
  simp only [bentHeight, h2, Function.comp_apply, Prod.map, id]

/-- Away from the ends the old parameters run through a neighbourhood. -/
theorem map_param_nhds (hp : IsProfile δ φ ψ c) (hr : φ r.2 ∈ Ioo δ (1 - δ)) :
    map (Prod.map id φ) (𝓝 r) = 𝓝 (r.1, φ r.2) := by
  have h1 : HasStrictDerivAt φ (deriv φ r.2) r.2 :=
    hp.contDiff_param.contDiffAt.hasStrictDerivAt (by simp)
  rw [nhds_prod_eq, ← prod_map_map_eq', map_id, h1.map_nhds_eq (hp.deriv_param_pos hr).ne',
    ← nhds_prod_eq]

/-- The change of parameters is invertible to first order away from the ends. -/
theorem hasFDerivAt_param (hp : IsProfile δ φ ψ c) (r : ℝ × ℝ) :
    HasFDerivAt (Prod.map id φ) ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (deriv φ r.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)) r :=
  hasFDerivAt_fst.prodMk
    ((hp.contDiff_param.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt r hasFDerivAt_snd)

/-- **Bending keeps the critical points away from the ends**, with their kinds. -/
theorem critical_bentHeight (hp : IsProfile δ φ ψ c) (hδ : 0 ≤ δ) (hg : ContDiffOn ℝ ∞ g strip)
    (hr : φ r.2 ∈ Ioo δ (1 - δ)) :
    (fderiv ℝ (bentHeight φ ψ c g) r = 0 ↔ fderiv ℝ g (r.1, φ r.2) = 0) ∧
      (IsLocalMin (bentHeight φ ψ c g) r ↔ IsLocalMin g (r.1, φ r.2)) ∧
      (IsLocalMax (bentHeight φ ψ c g) r ↔ IsLocalMax g (r.1, φ r.2)) ∧
      (fderiv ℝ g (r.1, φ r.2) = 0 →
        Function.Injective (fderiv ℝ (fderiv ℝ g) (r.1, φ r.2)) →
        Function.Injective (fderiv ℝ (fderiv ℝ (bentHeight φ ψ c g)) r)) := by
  have hE := hp.eventuallyEq_bentHeight (g := g) hr
  have hc := hp.pos
  have hq : strip ∈ 𝓝 ((r.1, φ r.2) : ℝ × ℝ) :=
    prod_mem_nhds univ_mem (Icc_mem_nhds (hδ.trans_lt hr.1) (hr.2.trans_le (by linarith)))
  have hgq : ContDiffAt ℝ ∞ g (r.1, φ r.2) := hg.contDiffAt hq
  have hg2 : ContDiffAt ℝ 2 g (r.1, φ r.2) := hgq.of_le (by norm_cast)
  have hgd : HasFDerivAt g (fderiv ℝ g (r.1, φ r.2)) (r.1, φ r.2) :=
    (hgq.differentiableAt (by simp)).hasFDerivAt
  have hφ := hp.deriv_param_pos hr
  have hk : HasFDerivAt (fun x => c * g x + ψ r.2) (c • fderiv ℝ g (r.1, φ r.2)) (r.1, φ r.2) :=
    (hgd.const_mul c).add_const _
  have hk2 : fderiv ℝ (fderiv ℝ fun x => c * g x + ψ r.2) (r.1, φ r.2) =
      c • fderiv ℝ (fderiv ℝ g) (r.1, φ r.2) := by
    have h1 : (fderiv ℝ fun x => c * g x + ψ r.2) =ᶠ[𝓝 (r.1, φ r.2)] fun x => c • fderiv ℝ g x := by
      filter_upwards [hg2.eventually (by simp)] with x hx
      exact (((hx.differentiableAt (by simp)).hasFDerivAt.const_mul c).add_const _).fderiv
    rw [h1.fderiv_eq]
    exact (((hg2.fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by simp)).hasFDerivAt.const_smul c).fderiv
  set P : ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (deriv φ r.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) with hP
  have hPs : ∀ v : ℝ × ℝ, P (v.1, (deriv φ r.2)⁻¹ * v.2) = v := fun v => by
    refine Prod.ext rfl ?_
    show deriv φ r.2 * ((deriv φ r.2)⁻¹ * v.2) = v.2
    rw [mul_inv_cancel_left₀ hφ.ne']
  have hmin : ∀ x : ℝ × ℝ, c * g (r.1, φ r.2) + ψ r.2 ≤ c * g x + ψ r.2 ↔ g (r.1, φ r.2) ≤ g x :=
    fun x => by rw [add_le_add_iff_right, mul_le_mul_iff_right₀ hc]
  have hmax : ∀ x : ℝ × ℝ, c * g x + ψ r.2 ≤ c * g (r.1, φ r.2) + ψ r.2 ↔ g x ≤ g (r.1, φ r.2) :=
    fun x => by rw [add_le_add_iff_right, mul_le_mul_iff_right₀ hc]
  refine ⟨?_, ?_, ?_, fun h0 hi => ?_⟩
  · rw [hE.fderiv_eq, (hk.comp r (hp.hasFDerivAt_param r)).fderiv]
    refine ⟨fun h => ContinuousLinearMap.ext fun v => ?_,
      fun h => by rw [h, smul_zero, ContinuousLinearMap.zero_comp]⟩
    have h1 := congrArg (fun A : ℝ × ℝ →L[ℝ] ℝ => A (v.1, (deriv φ r.2)⁻¹ * v.2)) h
    simp only [ContinuousLinearMap.comp_apply, smul_apply, zero_apply, smul_eq_mul] at h1
    rw [hPs] at h1
    exact (mul_eq_zero.1 h1).resolve_left hc.ne'
  · rw [hE.isLocalMin_iff, IsLocalMin, IsMinFilter, IsLocalMin, IsMinFilter,
      ← hp.map_param_nhds hr, eventually_map]
    exact eventually_congr (Eventually.of_forall fun x => hmin _)
  · rw [hE.isLocalMax_iff, IsLocalMax, IsMaxFilter, IsLocalMax, IsMaxFilter,
      ← hp.map_param_nhds hr, eventually_map]
    exact eventually_congr (Eventually.of_forall fun x => hmax _)
  · have h1 : ∀ u v, fderiv ℝ (fderiv ℝ (bentHeight φ ψ c g)) r u v =
        c * fderiv ℝ (fderiv ℝ g) (r.1, φ r.2) (P u) (P v) := fun u v => by
      have h2 : ContDiffAt ℝ 2 (Prod.map id φ) r :=
        (contDiff_fst.prodMk (hp.contDiff_param.comp contDiff_snd)).contDiffAt.of_le (by norm_cast)
      rw [hE.fderiv.fderiv_eq, SecondDerivative.fderiv_fderiv_comp h2
        ((contDiffAt_const.mul hg2).add contDiffAt_const) (by
          rw [show Prod.map id φ r = (r.1, φ r.2) from rfl, hk.fderiv, h0, smul_zero]),
        (hp.hasFDerivAt_param r).fderiv, show Prod.map id φ r = (r.1, φ r.2) from rfl, hk2]
      rfl
    refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
    have h3 : fderiv ℝ (fderiv ℝ g) (r.1, φ r.2) (P u) = 0 := ContinuousLinearMap.ext fun v => by
      have h4 := h1 u (v.1, (deriv φ r.2)⁻¹ * v.2)
      rw [hu, hPs, zero_apply] at h4
      exact (mul_eq_zero.1 h4.symm).resolve_left hc.ne'
    have h4 : P u = 0 := hi (h3.trans (map_zero _).symm)
    exact Prod.ext (congrArg Prod.fst h4 :)
      ((mul_eq_zero.1 (congrArg Prod.snd h4 :)).resolve_left hφ.ne')

end IsProfile

/-- A function of the annulus that rises along an edge rises near it. -/
theorem eventually_fderivWithin_pos (hg : ContDiffOn ℝ ∞ g strip)
    (hper : ∀ t u, g (t + 2 * Real.pi, u) = g (t, u)) {e : ℝ} (he : e ∈ Icc (0 : ℝ) 1)
    (h : ∀ t, 0 < fderivWithin ℝ g strip (t, e) (0, 1)) :
    ∀ᶠ u in 𝓝 e, u ∈ Icc (0 : ℝ) 1 → ∀ t, 0 < fderivWithin ℝ g strip (t, u) (0, 1) := by
  have h1 : ∀ᶠ u in 𝓝 e, ∀ t ∈ Icc 0 (2 * Real.pi), u ∈ Icc (0 : ℝ) 1 →
      0 < fderivWithin ℝ g strip (t, u) (0, 1) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually
      (P := fun u t => u ∈ Icc (0 : ℝ) 1 → 0 < fderivWithin ℝ g strip (t, u) (0, 1)) fun t _ => ?_
    have h2 : ContinuousWithinAt (fun z => fderivWithin ℝ g strip z (0, 1)) strip (t, e) :=
      (hg.continuousOn_fderivWithin uniqueDiffOn_strip (by simp) _ ⟨mem_univ _, he⟩).clm_apply
        continuousWithinAt_const
    have h3 := eventually_nhdsWithin_iff.1 (h2.tendsto.eventually (lt_mem_nhds (h t)))
    filter_upwards [(continuous_swap.tendsto (e, t)).eventually h3] with z hz hz1
    exact hz ⟨mem_univ _, hz1⟩
  filter_upwards [h1] with u hu hu1 t
  obtain ⟨k, hk⟩ := IsAnnuli.exists_shift t
  rw [← fderivWithin_strip_add_int hper t u k]
  exact hu _ hk hu1

/-- A function of the annulus that rises along both edges rises within some distance of them. -/
theorem exists_fderivWithin_pos (hg : ContDiffOn ℝ ∞ g strip)
    (hper : ∀ t u, g (t + 2 * Real.pi, u) = g (t, u))
    (h0 : ∀ t, 0 < fderivWithin ℝ g strip (t, 0) (0, 1))
    (h1 : ∀ t, 0 < fderivWithin ℝ g strip (t, 1) (0, 1)) :
    ∃ δ > 0, ∀ t, ∀ u ∈ Icc (0 : ℝ) 1, u ≤ δ ∨ 1 - δ ≤ u →
      0 < fderivWithin ℝ g strip (t, u) (0, 1) := by
  obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1
    (eventually_fderivWithin_pos hg hper (by simp) h0)
  obtain ⟨ε', hε', h3⟩ := Metric.eventually_nhds_iff.1
    (eventually_fderivWithin_pos hg hper (by simp) h1)
  refine ⟨min ε ε' / 2, by positivity, fun t u hu h => ?_⟩
  have h4 := min_le_left ε ε'
  have h5 := min_le_right ε ε'
  have h6 : 0 < min ε ε' := lt_min hε hε'
  rcases h with h | h
  · exact h2 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1]) hu t
  · exact h3 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.2]) hu t

/-- If the height of the annulus is least along its lower edge and has no critical point there, it
rises there. -/
theorem fderivWithin_pos_zero (hg : ContDiffOn ℝ ∞ g strip) {t : ℝ}
    (hmin : ∀ z ∈ strip, g (t, 0) ≤ g z) (hne : fderivWithin ℝ g strip (t, 0) ≠ 0) :
    0 < fderivWithin ℝ g strip (t, 0) (0, 1) := by
  have ht : ((t, 0) : ℝ × ℝ) ∈ strip := ⟨mem_univ _, by simp⟩
  have hd := (hg.differentiableOn (by simp) _ ht).hasFDerivWithinAt
  have hm : IsLocalMinOn g strip (t, 0) := eventually_of_mem self_mem_nhdsWithin hmin
  have hcone : ∀ v : ℝ × ℝ, (t, 0) + v ∈ strip → v ∈ posTangentConeAt strip (t, 0) := fun v hv =>
    mem_posTangentConeAt_of_segment_subset (convex_strip.segment_subset ht hv)
  refine (hm.hasFDerivWithinAt_nonneg hd (hcone _ ⟨mem_univ _, by simp⟩)).lt_of_ne' fun h0 => hne ?_
  have h1 : fderivWithin ℝ g strip (t, 0) (1, 0) = 0 := hm.hasFDerivWithinAt_eq_zero hd
    (hcone _ ⟨mem_univ _, by simp⟩) (hcone _ ⟨mem_univ _, by simp⟩)
  exact ContinuousLinearMap.ext fun v => by
    rw [show v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) by ext <;> simp, map_add,
      map_smul, map_smul, h0, h1, smul_zero, smul_zero, add_zero, zero_apply]

/-- If the height of the annulus is greatest along its upper edge and has no critical point there,
it rises there. -/
theorem fderivWithin_pos_one (hg : ContDiffOn ℝ ∞ g strip) {t : ℝ}
    (hmax : ∀ z ∈ strip, g z ≤ g (t, 1)) (hne : fderivWithin ℝ g strip (t, 1) ≠ 0) :
    0 < fderivWithin ℝ g strip (t, 1) (0, 1) := by
  have ht : ((t, 1) : ℝ × ℝ) ∈ strip := ⟨mem_univ _, by simp⟩
  have hd := (hg.differentiableOn (by simp) _ ht).hasFDerivWithinAt
  have hm : IsLocalMaxOn g strip (t, 1) := eventually_of_mem self_mem_nhdsWithin hmax
  have hcone : ∀ v : ℝ × ℝ, (t, 1) + v ∈ strip → v ∈ posTangentConeAt strip (t, 1) := fun v hv =>
    mem_posTangentConeAt_of_segment_subset (convex_strip.segment_subset ht hv)
  have h2 := hm.hasFDerivWithinAt_nonpos hd (hcone (-(0, 1)) ⟨mem_univ _, by simp⟩)
  rw [map_neg, neg_nonpos] at h2
  refine h2.lt_of_ne' fun h0 => hne ?_
  have h1 : fderivWithin ℝ g strip (t, 1) (1, 0) = 0 := hm.hasFDerivWithinAt_eq_zero hd
    (hcone _ ⟨mem_univ _, by simp⟩) (hcone _ ⟨mem_univ _, by simp⟩)
  exact ContinuousLinearMap.ext fun v => by
    rw [show v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) by ext <;> simp, map_add,
      map_smul, map_smul, h0, h1, smul_zero, smul_zero, add_zero, zero_apply]

/-- Two maps that identify the same points of a set have images of the same size. -/
theorem encard_image_eq_encard_image {α β γ : Type*} {S : Set α} {a : α → β} {b : α → γ}
    (h : ∀ x ∈ S, ∀ y ∈ S, a x = a y ↔ b x = b y) : (a '' S).encard = (b '' S).encard := by
  set T := (fun x => (a x, b x)) '' S with hT
  have h1 : InjOn Prod.fst T := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    exact Prod.ext hxy ((h x hx y hy).1 hxy)
  have h2 : InjOn Prod.snd T := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    exact Prod.ext ((h x hx y hy).2 hxy) hxy
  rw [show a '' S = Prod.fst '' T by rw [hT, image_image],
    show b '' S = Prod.snd '' T by rw [hT, image_image], h1.encard_image, h2.encard_image]

end Height

section Annulus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {K K' : Link I M 1} {f : Circle × unitInterval → M × unitInterval} {b : ℕ}

/-- The height of an annulus of `M × [0, 1]`, in the coordinates of the strip. -/
def height (f : Circle × unitInterval → M × unitInterval) (z : ℝ × ℝ) : ℝ := (f (wind z)).2

/-- The annulus `f` of `M × [0, 1]` is a *ribbon concordance* with `b` saddles from the knot `K` to
the knot `K'`, in the words of the source: it is smoothly and properly embedded, its edges are the
two knots, its height is a Morse function without local maxima inside, and `b` of the critical
points are no local minima. -/
structure IsRibbonAnnulus (K K' : Link I M 1) (f : Circle × unitInterval → M × unitInterval)
    (b : ℕ) : Prop where
  /-- The annulus is smooth up to its edges. -/
  contMDiff : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) ∞ f
  /-- It is immersed. -/
  injective_mfderiv : ∀ p,
    Function.Injective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) f p)
  /-- It has no double points. -/
  injective : Function.Injective f
  /-- Only the edges lie on the boundary. -/
  mem_Ioo : ∀ p, p.2 ∈ Ioo (0 : unitInterval) 1 → (f p).2 ∈ Ioo (0 : unitInterval) 1
  /-- The lower edge is the first knot, with its direction. -/
  lower : ∃ θ : ℝ → ℝ, Continuous θ ∧ StrictMono θ ∧ ∀ t, f (Circle.exp t, 0) = (K 0 (θ t), 0)
  /-- The upper edge is the second knot, with its direction. -/
  upper : ∃ θ : ℝ → ℝ, Continuous θ ∧ StrictMono θ ∧ ∀ t, f (Circle.exp t, 1) = (K' 0 (θ t), 1)
  /-- The critical points of the height lie inside and are non-degenerate. -/
  of_fderivWithin_eq_zero : ∀ z ∈ strip, fderivWithin ℝ (height f) strip z = 0 →
    z.2 ∈ Ioo (0 : ℝ) 1 ∧ Function.Injective (fderiv ℝ (fderiv ℝ (height f)) z)
  /-- No point inside is a local maximum. -/
  not_isLocalMax : ∀ z, z.2 ∈ Ioo (0 : ℝ) 1 → ¬ IsLocalMax (height f) z
  /-- The critical points that are no local minima. -/
  encard_saddles : (wind '' {z | z ∈ strip ∧ fderivWithin ℝ (height f) strip z = 0 ∧
    ¬ IsLocalMin (height f) z}).encard = b

/-- The height of a smooth annulus is smooth up to the edges. -/
theorem contDiffOn_height (hf : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) ∞ f) :
    ContDiffOn ℝ ∞ (height f) strip :=
  ((contMDiff_subtypeVal_Icc.comp (contMDiff_snd.comp hf)).comp_contMDiffOn
    contMDiffOn_wind).contDiffOn

/-- **Ribbon concordances need no product ends.**  A ribbon concordance in the words of the source,
whose edges are the two knots with their parametrizations, can be bent to a ribbon concordance with
product ends and as many saddles. -/
theorem IsRibbonAnnulus.exists_isRibbonConcordanceWith [FiniteDimensional ℝ E] [CompactSpace M]
    (h : IsRibbonAnnulus K K' f b) (h0 : ∀ t, f (Circle.exp t, 0) = (K 0 t, 0))
    (h1 : ∀ t, f (Circle.exp t, 1) = (K' 0 t, 1)) : ∃ F, IsRibbonConcordanceWith K K' F b := by
  have := K.isManifold
  have := K.t2Space
  obtain ⟨m, e, he, hei, he'⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  set g := height f with hgdef
  have hg : ContDiffOn ℝ ∞ g strip := contDiffOn_height h.contMDiff
  have hper : ∀ t u, g (t + 2 * Real.pi, u) = g (t, u) := fun t u => by
    simp only [hgdef, height, wind, Circle.periodic_exp t]
  have hmem : ∀ z, g z ∈ Icc (0 : ℝ) 1 := fun z => (f (wind z)).2.2
  have hg0 : ∀ t, g (t, 0) = 0 := fun t => by simp [hgdef, height, wind_zero, h0]
  have hg1 : ∀ t, g (t, 1) = 1 := fun t => by simp [hgdef, height, wind_one, h1]
  obtain ⟨δ, hδ, hrise⟩ := exists_fderivWithin_pos hg hper
    (fun t => fderivWithin_pos_zero hg (fun z _ => (hg0 t).le.trans (hmem z).1) fun h' =>
      lt_irrefl _ (h.of_fderivWithin_eq_zero _ ⟨mem_univ _, by simp⟩ h').1.1)
    (fun t => fderivWithin_pos_one hg (fun z _ => (hmem z).2.trans (hg1 t).ge) fun h' =>
      lt_irrefl _ (h.of_fderivWithin_eq_zero _ ⟨mem_univ _, by simp⟩ h').1.2)
  obtain ⟨φ, ψ, c, hp, c1, c2, c3, c4, c5, c6, c7⟩ := exists_bent_annuli (f := fun _ : Fin 1 => f)
    (L := K) (L' := K') (fun _ => h.contMDiff) (fun _ => h.injective_mfderiv)
    (fun i j p q hpq => ⟨Subsingleton.elim i j, h.injective hpq⟩) (Fin.forall_fin_one.2 h0)
    (Fin.forall_fin_one.2 h1) he hei.injective he' hδ
  -- critical points of the bent height lie over the middle of the annulus
  have hmid : ∀ r, fderiv ℝ (bentHeight φ ψ c g) r = 0 → φ r.2 ∈ Ioo δ (1 - δ) := fun r hr => by
    by_contra h'
    refine hp.fderiv_bentHeight_ne_zero hg (hrise r.1 (φ r.2) (hp.mem_Icc _) ?_) hr
    rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at h'
    exact h'
  have hwithin : ∀ q : ℝ × ℝ, q.2 ∈ Ioo (0 : ℝ) 1 → fderivWithin ℝ g strip q = fderiv ℝ g q :=
    fun q hq => fderivWithin_of_mem_nhds (prod_mem_nhds univ_mem (Icc_mem_nhds hq.1 hq.2))
  have hIoo : ∀ u, φ u ∈ Ioo δ (1 - δ) → φ u ∈ Ioo (0 : ℝ) 1 := fun u hu =>
    ⟨hδ.trans hu.1, hu.2.trans (by linarith)⟩
  refine ⟨bent φ ψ c f, RibbonConcordance.isRibbonConcordanceWith_iff.2
    ⟨⟨c1 0, c2 0, c3 0, c4 0, c5 0, fun s t u v huv => (c6 0 0 s t u v huv).2, c7 0⟩,
      fun r hr => ?_, fun r hr => ?_, ?_⟩⟩
  · have hr' := hmid r hr
    obtain ⟨k1, -, -, k4⟩ := hp.critical_bentHeight hδ.le hg hr'
    have h2 := k1.1 hr
    exact k4 h2 (h.of_fderivWithin_eq_zero _ ⟨mem_univ _, hp.mem_Icc _⟩
      ((hwithin _ (hIoo _ hr')).trans h2)).2
  · have hr' := hmid r hr.fderiv_eq_zero
    exact h.not_isLocalMax (r.1, φ r.2) (hIoo _ hr')
      ((hp.critical_bentHeight hδ.le hg hr').2.2.1.1 hr)
  -- the saddles of the two heights correspond
  show (bent φ ψ c f '' {r | fderiv ℝ (bentHeight φ ψ c g) r = 0 ∧
    ¬ IsLocalMin (bentHeight φ ψ c g) r}).encard = b
  rw [← h.encard_saddles, encard_image_eq_encard_image (b := fun r : ℝ × ℝ => wind (r.1, φ r.2))]
  · rw [← image_image wind fun r : ℝ × ℝ => (r.1, φ r.2)]
    congr 2
    ext z
    constructor
    · rintro ⟨r, ⟨hr, hr2⟩, rfl⟩
      have hr' := hmid r hr
      obtain ⟨k1, k2, -, -⟩ := hp.critical_bentHeight hδ.le hg hr'
      exact ⟨⟨mem_univ _, hp.mem_Icc _⟩, (hwithin _ (hIoo _ hr')).trans (k1.1 hr),
        fun h' => hr2 (k2.2 h')⟩
    · rintro ⟨hz, hz1, hz2⟩
      have hzI := (h.of_fderivWithin_eq_zero z hz hz1).1
      have hzδ : z.2 ∈ Ioo δ (1 - δ) := by
        by_contra h'
        rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at h'
        have h2 := hrise z.1 z.2 hz.2 h'
        rw [show ((z.1, z.2) : ℝ × ℝ) = z from rfl, hz1, zero_apply] at h2
        exact lt_irrefl _ h2
      obtain ⟨u, -, hu⟩ : z.2 ∈ φ '' Icc (1 / 4) (3 / 4) := by
        refine intermediate_value_Icc (by norm_num) hp.contDiff_param.continuous.continuousOn ?_
        rw [(hp.lower _ le_rfl).1, (hp.upper _ le_rfl).1]
        exact hz.2
      have hq : ((z.1, φ u) : ℝ × ℝ) = z := by rw [hu]
      obtain ⟨k1, k2, -, -⟩ := hp.critical_bentHeight (r := (z.1, u)) hδ.le hg (by rwa [hu])
      refine ⟨(z.1, u), ⟨k1.2 ?_, fun h' => hz2 ?_⟩, hq⟩
      · rw [← hwithin _ (by rwa [hu]), hq, hz1]
      · rw [← hq]
        exact k2.1 h'
  · rintro r ⟨hr, -⟩ r' ⟨hr', -⟩
    constructor
    · intro he
      obtain ⟨-, h2, k, hk⟩ := c6 0 0 r.1 r'.1 r.2 r'.2 he
      refine Prod.ext (Circle.exp_eq_exp.2 ⟨k, by linarith⟩) (by simp only [wind, h2])
    · intro he
      obtain ⟨h2, h3⟩ := Prod.mk.inj he
      have h4 := hp.injOn_param (hmid r hr) (hmid r' hr')
        ((strictMonoOn_projIcc zero_le_one).injOn (hp.mem_Icc _) (hp.mem_Icc _) h3)
      show ((f (wind (r.1, φ r.2))).1, c * ((f (wind (r.1, φ r.2))).2 : ℝ) + ψ r.2) = _
      rw [he, h4]
      rfl

/-- The part of a ribbon concordance between the heights `0` and `1` is a ribbon concordance in the
words of the source. -/
theorem exists_isRibbonAnnulus {F : ℝ × ℝ → M × ℝ} (h : IsRibbonConcordanceWith K K' F b) :
    ∃ f, IsRibbonAnnulus K K' f b := by
  obtain ⟨hc, hnd, hmax, hb⟩ := RibbonConcordance.isRibbonConcordanceWith_iff.1 h
  have hG := RibbonConcordance.isAnnulusHeight hc
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := id hc
  obtain ⟨f, hf, hf', hinj, h0, h1, heq⟩ := exists_annuli_eq (F := fun _ : Fin 1 => F) (L := K)
    (L' := K') (fun _ => c1) (fun _ => c2) (Fin.forall_fin_one.2 c3) (Fin.forall_fin_one.2 c4)
    (fun _ => c5) (fun i j s t u v huv => ⟨Subsingleton.elim i j, c6 s t u v huv⟩) fun _ => c7
  set G : ℝ × ℝ → ℝ := fun q => (F q).2 with hGdef
  have hE : EqOn (height (f 0)) G strip := fun z hz => congrArg Prod.snd (heq 0 z hz)
  have hnhds : ∀ z : ℝ × ℝ, z.2 ∈ Ioo (0 : ℝ) 1 → height (f 0) =ᶠ[𝓝 z] G := fun z hz =>
    hE.eventuallyEq_of_mem (prod_mem_nhds univ_mem (Icc_mem_nhds hz.1 hz.2))
  have hwithin : ∀ z ∈ strip, fderivWithin ℝ (height (f 0)) strip z = fderiv ℝ G z := fun z hz => by
    rw [fderivWithin_congr hE (hE hz), ((hG.contDiff.differentiable (by simp)) z).fderivWithin
      (uniqueDiffOn_strip z hz)]
  refine ⟨f 0, hf 0, hf' 0, fun p q hpq => (hinj 0 0 p q hpq).2, fun p hp => ?_,
    ⟨id, continuous_id, strictMono_id, h0 0⟩, ⟨id, continuous_id, strictMono_id, h1 0⟩,
    fun z hz h2 => ?_, fun z hz h2 => ?_, ?_⟩
  · have h2 : wind (Complex.arg p.1, p.2) = p :=
      Prod.ext (Circle.exp_arg p.1) (projIcc_val zero_le_one p.2)
    have h3 : ((f 0 p).2 : ℝ) = G (Complex.arg p.1, p.2) := by
      rw [← hE (⟨mem_univ _, p.2.2⟩ : ((Complex.arg p.1, p.2) : ℝ × ℝ) ∈ strip), height, h2]
    obtain ⟨h4, h5⟩ := c5 (Complex.arg p.1) p.2 hp.1 hp.2
    exact ⟨show (0 : ℝ) < (f 0 p).2 by rwa [h3], show ((f 0 p).2 : ℝ) < 1 by rwa [h3]⟩
  · rw [hwithin z hz] at h2
    have h3 := hG.snd_mem_Ioo_of_fderiv_eq_zero h2
    exact ⟨h3, by
      rw [(hnhds z h3).fderiv.fderiv_eq]
      exact hnd z h2⟩
  · exact hmax z ((hnhds z hz).isLocalMax_iff.1 h2)
  · have hset : {z | z ∈ strip ∧ fderivWithin ℝ (height (f 0)) strip z = 0 ∧
        ¬ IsLocalMin (height (f 0)) z} = {r | fderiv ℝ G r = 0 ∧ ¬ IsLocalMin G r} := by
      ext z
      constructor
      · rintro ⟨hz, h2, h3⟩
        rw [hwithin z hz] at h2
        exact ⟨h2, fun h4 =>
          h3 ((hnhds z (hG.snd_mem_Ioo_of_fderiv_eq_zero h2)).isLocalMin_iff.2 h4)⟩
      · rintro ⟨h2, h3⟩
        have h4 := hG.snd_mem_Ioo_of_fderiv_eq_zero h2
        have hz : z ∈ strip := ⟨mem_univ _, h4.1.le, h4.2.le⟩
        exact ⟨hz, (hwithin z hz).trans h2, fun h5 => h3 ((hnhds z h4).isLocalMin_iff.1 h5)⟩
    rw [hset, ← hb]
    have hstrip : ∀ r ∈ {r | fderiv ℝ G r = 0 ∧ ¬ IsLocalMin G r}, r ∈ strip := fun r hr =>
      have h4 := hG.snd_mem_Ioo_of_fderiv_eq_zero hr.1
      ⟨mem_univ _, h4.1.le, h4.2.le⟩
    refine encard_image_eq_encard_image fun r hr r' hr' => ⟨fun he => ?_, fun he => ?_⟩
    · rw [← heq 0 r (hstrip r hr), ← heq 0 r' (hstrip r' hr'), he]
    · obtain ⟨h2, k, hk⟩ := c6 r.1 r'.1 r.2 r'.2 he
      exact Prod.ext (Circle.exp_eq_exp.2 ⟨k, by linarith⟩) (by simp only [wind, h2])

end Annulus

/-- **Sarkar's ribbon distance in the words of the source.**  The ribbon distance of two knots of
the 3-sphere is the least `k` for which a finite sequence of knots leads from one to the other such
that any two consecutive ones are joined, in either direction, by a smoothly and properly embedded
annulus with a Morse height without local maxima and with at most `k` saddles. -/
theorem ribbonDistance_eq (K K' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ribbonDistance K K' = sInf (((↑) : ℕ → ℕ∞) '' {k : ℕ | Relation.ReflTransGen
      (fun L L' => ∃ f, ∃ b ∈ Iic k,
        IsRibbonAnnulus L L' f b ∨ IsRibbonAnnulus L' L f b) K K'}) := by
  let R (k : ℕ) (L L' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) : Prop :=
    ∃ F, ∃ b ∈ Iic k, IsRibbonConcordanceWith L L' F b ∨ IsRibbonConcordanceWith L' L F b
  have key : ∀ {L L' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {f}
      {b k : ℕ}, b ∈ Iic k → IsRibbonAnnulus L L' f b →
        Relation.ReflTransGen (R k) L L' ∧ Relation.ReflTransGen (R k) L' L := by
    intro L L' f b k hb h
    obtain ⟨θ, hθ, hθm, h0⟩ := h.lower
    obtain ⟨η, hη, hηm, h1⟩ := h.upper
    obtain ⟨φ, hφ, hφpos, hφper, hφL⟩ := OrientedEnds.exists_reparam L 0 h.contMDiff
      h.injective_mfderiv h.injective hθ hθm h0
    obtain ⟨ψ, hψ, hψpos, hψper, hψL⟩ := OrientedEnds.exists_reparam L' 0 h.contMDiff
      h.injective_mfderiv h.injective hη hηm h1
    obtain ⟨F₀, h₀⟩ := exists_isRibbonConcordanceWith_zero (L.isotopic_reparam (fun _ => φ)
      (fun _ => hφ) (fun _ => hφpos) fun _ => hφper)
    obtain ⟨F₁, h₁⟩ := exists_isRibbonConcordanceWith_zero (L'.isotopic_reparam (fun _ => ψ)
      (fun _ => hψ) (fun _ => hψpos) fun _ => hψper)
    obtain ⟨F, hF⟩ := IsRibbonAnnulus.exists_isRibbonConcordanceWith
      (K := L.reparam (fun _ => φ) (fun _ => hφ) (fun _ => hφpos) fun _ => hφper)
      (K' := L'.reparam (fun _ => ψ) (fun _ => hψ) (fun _ => hψpos) fun _ => hψper)
      { h with
        lower := ⟨id, continuous_id, strictMono_id, hφL⟩
        upper := ⟨id, continuous_id, strictMono_id, hψL⟩ } hφL hψL
    exact ⟨.head ⟨F₀, 0, Nat.zero_le k, .inl h₀⟩ (.head ⟨F, b, hb, .inl hF⟩
      (.single ⟨F₁, 0, Nat.zero_le k, .inr h₁⟩)), .head ⟨F₁, 0, Nat.zero_le k, .inl h₁⟩
        (.head ⟨F, b, hb, .inr hF⟩ (.single ⟨F₀, 0, Nat.zero_le k, .inr h₀⟩))⟩
  rw [ribbonDistance]
  congr 2
  ext k
  constructor <;> intro h
  · induction h with
    | refl => exact .refl
    | tail _ h ih =>
      obtain ⟨F, b, hb, hF | hF⟩ := h
      · exact ih.tail ((exists_isRibbonAnnulus hF).imp fun f hf => ⟨b, hb, .inl hf⟩)
      · exact ih.tail ((exists_isRibbonAnnulus hF).imp fun f hf => ⟨b, hb, .inr hf⟩)
  · induction h with
    | refl => exact .refl
    | tail _ h ih =>
      obtain ⟨f, b, hb, hf | hf⟩ := h
      · exact ih.trans (key hb hf).1
      · exact ih.trans (key hb hf).2

end Checks.AnnulusEnds
