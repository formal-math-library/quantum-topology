/-
Changes of time that keep upright points.
-/
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.Retimed

/-!
# Changes of time that keep upright points

The isotopy that carries a cobordism to one with changed times, as in
`Canon.LinkCobordism.exists_retimed`, may be taken to keep in addition every point from which the
lift of the time is upright up to the changed time.  That theorem does not record this, and it is
read-only, so the flow is built here once more.

## Main results

* `FloerLinks.EventValues.exists_retimed_fixing`.
-/

noncomputable section

open Set Filter Function Canon Canon.LinkCobordism
open scoped Topology ContDiff NNReal

namespace FloerLinks.EventValues

/-- Space-time with its times changed by `s` times the displacement `θ`. -/
private def changed (θ : SpaceTime → ℝ) (s : ℝ) (z : SpaceTime) : SpaceTime :=
  (z.1, z.2 + s * θ z)

variable {L₀ L₁ : Canon.Link} (T : Canon.LinkCobordism L₀ L₁)

/-- Let the field `V` be tangent to the cobordism, vanish outside the open slab and advance the
time at unit speed wherever the small displacement `θ` of times takes place. An isotopy of
space-time that keeps all times, and every point where `θ` vanishes, carries the cobordism to the
set of points whose time changed by `θ` lies on it; it also keeps the points from which the field
is upright at all the times between the given and the changed one. -/
theorem exists_retimed_fixing {V : SpaceTime → SpaceTime} (hV : ContDiff ℝ ∞ V)
    (hVc : HasCompactSupport V) (htan : ∀ p ∈ T.carrier, V p ∈ tangentSpan T.carrier p)
    (hend : ∀ p : SpaceTime, p.2 ∉ Ioo (0 : ℝ) 1 → V p = 0) {θ : SpaceTime → ℝ}
    (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ)
    (hunit : ∀ z, θ z ≠ 0 → ∀ s ∈ Icc (0 : ℝ) 1, (V (z.1, z.2 + s * θ z)).2 = 1)
    (hsmall : ∀ z, ∀ s ∈ Icc (0 : ℝ) 1,
      s * fderiv ℝ θ z ((V (z.1, z.2 + s * θ z)).1, 0) < 1) :
    ∃ F : ℝ → SpaceTime ≃ SpaceTime, ContDiff ℝ ∞ (fun q : ℝ × SpaceTime => F q.1 q.2) ∧
      ContDiff ℝ ∞ (fun q : ℝ × SpaceTime => (F q.1).symm q.2) ∧ F 0 = Equiv.refl SpaceTime ∧
      (∀ s z, (F s z).2 = z.2) ∧ (∀ s z, θ z = 0 → F s z = z) ∧
      (∀ s z, (∀ u ∈ Icc (0 : ℝ) 1, (V (z.1, z.2 + u * θ z)).1 = 0) → F s z = z) ∧
      F 1 '' T.carrier = {z | (z.1, z.2 + θ z) ∈ T.carrier} := by
  let S : ℝ → ℝ := Real.smoothTransition
  have hS : ContDiff ℝ ∞ S := Real.smoothTransition.contDiff
  have hSmem : ∀ σ, S σ ∈ Icc (0 : ℝ) 1 := fun σ =>
    ⟨Real.smoothTransition.nonneg σ, Real.smoothTransition.le_one σ⟩
  have hS' : ∀ σ, σ ∉ Icc (0 : ℝ) 1 → deriv S σ = 0 := fun σ hσ => by
    rcases not_and_or.1 hσ with h | h <;> rw [not_le] at h
    · have : S =ᶠ[𝓝 σ] fun _ => (0 : ℝ) := by
        filter_upwards [gt_mem_nhds h] with u hu
        exact Real.smoothTransition.zero_of_nonpos hu.le
      rw [this.deriv_eq, deriv_const]
    · have : S =ᶠ[𝓝 σ] fun _ => (1 : ℝ) := by
        filter_upwards [lt_mem_nhds h] with u hu
        exact Real.smoothTransition.one_of_one_le hu.le
      rw [this.deriv_eq, deriv_const]
  -- the denominator and the speed
  let den : ℝ × SpaceTime → ℝ := fun w =>
    1 - S w.1 * fderiv ℝ θ w.2 ((V (changed θ (S w.1) w.2)).1, 0)
  let k : ℝ × SpaceTime → ℝ := fun w => deriv S w.1 * θ w.2 / den w
  have hchanged : ContDiff ℝ ∞ fun w : ℝ × SpaceTime => changed θ (S w.1) w.2 :=
    contDiff_snd.fst.prodMk
      (contDiff_snd.snd.add ((hS.comp contDiff_fst).mul (hθ.comp contDiff_snd)))
  have hden : ContDiff ℝ ∞ den :=
    contDiff_const.sub ((hS.comp contDiff_fst).mul
      (((hθ.fderiv_right (by simp)).comp contDiff_snd).clm_apply
        ((hV.comp hchanged).fst.prodMk contDiff_const)))
  have hden0 : ∀ w, 0 < den w := fun w => sub_pos.2 (hsmall w.2 _ (hSmem _))
  have hk : ContDiff ℝ ∞ k :=
    ((((contDiff_infty_iff_deriv.1 hS).2).comp contDiff_fst).mul (hθ.comp contDiff_snd)).div hden
      fun w => (hden0 w).ne'
  have hk0 : ∀ w, w.1 ∉ Icc (0 : ℝ) 1 ∨ θ w.2 = 0 → k w = 0 := fun w h => by
    rcases h with h | h
    · simp [k, hS' _ h]
    · simp [k, h]
  -- the field on time and space-time, and its flow
  let X : ℝ × SpaceTime → ℝ × SpaceTime := fun w =>
    (0, (k w • (V (changed θ (S w.1) w.2)).1, 0))
  have hX : ContDiff ℝ ∞ X :=
    contDiff_const.prodMk ((hk.smul (hV.comp hchanged).fst).prodMk contDiff_const)
  have hXc : HasCompactSupport X := HasCompactSupport.intro
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod hθc.isCompact) fun w hw => by
      rw [mem_prod, not_and_or] at hw
      simp [X, hk0 w (hw.imp id image_eq_zero_of_notMem_tsupport)]
  obtain ⟨B, hB⟩ := hXc.exists_bound_of_continuous hX.continuous
  obtain ⟨K, hK⟩ := (hX.of_le (by simp) : ContDiff ℝ 1 X).lipschitzWith_of_hasCompactSupport hXc
    one_ne_zero
  let Z : ℝ × SpaceTime → ℝ × SpaceTime := fun w => ((1 : ℝ), (0 : SpaceTime)) + X w
  have hZ : LipschitzWith K Z := LipschitzWith.of_dist_le_mul fun w w' => by
    simpa [Z, dist_add_left] using hK.dist_le_mul w w'
  have hZs : ContDiff ℝ ∞ Z := contDiff_const.add hX
  obtain ⟨Φ, hΦs, hΦ0, hΦa, hΦ⟩ := exists_smoothFlow hZ
    (L := ⟨‖((1 : ℝ), (0 : SpaceTime))‖ + |B|, by positivity⟩)
    (fun w => (norm_add_le _ _).trans
      (add_le_add le_rfl ((hB w).trans (le_abs_self B)))) hZs
  have h1 : ∀ u w, (Φ u w).1 = w.1 + u := fun u w => by
    have hd : ∀ v, HasDerivAt (fun v => (Φ v w).1 - v) 0 v := fun v =>
      (((ContinuousLinearMap.fst ℝ ℝ SpaceTime).hasFDerivAt.comp_hasDerivAt v (hΦ w v)).sub
        (hasDerivAt_id v)).congr_deriv (by simp [Z, X])
    have := is_const_of_deriv_eq_zero (fun v => (hd v).differentiableAt) (fun v => (hd v).deriv)
      u 0
    simp only [hΦ0, sub_zero] at this
    linarith
  have h2 : ∀ u w, (Φ u w).2.2 = w.2.2 := fun u w => by
    have hd : ∀ v, HasDerivAt (fun v => (Φ v w).2.2) 0 v := fun v =>
      (((ContinuousLinearMap.snd ℝ _ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ SpaceTime)).hasFDerivAt.comp_hasDerivAt v
          (hΦ w v)).congr_deriv (by simp [Z, X])
    simpa [hΦ0] using is_const_of_deriv_eq_zero (fun v => (hd v).differentiableAt)
      (fun v => (hd v).deriv) u 0
  have hfix : ∀ w, (∀ u, X (u, w.2) = 0) → ∀ u, Φ u w = (w.1 + u, w.2) := fun w hw => by
    refine congrFun (integralCurve_unique hZ (δ := fun u => (w.1 + u, w.2)) (hΦ w)
      (fun u => ?_) (t₀ := 0) (by simp [hΦ0]))
    have h : HasDerivAt (fun u => (w.1 + u, w.2)) ((1 : ℝ), (0 : SpaceTime)) u :=
      ((hasDerivAt_id u).const_add w.1).prodMk (hasDerivAt_const u w.2)
    exact h.congr_deriv (by simp [Z, hw (w.1 + u)])
  let F : ℝ → SpaceTime ≃ SpaceTime := fun σ =>
    ⟨fun z => (Φ σ (0, z)).2, fun z => (Φ (-σ) (σ, z)).2, fun z => by
      have : (σ, (Φ σ (0, z)).2) = Φ σ (0, z) := Prod.ext (by simp [h1]) rfl
      simp only [this, ← hΦa, neg_add_cancel, hΦ0], fun z => by
      have : ((0 : ℝ), (Φ (-σ) (σ, z)).2) = Φ (-σ) (σ, z) := Prod.ext (by simp [h1]) rfl
      simp only [this, ← hΦa, add_neg_cancel, hΦ0]⟩
  refine ⟨F, (hΦs.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))).snd,
    (hΦs.comp (contDiff_fst.neg.prodMk (contDiff_fst.prodMk contDiff_snd))).snd,
    Equiv.ext fun z => by simp [F, hΦ0], fun σ z => h2 σ (0, z),
    fun σ z hz => by simp [F, hfix (0, z) fun u => by simp [X, hk0 (u, z) (Or.inr hz)]],
    fun σ z hz => by simp [F, hfix (0, z) fun u => by simp [X, changed, hz _ (hSmem u)]], ?_⟩
  -- the changed point follows the field
  obtain ⟨M, hM⟩ := (hV.of_le (by simp) : ContDiff ℝ 1 V).lipschitzWith_of_hasCompactSupport hVc
    one_ne_zero
  obtain ⟨N, hN⟩ := hVc.exists_bound_of_continuous hV.continuous
  have key : ∀ z, z ∈ T.carrier ↔ ((F 1 z).1, (F 1 z).2 + θ (F 1 z)) ∈ T.carrier := by
    intro z
    obtain ⟨γ, hγ0, hγ⟩ := exists_integralCurve hM
      (L := ⟨|N|, abs_nonneg _⟩) (fun p => (hN p).trans (le_abs_self N)) z
    let w : ℝ → SpaceTime := fun σ => (Φ σ (0, z)).2
    let q : ℝ → SpaceTime := fun σ => changed θ (S σ) (w σ)
    let c : ℝ → ℝ := fun σ => k (σ, w σ)
    have hw : ∀ σ, HasDerivAt w (c σ • (V (q σ)).1, 0) σ := fun σ => by
      have h := (ContinuousLinearMap.snd ℝ ℝ SpaceTime).hasFDerivAt.comp_hasDerivAt σ (hΦ (0, z) σ)
      have he : Φ σ (0, z) = (σ, w σ) := Prod.ext (by simp [h1]) rfl
      exact h.congr_deriv (by simp [Z, X, he, c, q])
    have hwc : Continuous w := continuous_iff_continuousAt.2 fun σ => (hw σ).continuousAt
    have hc : Continuous c := hk.continuous.comp (continuous_id.prodMk hwc)
    have hq : ∀ σ, HasDerivAt q (c σ • V (q σ)) σ := fun σ => by
      have hfst := (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3))
        ℝ).hasFDerivAt.comp_hasDerivAt σ (hw σ)
      have hsnd := (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3))
        ℝ).hasFDerivAt.comp_hasDerivAt σ (hw σ)
      have hθw := ((hθ.differentiable (by simp) (w σ)).hasFDerivAt).comp_hasDerivAt σ (hw σ)
      have hS1 : HasDerivAt S (deriv S σ) σ :=
        (hS.differentiable (by simp) σ).hasDerivAt
      refine (hfst.prodMk (hsnd.add (hS1.mul hθw))).congr_deriv (Prod.ext (by simp) ?_)
      by_cases h : θ (w σ) = 0
      · simp [c, hk0 (σ, w σ) (Or.inr h), h, Prod.mk_zero_zero]
      · have hu : (V (q σ)).2 = 1 := hunit _ h _ (hSmem σ)
        have hsplit : fderiv ℝ θ (w σ) (c σ • (V (q σ)).1, 0) =
            c σ * fderiv ℝ θ (w σ) ((V (q σ)).1, 0) := by
          rw [← smul_eq_mul, ← map_smul, Prod.smul_mk, smul_zero]
        have hc' : c σ * den (σ, w σ) = deriv S σ * θ (w σ) :=
          div_mul_cancel₀ _ (hden0 (σ, w σ)).ne'
        simp only [den] at hc'
        simp only [Prod.smul_snd, ContinuousLinearMap.coe_snd', comp_apply, hsplit,
          smul_eq_mul, hu, zero_add, mul_one]
        linear_combination -hc'
    -- such a curve runs along the integral curve
    have hzero : ∀ σ, σ ∉ Icc (0 : ℝ) 1 → c σ = 0 := fun σ h => hk0 _ (Or.inl h)
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hc.continuousOn (s := Icc (0 : ℝ) 1))
    have hbd : ∀ σ, ‖c σ‖ ≤ |C| := fun σ => by
      by_cases h : σ ∈ Icc (0 : ℝ) 1
      · exact (hC σ h).trans (le_abs_self C)
      · simp [hzero σ h]
    have hq0 : q 0 = z := by simp [q, changed, w, hΦ0, S]
    have heq : q = fun σ => γ (∫ u in (0 : ℝ)..σ, c u) := by
      refine ODE_solution_unique_univ (v := fun σ p => c σ • V p) (s := fun _ => univ)
        (K := |C|.toNNReal * M) (fun σ => ?_) (fun σ => ⟨hq σ, mem_univ _⟩)
        (fun σ => ⟨?_, mem_univ _⟩) (t₀ := 0) (by simp [hq0, hγ0])
      · refine (LipschitzWith.of_dist_le_mul fun p p' => ?_).lipschitzOnWith
        rw [dist_smul₀, NNReal.coe_mul, Real.coe_toNNReal _ (abs_nonneg _), mul_assoc]
        exact mul_le_mul (hbd σ) (hM.dist_le_mul p p') dist_nonneg (abs_nonneg _)
      · exact (hγ _).scomp σ (hc.integral_hasStrictDerivAt 0 σ).hasDerivAt
    have hq1 : q 1 = ((F 1 z).1, (F 1 z).2 + θ (F 1 z)) := by
      simp [q, changed, w, F, S]
    rw [← hq1, heq]
    refine ⟨fun h => T.mem_carrier_of_integralCurve hV hM htan hend hγ (a := 0) (by rwa [hγ0]) _,
      fun h => ?_⟩
    have := T.mem_carrier_of_integralCurve hV hM htan hend hγ h 0
    rwa [hγ0] at this
  ext z
  simp only [mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact (key p).1 hp
  · intro hz
    refine ⟨(F 1).symm z, ?_, Equiv.apply_symm_apply _ _⟩
    rw [key, Equiv.apply_symm_apply]
    exact hz

end FloerLinks.EventValues

end
