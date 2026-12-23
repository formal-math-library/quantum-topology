/-
Two windows with the same axis put in the same tube.
-/
import Canon.Lemmas.BarNatan.EmbeddedLocal.FourTubeWindow
import Canon.Lemmas.BarNatan.EmbeddedLocal.Implants
import Canon.Lemmas.BarNatan.EmbeddedLocal.LinePart
import Canon.Lemmas.BarNatan.EmbeddedLocal.ThinWindow

/-!
# Tubes with the same core

A tube between two sheets of a surface is put in by a window in which the sheets are parallel planes
and the core of the tube is the axis.  Up to isotopy the surface depends only on the core: the tube
may be made as thin as one likes, and near the core two windows differ by an isotopy that keeps the
sheets, and perhaps by a reflection under which the tube is symmetric.

## Main results

* `RefinedNotions.EmbeddedLocal.isotopicIn_implant_tubedPlanes`: tubes with the same core are isotopic.
-/

open Set Function Filter Metric Topology Manifold FurtherNotions FurtherNotions.AnnularCobordism
open scoped ContDiff

noncomputable section

namespace RefinedNotions.EmbeddedLocal

/-- A map of space that keeps the union of two parallel planes, and points on and beside them, keeps
the sides of both. -/
theorem snd_lt_iff_and_lt_snd_iff {ψ : ℂ × ℝ → ℂ × ℝ} (hψ : Continuous ψ)
    (hP : ∀ q, ((ψ q).2 = 1 ∨ (ψ q).2 = 2) ↔ (q.2 = 1 ∨ q.2 = 2))
    (h1 : (ψ (0, 1)).2 = 1) (h2 : (ψ (0, 2)).2 = 2) (h0 : (ψ (0, 0)).2 < 1) (h3 : 2 < (ψ (0, 3)).2)
    {h : ℝ} (hh : h = 1 ∨ h = 2) (q : ℂ × ℝ) :
    ((ψ q).2 < h ↔ q.2 < h) ∧ (h < (ψ q).2 ↔ h < q.2) := by
  have hc : ∀ {S : Set (ℂ × ℝ)}, Convex ℝ S → ∀ {x y : ℂ × ℝ} {c : ℝ}, x ∈ S → y ∈ S →
      (ψ x).2 ≤ c → c ≤ (ψ y).2 → ∃ z ∈ S, (ψ z).2 = c := fun hS x y c hx hy hxc hcy =>
    (hS.isPreconnected.image _ (continuous_snd.comp hψ).continuousOn).ordConnected.out
      (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) ⟨hxc, hcy⟩
  have hlin : IsLinearMap ℝ (Prod.snd : ℂ × ℝ → ℝ) := (LinearMap.snd ℝ ℂ ℝ).isLinear
  have e1 : ∀ q : ℂ × ℝ, q.2 = 1 → (ψ q).2 = 1 := fun q hq => by
    refine ((hP q).2 (Or.inl hq)).resolve_right fun h => ?_
    obtain ⟨z, hz, hz'⟩ := hc (convex_hyperplane hlin 1) (c := 3 / 2) (x := (0, 1)) (y := q) rfl hq
      (by rw [h1]; norm_num) (by rw [h]; norm_num)
    rcases (hP z).2 (Or.inl hz) with h | h <;> rw [hz'] at h <;> norm_num at h
  have e2 : ∀ q : ℂ × ℝ, q.2 = 2 → (ψ q).2 = 2 := fun q hq => by
    refine ((hP q).2 (Or.inr hq)).resolve_left fun h => ?_
    obtain ⟨z, hz, hz'⟩ := hc (convex_hyperplane hlin 2) (c := 3 / 2) (x := q) (y := (0, 2)) hq rfl
      (by rw [h]; norm_num) (by rw [h2]; norm_num)
    rcases (hP z).2 (Or.inr hz) with h | h <;> rw [hz'] at h <;> norm_num at h
  have e : ∀ q : ℂ × ℝ, (ψ q).2 = h ↔ q.2 = h := fun q => by
    rcases hh with rfl | rfl
    · refine ⟨fun h => ((hP q).1 (Or.inl h)).resolve_right fun h' => ?_, e1 q⟩
      rw [e2 q h'] at h
      norm_num at h
    · refine ⟨fun h => ((hP q).1 (Or.inr h)).resolve_left fun h' => ?_, e2 q⟩
      rw [e1 q h'] at h
      norm_num at h
  have hlt : ∀ q : ℂ × ℝ, q.2 < h → (ψ q).2 < h := fun q hq => by
    by_contra hn
    obtain ⟨z, hz, hz'⟩ := hc (convex_halfSpace_lt hlin h) (c := h)
      (x := (0, h - 1)) (y := q) (sub_one_lt h) hq (by
        rcases hh with rfl | rfl
        · norm_num [h0.le]
        · norm_num [h1]) (not_lt.1 hn)
    exact hz.ne ((e z).1 hz')
  have hgt : ∀ q : ℂ × ℝ, h < q.2 → h < (ψ q).2 := fun q hq => by
    by_contra hn
    obtain ⟨z, hz, hz'⟩ := hc (convex_halfSpace_gt hlin h) (c := h)
      (x := q) (y := (0, h + 1)) hq (lt_add_one h) (not_lt.1 hn) (by
        rcases hh with rfl | rfl
        · norm_num [h2]
        · norm_num [h3.le])
    exact hz.ne' ((e z).1 hz')
  refine ⟨⟨fun h' => ?_, hlt q⟩, fun h' => ?_, hgt q⟩
  · by_contra hn
    rcases (not_lt.1 hn).lt_or_eq with hn | hn
    · exact lt_asymm h' (hgt q hn)
    · exact h'.ne ((e q).2 hn.symm)
  · by_contra hn
    rcases (not_lt.1 hn).lt_or_eq with hn | hn
    · exact lt_asymm h' (hlt q hn)
    · exact h'.ne' ((e q).2 hn)

/-- A window of space that keeps two horizontal planes and the vertical axis is, near the segment
between the planes, the last stage of an isotopy with compact support that keeps the planes, if it
preserves the orientation across the axis.  The isotopy is the straight family from the identity,
corrected by a path of linear maps across the axis. -/
theorem exists_supportedFamily_segment {ψ : ℂ × ℝ → ℂ × ℝ} (hψ : IsWindow univ ψ)
    (hP : ∀ q, ((ψ q).2 = 1 ∨ (ψ q).2 = 2) ↔ (q.2 = 1 ∨ q.2 = 2))
    (hax : ∀ x : ℝ, |x| ≤ 3 → (ψ (0, x)).1 = 0) (h1 : (ψ (0, 1)).2 = 1) (h2 : (ψ (0, 2)).2 = 2)
    (hdet : 0 ≤ ((ContinuousLinearMap.fst ℝ ℂ ℝ).comp
      ((fderiv ℝ ψ (0, 1)).comp (ContinuousLinearMap.inl ℝ ℂ ℝ))).det) :
    ∃ Θ : ℝ → ℂ × ℝ → ℂ × ℝ, IsSupportedFamily univ Θ ∧
      (∀ t q (h : ℝ), h = 1 ∨ h = 2 → ((Θ t q).2 = h ↔ q.2 = h)) ∧
      ∀ᶠ q in 𝓝ˢ (({0} : Set ℂ) ×ˢ Icc (1 : ℝ) 2), Θ 1 q = ψ q := by
  have hd : Differentiable ℝ ψ := hψ.contDiff.differentiable (by simp)
  -- the speed along the axis
  set α : ℝ → ℝ := fun x => (ψ (0, x)).2 with hα
  have hαi : InjOn α (Icc (-3) 3) := fun x hx y hy h => by
    have h3 := hψ.injective (Prod.ext ((hax x (abs_le.2 hx)).trans (hax y (abs_le.2 hy)).symm) h)
    exact congrArg Prod.snd h3
  have hαc : Continuous α := continuous_snd.comp (hψ.contDiff.continuous.comp (by fun_prop))
  have hαm : StrictMonoOn α (Icc (-3) 3) := by
    refine (hαc.continuousOn.strictMonoOn_of_injOn_Icc' (by norm_num) hαi).resolve_right fun h => ?_
    have h3 : α 2 < α 1 := h (by norm_num) (by norm_num) one_lt_two
    simp only [hα, h1, h2] at h3
    norm_num at h3
  have hside := fun (h : ℝ) (hh : h = 1 ∨ h = 2) (q : ℂ × ℝ) =>
    snd_lt_iff_and_lt_snd_iff hψ.contDiff.continuous hP h1 h2
    (h1 ▸ hαm (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 1))
    (h2 ▸ hαm (by norm_num) (by norm_num) (by norm_num : (2 : ℝ) < 3)) hh q
  have hDa : ∀ x, HasDerivAt (fun y : ℝ => ψ (0, y)) (fderiv ℝ ψ (0, x) (0, 1)) x := fun x =>
    (hd (0, x)).hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_const x (0 : ℂ)).prodMk (hasDerivAt_id x))
  have hD1 : ∀ x ∈ Icc (1 : ℝ) 2, (fderiv ℝ ψ (0, x) (0, 1)).1 = 0 := fun x hx => by
    refine (hasFDerivAt_fst.comp_hasDerivAt x (hDa x)).unique
      ((hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq ?_)
    filter_upwards [Icc_mem_nhds (by linarith [hx.1] : -3 < x) (by linarith [hx.2] : x < 3)]
      with y hy using hax y (abs_le.2 hy)
  have hD2 : ∀ x ∈ Icc (1 : ℝ) 2, 0 < (fderiv ℝ ψ (0, x) (0, 1)).2 := fun x hx => by
    have h3 : HasDerivAt α (fderiv ℝ ψ (0, x) (0, 1)).2 x :=
      (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt x (hDa x)
    refine lt_of_le_of_ne (h3.hasDerivWithinAt.nonneg_of_monotoneOn (uniqueDiffWithinAt_iff_accPt.1
      (uniqueDiffOn_Icc (by norm_num) x ⟨by linarith [hx.1], by linarith [hx.2]⟩)) hαm.monotoneOn)
      fun h => ?_
    · have h4 : fderiv ℝ ψ (0, x) (0, 1) = fderiv ℝ ψ (0, x) 0 := by
        rw [map_zero]
        exact Prod.ext (hD1 x hx) h.symm
      exact one_ne_zero (congrArg Prod.snd ((hψ.bijective_fderiv _).1 h4))
  -- the normal derivative
  set N : ℝ → ℂ →L[ℝ] ℂ := fun x => (ContinuousLinearMap.fst ℝ ℂ ℝ).comp
    ((fderiv ℝ ψ (0, x)).comp (ContinuousLinearMap.inl ℝ ℂ ℝ)) with hN
  have hNs : ContDiff ℝ ∞ N := by
    have h3 : ContDiff ℝ ∞ fun x : ℝ => fderiv ℝ ψ (0, x) :=
      (hψ.contDiff.fderiv_right (m := ∞) (by simp)).comp (contDiff_const.prodMk contDiff_id)
    exact contDiff_const.clm_comp (h3.clm_comp contDiff_const)
  have hDv : ∀ x ∈ Icc (1 : ℝ) 2, ∀ v : ℂ × ℝ, fderiv ℝ ψ (0, x) v = (N x v.1,
      (fderiv ℝ ψ (0, x) (v.1, 0)).2 + v.2 * (fderiv ℝ ψ (0, x) (0, 1)).2) := fun x hx v => by
    have h3 : v = (v.1, 0) + v.2 • ((0 : ℂ), (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [h3, map_add, map_smul]
    refine Prod.ext ?_ ?_
    · simp [hD1 x hx, hN]
    · simp
  have hNi : ∀ x ∈ Icc (1 : ℝ) 2, Injective (N x) := fun x hx =>
    (injective_iff_map_eq_zero _).2 fun v hv => by
      have h3 := hDv x hx (v, -(fderiv ℝ ψ (0, x) (v, 0)).2 / (fderiv ℝ ψ (0, x) (0, 1)).2)
      rw [hv, div_mul_cancel₀ _ (hD2 x hx).ne', add_neg_cancel] at h3
      exact congrArg Prod.fst ((map_eq_zero_iff _ (hψ.bijective_fderiv _).1).1 h3)
  -- the path of the normal derivatives
  have hN1 : 0 < (N 1).det := hdet.lt_of_ne' (LinearMap.isUnit_det _
    ((LinearMap.isUnit_iff_ker_eq_bot _).2 (LinearMap.ker_eq_bot.2 (hNi 1 (by norm_num))))).ne_zero
  have hN1' : (N 1).det ≠ 0 := hN1.ne'
  let E := (N 1).toContinuousLinearEquivOfDetNeZero hN1'
  have hE : ∀ v, N 1 (E.symm v) = v := fun v => E.apply_symm_apply v
  obtain ⟨A, hA, hAs, hA0, hA1⟩ := Surface.Plane.exists_linear_family (E.symm : ℂ →L[ℝ] ℂ) (by
    have h3 : (N 1 : ℂ →ₗ[ℝ] ℂ).comp (E.symm : ℂ →ₗ[ℝ] ℂ) = LinearMap.id := LinearMap.ext hE
    have h4 := congrArg LinearMap.det h3
    rw [LinearMap.det_comp, LinearMap.det_id] at h4
    exact (pos_iff_pos_of_mul_pos (one_pos.trans_eq h4.symm)).1 hN1)
  have hAi : ∀ t, Injective (A t) := fun t =>
    ((A t).toContinuousLinearEquivOfDetNeZero (hA t).ne').injective
  set τ : ℝ → ℝ := Real.smoothTransition with hτdef
  have hτI : ∀ s, τ s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hτ : ContDiff ℝ ∞ τ := Real.smoothTransition.contDiff
  -- the straight family
  let T : ℝ → ℝ → ℂ →L[ℝ] ℂ := fun s x => (N (1 + τ s * (x - 1))).comp (A (τ s)) - τ s • N x
  set f : ℝ → ℂ × ℝ → ℂ × ℝ := fun s q => τ s • ψ q + (T s q.2 q.1, (1 - τ s) * q.2) with hf
  have hfs : ContDiff ℝ ∞ (uncurry f) := by
    have h3 : ContDiff ℝ ∞ fun p : ℝ × ℂ × ℝ => τ p.1 := hτ.comp contDiff_fst
    have h4 : ContDiff ℝ ∞ fun p : ℝ × ℂ × ℝ => p.2.2 := contDiff_snd.comp contDiff_snd
    have h5 : ContDiff ℝ ∞ fun p : ℝ × ℂ × ℝ => p.2.1 := contDiff_fst.comp contDiff_snd
    refine (h3.smul (hψ.contDiff.comp contDiff_snd)).add (ContDiff.prodMk ?_
      ((contDiff_const.sub h3).mul h4))
    exact ((hNs.comp (contDiff_const.add (h3.mul (h4.sub contDiff_const)))).clm_apply
      (hAs.comp (h3.prodMk h5))).sub (h3.smul ((hNs.comp h4).clm_apply h5))
  have hTs : ∀ s x, DifferentiableAt ℝ (fun q : ℂ × ℝ => T s q.2) (0, x) := fun s x => by
    have h3 : ContDiff ℝ ∞ fun q : ℂ × ℝ => 1 + τ s * (q.2 - 1) :=
      contDiff_const.add (contDiff_const.mul (contDiff_snd.sub contDiff_const))
    exact (((hNs.comp h3).clm_comp contDiff_const).sub
      ((hNs.comp contDiff_snd).const_smul (τ s))).differentiable (by simp) _
  have hfd : ∀ s, ∀ x ∈ Icc (1 : ℝ) 2, ∀ v : ℂ × ℝ, fderiv ℝ (f s) (0, x) v =
      (N (1 + τ s * (x - 1)) (A (τ s) v.1), τ s * (fderiv ℝ ψ (0, x) (v.1, 0)).2 +
        v.2 * (τ s * (fderiv ℝ ψ (0, x) (0, 1)).2 + (1 - τ s))) := fun s x hx v => by
    have h3 : HasFDerivAt (fun q : ℂ × ℝ => T s q.2 q.1) _ (0, x) :=
      HasFDerivAt.clm_apply (c := fun q : ℂ × ℝ => T s q.2) (hTs s x).hasFDerivAt
        hasFDerivAt_fst
    have h4 : HasFDerivAt (f s) _ (0, x) := ((hd (0, x)).hasFDerivAt.const_smul (τ s)).add
      (h3.prodMk (hasFDerivAt_snd.const_mul (1 - τ s)))
    rw [h4.fderiv]
    refine Prod.ext ?_ ?_
    · simp [T, hDv x hx v]
    · simp [hDv x hx v]
      ring
  have hτx : ∀ s, ∀ x ∈ Icc (1 : ℝ) 2, 1 + τ s * (x - 1) ∈ Icc (1 : ℝ) 2 := fun s x hx => by
    obtain ⟨h3, h4⟩ := hτI s
    constructor <;> nlinarith [hx.1, hx.2]
  have hf0 : ∀ q, f 0 q = q := fun q => by
    have h3 : τ 0 = 0 := Real.smoothTransition.zero
    refine Prod.ext ?_ ?_
    · simp [f, T, h3, hA0, hE]
    · simp [f, h3]
  have hf1 : ∀ q, f 1 q = ψ q := fun q => by
    have h3 : τ 1 = 1 := Real.smoothTransition.one
    refine Prod.ext ?_ ?_
    · simp [f, T, h3, hA1]
    · simp [f, h3]
  have hfi : ∀ s, InjOn (f s) (({0} : Set ℂ) ×ˢ Icc (1 : ℝ) 2) := fun s => by
    rintro ⟨_, x⟩ ⟨rfl, hx⟩ ⟨_, y⟩ ⟨rfl, hy⟩ h
    have h3 : StrictMonoOn (fun x => τ s * α x + (1 - τ s) * x) (Icc 1 2) := fun x hx y hy hxy => by
      have h4 : α x < α y := hαm ⟨by linarith [hx.1], by linarith [hx.2]⟩
        ⟨by linarith [hy.1], by linarith [hy.2]⟩ hxy
      obtain ⟨h5, h6⟩ := hτI s
      rcases h5.eq_or_lt with h7 | h7
      · simpa [← h7] using hxy
      · simp only
        nlinarith
    exact Prod.ext rfl (h3.injOn hx hy (congrArg Prod.snd h))
  have hfb : ∀ s, ∀ q ∈ ({0} : Set ℂ) ×ˢ Icc (1 : ℝ) 2, Bijective (fderiv ℝ (f s) q) := fun s => by
    rintro ⟨_, x⟩ ⟨rfl, hx⟩
    have h3 : Injective (fderiv ℝ (f s) (0, x)) := (injective_iff_map_eq_zero _).2 fun v hv => by
      rw [hfd s x hx] at hv
      have h4 : v.1 = 0 := (map_eq_zero_iff _ (hAi _)).1
        ((map_eq_zero_iff _ (hNi _ (hτx s x hx))).1 (congrArg Prod.fst hv))
      have h5 := congrArg Prod.snd hv
      have h6 : 0 < τ s * (fderiv ℝ ψ (0, x) (0, 1)).2 + (1 - τ s) := by
        obtain ⟨h5, h6⟩ := hτI s
        rcases h5.eq_or_lt with h7 | h7
        · simp [← h7]
        · nlinarith [mul_pos h7 (hD2 x hx)]
      rw [h4] at h5
      have h7 : ((0 : ℂ), (0 : ℝ)) = 0 := rfl
      simp only [h7, map_zero, Prod.snd_zero, mul_zero, zero_add, mul_eq_zero, h6.ne',
        or_false] at h5
      exact Prod.ext h4 h5
    exact ⟨h3, LinearMap.injective_iff_surjective.1 h3⟩
  obtain ⟨Θ, σ, hΘ, hΘp, -, -, -, hσ1, -, hag⟩ := exists_supportedFamily_extending_keeping
    (K := ({0} : Set ℂ) ×ˢ Icc (1 : ℝ) 2) (isCompact_singleton.prod isCompact_Icc) isOpen_univ
    (subset_univ _) hfs.contDiffOn (fun q _ => hf0 q) isOpen_univ isOpen_empty
    (fun s q hq => hq.1.elim) (fun s _ => hfi s) (fun s _ => hfb s)
    (fun _ _ _ _ => Or.inl (mem_univ _))
  refine ⟨Θ, hΘ, fun t q h hh => ?_, ?_⟩
  · have h3 := hΘp (ContinuousLinearMap.snd ℝ ℂ ℝ) h (0, 1) rfl (by
      refine (mul_le_mul (ContinuousLinearMap.norm_snd_le ℝ ℂ ℝ) (by simp [Prod.norm_def])
        (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)) (fun r _ q _ => ?_) t q
    · rw [← sub_eq_zero, ← sign_eq_zero_iff, ← sub_eq_zero (a := q.2),
        ← sign_eq_zero_iff (a := _ - _)]
      exact Eq.congr_left h3
    · obtain ⟨h3, h4⟩ := hside h hh q
      obtain ⟨h5, h6⟩ := hτI r
      show τ r * (ψ q).2 + (1 - τ r) * q.2 = h ↔ q.2 = h
      rcases lt_trichotomy q.2 h with h7 | h7 | h7
      · have := h3.2 h7
        refine iff_of_false (ne_of_lt ?_) h7.ne
        rcases h5.eq_or_lt with h8 | h8
        · simpa [← h8] using h7
        · nlinarith
      · have h8 : (ψ q).2 = h := le_antisymm (not_lt.1 fun h9 => (h4.1 h9).ne' h7)
          (not_lt.1 fun h9 => (h3.1 h9).ne h7)
        refine iff_of_true ?_ h7
        rw [h7, h8]
        ring
      · have := h4.2 h7
        refine iff_of_false (ne_of_gt ?_) h7.ne'
        rcases h5.eq_or_lt with h8 | h8
        · simpa [← h8] using h7
        · nlinarith
  · filter_upwards [hag] with q hq
    rw [hq, hσ1, hf1]

theorem mem_planes_two {q : ℂ × ℝ} : q ∈ planes 2 ↔ q.1.re = 1 ∨ q.1.re = 2 := by
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl (by simpa using hi)
    · exact Or.inr (by rw [hi]; norm_num)
  · rintro (h | h)
    · exact ⟨0, by simpa using h⟩
    · exact ⟨1, by rw [h]; norm_num⟩

/-- A window of space that keeps the planes `re z = 1` and `re z = 2` and the real axis is, near the
segment between the planes, the last stage of an isotopy with compact support that keeps the planes,
perhaps after the reflection `im z ↦ -im z`. -/
theorem exists_supportedFamily_planes {ψ : ℂ × ℝ → ℂ × ℝ} (hψ : IsWindow univ ψ)
    (hP : ψ ⁻¹' planes 2 = planes 2)
    (hax : ∀ x : ℝ, |x| ≤ 3 → ∃ y : ℝ, ψ ((x : ℂ), (0 : ℝ)) = ((y : ℂ), (0 : ℝ)))
    (h1 : ψ (1, 0) = (1, 0)) (h2 : ψ (2, 0) = (2, 0)) :
    ∃ c : ℂ ≃ₗᵢ[ℝ] ℂ, (c = .refl ℝ ℂ ∨ c = Complex.conjLIE) ∧ ∃ Θ : ℝ → ℂ × ℝ → ℂ × ℝ,
      IsSupportedFamily univ Θ ∧ (∀ q, Θ 1 q ∈ planes 2 ↔ q ∈ planes 2) ∧
      ∀ᶠ q in 𝓝ˢ ((fun x : ℝ => ((x : ℂ), (0 : ℝ))) '' Icc 1 2), Θ 1 q = ψ (c q.1, q.2) := by
  have hS : IsWindow univ swapAxes := IsWindow.comp_of_inverse (e := id)
    ⟨contDiff_id, injective_id, fun q => by rw [fderiv_id]; exact bijective_id, subset_univ _⟩
    swapAxes.contDiff swapAxes.contDiff swapAxes_swapAxes swapAxes_swapAxes
  have hS0 : ∀ x : ℝ, swapAxes (0, x) = ((x : ℂ), (0 : ℝ)) := fun x => by simp [swapAxes_apply]
  have hS1 : ∀ x : ℝ, swapAxes ((x : ℂ), (0 : ℝ)) = ((0 : ℂ), x) := fun x => by
    rw [← hS0, swapAxes_swapAxes]
  have hS2 : ∀ q, (swapAxes q).2 = q.1.re := fun q => by simp [swapAxes_apply]
  have hS3 : ∀ q, (swapAxes q).1.re = q.2 := fun q => by simp [swapAxes_apply]
  -- the window in vertical coordinates
  have hφ : IsWindow univ (swapAxes ∘ ψ ∘ swapAxes) := ComparisonTheorems.WehrliEmbedded.isWindow_comp
    (hψ.comp_of_inverse swapAxes.contDiff swapAxes.contDiff swapAxes_swapAxes swapAxes_swapAxes)
    isOpen_univ hS.contDiff.contDiffOn hS.injective.injOn (fun x _ => hS.bijective_fderiv x)
    (mapsTo_univ _ univ)
  set φ : ℂ × ℝ → ℂ × ℝ := swapAxes ∘ ψ ∘ swapAxes with hφdef
  set D : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.fst ℝ ℂ ℝ).comp
    ((fderiv ℝ φ (0, 1)).comp (ContinuousLinearMap.inl ℝ ℂ ℝ)) with hD
  obtain ⟨c, hc, hcD⟩ : ∃ c : ℂ ≃ₗᵢ[ℝ] ℂ, (c = .refl ℝ ℂ ∨ c = Complex.conjLIE) ∧
      0 ≤ D.det * LinearMap.det (c.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) := by
    rcases le_total 0 D.det with h | h
    · exact ⟨_, Or.inl rfl, by simpa using h⟩
    · exact ⟨_, Or.inr rfl, by rw [Complex.det_conjLIE]; linarith⟩
  refine ⟨c, hc, ?_⟩
  have hcc : ∀ z, c (c z) = z := by rcases hc with rfl | rfl <;> simp
  let σ : ℂ × ℝ →L[ℝ] ℂ × ℝ := (c : ℂ →L[ℝ] ℂ).prodMap (ContinuousLinearMap.id ℝ ℝ)
  have hσ : ∀ q, σ q = (c q.1, q.2) := fun _ => rfl
  have hσσ : ∀ q, σ (σ q) = q := fun q => by simp [hσ, hcc]
  have hσS : ∀ q, swapAxes (σ q) = σ (swapAxes q) := fun q => by
    rcases hc with rfl | rfl
    · rfl
    · refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [hσ, swapAxes_apply]
  have hσ0 : ∀ x : ℝ, σ (0, x) = (0, x) := fun x => by simp [hσ]
  have hφ0 : ∀ x : ℝ, φ (0, x) = swapAxes (ψ (x, 0)) := fun x => by simp [hφdef, hS0]
  have hφσ0 : ∀ x : ℝ, (φ ∘ σ) (0, x) = swapAxes (ψ (x, 0)) := fun x => by
    rw [comp_apply, hσ0, hφ0]
  have hψP : ∀ q, ψ q ∈ planes 2 ↔ q ∈ planes 2 := fun q => by rw [← mem_preimage, hP]
  have hφP : ∀ q, (((φ ∘ σ) q).2 = 1 ∨ ((φ ∘ σ) q).2 = 2) ↔ (q.2 = 1 ∨ q.2 = 2) := fun q => by
    simp only [φ, comp_apply, hS2]
    rw [← mem_planes_two, hψP, mem_planes_two]
    simp [swapAxes_apply, hσ]
  have hφσD : (ContinuousLinearMap.fst ℝ ℂ ℝ).comp ((fderiv ℝ (φ ∘ σ) (0, 1)).comp
      (ContinuousLinearMap.inl ℝ ℂ ℝ)) = D.comp (c : ℂ →L[ℝ] ℂ) := by
    rw [fderiv_comp _ (hφ.contDiff.differentiable (by simp) _) σ.differentiableAt, σ.fderiv, hσ0]
    ext1 v
    simp [hD, hσ]
  obtain ⟨Θ, hΘ, hΘP, hΘK⟩ := exists_supportedFamily_segment (ψ := φ ∘ σ)
    (hφ.comp_of_inverse σ.contDiff σ.contDiff hσσ hσσ) hφP
    (fun x hx => by
      obtain ⟨y, hy⟩ := hax x hx
      rw [hφσ0, hy, hS1])
    (by simpa [h1, hS2] using congrArg Prod.snd (hφσ0 1))
    (by simpa [h2, hS2] using congrArg Prod.snd (hφσ0 2))
    (by
      rw [hφσD]
      exact hcD.trans_eq (LinearMap.det_comp _ _).symm)
  obtain ⟨R, hR, hRS⟩ := hΘ.exists_conj isOpen_univ swapAxes.contDiff.contDiffOn
    hS.injective.injOn fun x _ => hS.bijective_fderiv x
  have hR1 : ∀ q, R 1 q = swapAxes (Θ 1 (swapAxes q)) := fun q => by
    rw [← hRS 1 _ (mem_univ _), swapAxes_swapAxes]
  refine ⟨R, hR.mono (subset_univ _), fun q => ?_, ?_⟩
  · simp only [mem_planes_two, hR1, ← hS2, swapAxes_swapAxes]
    rw [hΘP _ _ 1 (Or.inl rfl), hΘP _ _ 2 (Or.inr rfl)]
  · have h3 : Tendsto swapAxes (𝓝ˢ ((fun x : ℝ => ((x : ℂ), (0 : ℝ))) '' Icc 1 2))
        (𝓝ˢ (({0} : Set ℂ) ×ˢ Icc (1 : ℝ) 2)) := swapAxes.continuous.tendsto_nhdsSet (by
      rintro _ ⟨x, hx, rfl⟩
      rw [hS1]
      exact ⟨rfl, hx⟩)
    filter_upwards [h3.eventually hΘK] with q hq
    rw [hR1, hq]
    simp only [φ, comp_apply, swapAxes_swapAxes, hσS]
    rfl

/-- **A short thin window.**  Space is squeezed into any neighbourhood of the segment between the
planes `re z = 1` and `re z = 2`, the planes go into themselves, and a tube between them is isotopic
to its image. -/
theorem exists_shortWindow {N : Set (ℂ × ℝ)} (hN : IsOpen N)
    (h : ∀ x ∈ Icc (1 : ℝ) 2, ((x : ℂ), (0 : ℝ)) ∈ N) : ∃ κ, IsWindow N κ ∧
      κ ⁻¹' planes 2 = planes 2 ∧
      (∀ x : ℝ, |x| ≤ 3 → ∃ y : ℝ, κ ((x : ℂ), (0 : ℝ)) = ((y : ℂ), (0 : ℝ))) ∧
      κ (1, 0) = (1, 0) ∧ κ (2, 0) = (2, 0) ∧
      IsotopicIn univ (tubedPlanes 2 0) (implant κ (planes 2) (tubedPlanes 2 0)) := by
  -- the axis is squeezed
  obtain ⟨δ, hδ, hδN⟩ : ∃ δ > 0, ∀ x ∈ Ioo (1 - δ : ℝ) (2 + δ), ((x : ℂ), (0 : ℝ)) ∈ N := by
    obtain ⟨δ, hδ, hδN⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_thickening_subset_open
      (hN.preimage (by fun_prop : Continuous fun x : ℝ => ((x : ℂ), (0 : ℝ)))) h
    refine ⟨δ, hδ, fun x hx => hδN (mem_thickening_iff.2 ⟨max 1 (min x 2), ⟨le_max_left _ _,
      max_le one_le_two (min_le_right _ _)⟩, ?_⟩)⟩
    rw [Real.dist_eq, abs_lt]
    rcases le_total x 1 with h3 | h3
    · rw [min_eq_left (by linarith), max_eq_left h3]
      constructor <;> linarith [hx.1]
    · rcases le_total x 2 with h4 | h4
      · rw [min_eq_left h4, max_eq_right h3]
        constructor <;> linarith
      · rw [min_eq_right h4, max_eq_right one_le_two]
        constructor <;> linarith [hx.2]
  obtain ⟨s, hs, hs', hsI, hsid⟩ := exists_increasing_embedding (3 / 2 : ℝ)
    (by positivity : 0 < 1 / 2 + δ / 2) (by linarith : 1 / 2 + δ / 2 < 1 / 2 + δ)
  have hsm : StrictMono s := strictMono_of_deriv_pos hs'
  have hs1 : ∀ x ∈ Icc (1 : ℝ) 2, s x = x := fun x hx => hsid x ⟨by linarith [hx.1], by
    linarith [hx.2]⟩
  have hsiff : ∀ x, ∀ y ∈ Icc (1 : ℝ) 2, s x = y ↔ x = y := fun x y hy => by
    rw [← hsm.injective.eq_iff (a := x), hs1 y hy]
  have hσ := isWindow_alongAxis hs hs'
  set σ : ℂ × ℝ → ℂ × ℝ := fun q => ((s q.1.re : ℂ) + q.1.im * Complex.I, q.2) with hσdef
  have hσre : ∀ q, (σ q).1.re = s q.1.re := fun q => by simp [hσdef]
  have hσx : ∀ x : ℝ, σ ((x : ℂ), (0 : ℝ)) = ((s x : ℂ), (0 : ℝ)) := fun x => by simp [hσdef]
  have hσP : σ ⁻¹' planes 2 = planes 2 := by
    ext q
    rw [mem_preimage, mem_planes_two, mem_planes_two, hσre, hsiff _ 1 (by norm_num),
      hsiff _ 2 (by norm_num)]
  -- space is squeezed towards the axis
  obtain ⟨R, hR⟩ := exists_thin_coordinates 3
  obtain ⟨κ, hκ, hκre, hκx, hκM⟩ := hR (σ ⁻¹' N) (hN.preimage hσ.contDiff.continuous) fun x _ => by
    rw [mem_preimage, hσx]
    have h3 := hsI x
    exact hδN _ ⟨by linarith [h3.1], by linarith [h3.2]⟩
  have hκP : κ ⁻¹' planes 2 = planes 2 := by
    ext q
    rw [mem_preimage, mem_planes_two, mem_planes_two, hκre q 1 (by norm_num [abs_le]),
      hκre q 2 (by norm_num [abs_le])]
  have hσid : ∀ q : ℂ × ℝ, q.1.re ∈ Icc (1 : ℝ) 2 → σ q = q := fun q hq =>
    Prod.ext (Complex.ext (by rw [hσre, hs1 _ hq]) (by simp [hσdef])) rfl
  have hPre : ∀ q ∈ planes 2, q.1.re ∈ Icc (1 : ℝ) 2 := fun q hq => by
    rcases mem_planes_two.1 hq with h3 | h3 <;> rw [h3] <;> norm_num
  have h1 : σ (κ (1, 0)) = (1, 0) := by
    have h3 := hκx 1 (by norm_num)
    rw [Complex.ofReal_one] at h3
    rw [h3, hσid _ (by norm_num)]
  have h2 : σ (κ (2, 0)) = (2, 0) := by
    have h3 := hκx 2 (by norm_num)
    rw [Complex.ofReal_ofNat] at h3
    rw [h3, hσid _ (by norm_num)]
  refine ⟨σ ∘ κ, ComparisonTheorems.WehrliEmbedded.isWindow_comp hκ (hN.preimage hσ.contDiff.continuous)
    hσ.contDiff.contDiffOn hσ.injective.injOn (fun x _ => hσ.bijective_fderiv x) fun q hq => hq,
    by rw [preimage_comp, hσP, hκP], fun x hx => ⟨s x, by rw [comp_apply, hκx x hx, hσx]⟩, h1, h2,
    ?_⟩
  have h3 : implant σ (planes 2) (tubedPlanes 2 0) = tubedPlanes 2 0 := by
    have h4 := implant_restrict (f := id) (σ := σ) (U := planes 2) (M := tubedPlanes 2 0)
      (M' := tubedPlanes 2 0) injective_id hσ.injective (fun q => ?_) fun q hq => ?_
    · rw [id_comp] at h4
      rw [h4]
      simp [implant]
    · rw [tubedPlanes_two_zero]
      constructor <;> intro h5
      · have h6 := re_mem_Icc_of_mem_tube h5
        rw [hσre] at h6
        rwa [hσid q] at h5
        rwa [← (hsiff _ _ h6).1 rfl] at h6
      · rwa [hσid q (re_mem_Icc_of_mem_tube h5)]
    · rw [tubedPlanes_two_zero]
      exact iff_of_false (fun h5 => hq ⟨q, hσid q (re_mem_Icc_of_mem_tube h5)⟩)
        fun h5 => hq ⟨q, hσid q (hPre q h5)⟩
  rw [implant_comp hσ.injective hκ.injective, hσP]
  have h4 : {q : ℂ × ℝ | q.1.re ∈ ({1, 2} : Set ℝ)} = planes 2 := Set.ext fun q => by
    simp [mem_planes_two]
  have h5 := hκM {1, 2} (tubedPlanes 2 0) (by norm_num [abs_le]) fun q hq => by
    rw [mem_tubedPlanes_iff one_lt_two (by simpa using hq), ← h4]
    rfl
  rw [h4] at h5
  have h6 := IsotopicIn.implant (U := planes 2) hσ h5
  rwa [h3] at h6

/-- A window of space that keeps the planes `re z = 1` and `re z = 2` and the real axis between them
puts in the same tube as the identity, up to isotopy. -/
theorem isotopicIn_implant_tube_of_univ {ψ : ℂ × ℝ → ℂ × ℝ} (hψ : IsWindow univ ψ)
    (hP : ψ ⁻¹' planes 2 = planes 2)
    (hax : ∀ x : ℝ, |x| ≤ 3 → ∃ y : ℝ, ψ ((x : ℂ), (0 : ℝ)) = ((y : ℂ), (0 : ℝ)))
    (h1 : ψ (1, 0) = (1, 0)) (h2 : ψ (2, 0) = (2, 0)) :
    IsotopicIn univ (tubedPlanes 2 0) (implant ψ (planes 2) (tubedPlanes 2 0)) := by
  obtain ⟨c, hc, Θ, hΘ, hΘP, hΘψ⟩ := exists_supportedFamily_planes hψ hP hax h1 h2
  obtain ⟨O, hO, hKO, hOΘ⟩ := eventually_nhdsSet_iff_exists.1 hΘψ
  obtain ⟨κ, hκ, hκP, -, -, -, hκM⟩ := exists_shortWindow hO fun x hx => hKO ⟨x, hx, rfl⟩
  -- the reflection
  have hcc : ∀ z, c (c z) = z := by rcases hc with rfl | rfl <;> simp
  let σ : ℂ × ℝ →L[ℝ] ℂ × ℝ := (c : ℂ →L[ℝ] ℂ).prodMap (ContinuousLinearMap.id ℝ ℝ)
  have hσσ : ∀ q, σ (σ q) = q := fun q => Prod.ext (hcc q.1) rfl
  have hσ : IsWindow univ σ := IsWindow.comp_of_inverse (e := id)
    ⟨contDiff_id, injective_id, fun q => by rw [fderiv_id]; exact bijective_id, subset_univ _⟩
    σ.contDiff σ.contDiff hσσ hσσ
  have hσre : ∀ q, (σ q).1.re = q.1.re := fun q => by
    rcases hc with rfl | rfl <;> simp [σ]
  have hσP : σ ⁻¹' planes 2 = planes 2 := by
    ext q
    rw [mem_preimage, mem_planes_two, mem_planes_two, hσre]
  have hσM : implant σ (planes 2) (tubedPlanes 2 0) = tubedPlanes 2 0 := by
    ext p
    rw [← hσσ p, mem_implant hσ.injective, tubedPlanes_two_zero]
    rcases hc with rfl | rfl <;> simp [σ, tube]
  have hΘP' : Θ 1 '' planes 2 = planes 2 := by
    ext p
    obtain ⟨q, rfl⟩ := (hΘ.bijective 1).2 p
    rw [(hΘ.bijective 1).1.mem_set_image, hΘP]
  have h3 : Θ 1 ∘ κ = ψ ∘ σ ∘ κ := funext fun q => hOΘ _ (hκ.range_subset ⟨q, rfl⟩)
  have h4 : IsotopicIn univ (implant κ (planes 2) (tubedPlanes 2 0))
      (implant ψ (planes 2) (implant σ (planes 2) (implant κ (planes 2) (tubedPlanes 2 0)))) := by
    refine ⟨Θ, hΘ, fun x => ?_⟩
    have h5 : implant ψ (planes 2) (implant σ (planes 2) (implant κ (planes 2) (tubedPlanes 2 0))) =
        Θ 1 '' implant κ (planes 2) (tubedPlanes 2 0) := by
      rw [image_implant (hΘ.bijective 1).1, hΘP', h3, implant_comp hψ.injective
        (hσ.injective.comp hκ.injective), hP, implant_comp hσ.injective hκ.injective, hσP]
    rw [h5, (hΘ.bijective 1).1.mem_set_image]
  have h5 := IsotopicIn.implant (U := planes 2) hψ (IsotopicIn.implant (U := planes 2) hσ hκM)
  rw [hσM] at h5
  exact (hκM.trans h4).trans h5.symm

/-- If the axes of two windows agree between the only two sheets they see, then both put in the same
tube between the sheets, up to isotopy. -/
theorem isotopicIn_implant_tube_two {Ω U : Set (ℂ × ℝ)} {f g : ℂ × ℝ → ℂ × ℝ} (hf : IsWindow Ω f)
    (hg : IsWindow Ω g) (hfU : f ⁻¹' U = planes 2) (hgU : g ⁻¹' U = planes 2)
    (hax : ∀ᶠ x : ℝ in 𝓝ˢ (Icc 1 2), ∃ y : ℝ, f ((x : ℂ), (0 : ℝ)) = g ((y : ℂ), (0 : ℝ)))
    (h1 : f (1, 0) = g (1, 0)) (h2 : f (2, 0) = g (2, 0)) :
    IsotopicIn Ω (implant f U (tubedPlanes 2 0)) (implant g U (tubedPlanes 2 0)) := by
  obtain ⟨hgo, γ, hγ, hγg, hγs⟩ := hg.exists_inverse
  obtain ⟨I, hI, hKI, hIax⟩ := eventually_nhdsSet_iff_exists.1 hax
  have hN : IsOpen (f ⁻¹' range g ∩ {q : ℂ × ℝ | q.1.re ∈ I}) :=
    (hgo.preimage hf.contDiff.continuous).inter (hI.preimage (by fun_prop))
  obtain ⟨κ, hκ, hκP, hκx, hκ1, hκ2, hκM⟩ := exists_shortWindow hN fun x hx => ⟨by
    obtain ⟨y, hy⟩ := hIax x (hKI hx)
    exact ⟨_, hy.symm⟩, by simpa using hKI hx⟩
  have hκN := fun q => hκ.range_subset (mem_range_self q)
  -- the first window in the coordinates of the second
  have hψ : IsWindow univ (γ ∘ f ∘ κ) := ComparisonTheorems.WehrliEmbedded.isWindow_comp (O := range g)
    (ComparisonTheorems.WehrliEmbedded.isWindow_comp hκ hN hf.contDiff.contDiffOn hf.injective.injOn
      (fun x _ => hf.bijective_fderiv x) fun q hq => hq.1) hgo hγ
    (fun x hx y hy h => by
      obtain ⟨x, rfl⟩ := hx
      obtain ⟨y, rfl⟩ := hy
      rw [hγg, hγg] at h
      rw [h]) (fun p hp => ⟨LinearMap.injective_iff_surjective.2 (hγs p hp), hγs p hp⟩)
    (mapsTo_univ _ _)
  have hgψ : g ∘ γ ∘ f ∘ κ = f ∘ κ := funext fun q => by
    obtain ⟨p, hp⟩ := (hκN q).1
    simp only [comp_apply, ← hp, hγg]
  have hψP : (γ ∘ f ∘ κ) ⁻¹' planes 2 = planes 2 := by
    rw [← hgU, ← preimage_comp, hgψ, preimage_comp, hfU, hκP, hgU]
  have h3 := isotopicIn_implant_tube_of_univ hψ hψP (fun x hx => by
    obtain ⟨y, hy⟩ := hκx x hx
    have h4 := (hκN (x, 0)).2
    rw [hy] at h4
    obtain ⟨z, hz⟩ := hIax y (by simpa using h4)
    exact ⟨z, by rw [comp_apply, comp_apply, hy, hz, hγg]⟩)
    (by rw [comp_apply, comp_apply, hκ1, h1, hγg]) (by rw [comp_apply, comp_apply, hκ2, h2, hγg])
  have h4 := IsotopicIn.implant (U := U) hf hκM
  have h5 := IsotopicIn.implant (U := U) hg h3
  rw [← hfU, ← implant_comp hf.injective hκ.injective] at h4
  rw [← hgU, ← implant_comp hg.injective hψ.injective, hgψ] at h5
  exact h4.trans h5.symm

/-- **Windows with the same axis.**  If the axes of two windows agree between two consecutive sheets
of a surface, then both windows put in the same tube between the sheets, up to isotopy. -/
theorem isotopicIn_implant_tubedPlanes {Ω U : Set (ℂ × ℝ)} {f g : ℂ × ℝ → ℂ × ℝ} {m n i j : ℕ}
    (hf : IsWindow Ω f) (hg : IsWindow Ω g) (hfU : f ⁻¹' U = planes (m + 1))
    (hgU : g ⁻¹' U = planes (n + 1)) (hi : i < m) (hj : j < n)
    (hax : ∀ᶠ x : ℝ in 𝓝ˢ (Icc (i + 1 : ℝ) (i + 2)),
      ∃ y : ℝ, f ((x : ℂ), (0 : ℝ)) = g ((y : ℂ), (0 : ℝ)))
    (h1 : f (i + 1, 0) = g (j + 1, 0)) (h2 : f (i + 2, 0) = g (j + 2, 0)) :
    IsotopicIn Ω (implant f U (tubedPlanes (m + 1) i)) (implant g U (tubedPlanes (n + 1) j)) := by
  obtain ⟨f', hf', hfU', hff, hfM, -⟩ := exists_partWindow hf hfU (j := i) (n := 1) (by omega)
  obtain ⟨g', hg', hgU', hgg, hgM, -⟩ := exists_partWindow hg hgU (j := j) (n := 1) (by omega)
  rw [← add_zero i, ← add_zero j, ← hfM 0 one_pos, ← hgM 0 one_pos]
  have hff' : ∀ x ∈ Icc (1 / 2 : ℝ) (5 / 2), f' ((x : ℂ), 0) = f ((x : ℂ) + i, 0) := fun x hx =>
    hff ((x : ℂ), 0) ⟨by simpa using hx.1, by norm_num; linarith [hx.2]⟩
  have hgg' : ∀ x ∈ Icc (1 / 2 : ℝ) (5 / 2), g' ((x : ℂ), 0) = g ((x : ℂ) + j, 0) := fun x hx =>
    hgg ((x : ℂ), 0) ⟨by simpa using hx.1, by norm_num; linarith [hx.2]⟩
  -- the axis of `f` in the coordinates of `g`
  obtain ⟨hgo, γ, hγ, hγg, -⟩ := hg.exists_inverse
  set y : ℝ → ℝ := fun x => (γ (f ((x : ℂ) + i, 0))).1.re - j with hy
  have hyx : ∀ {x : ℝ}, (∃ z : ℝ, f ((x : ℂ) + i, 0) = g ((z : ℂ), 0)) →
      f ((x : ℂ) + i, 0) = g ((y x : ℂ) + j, 0) := by
    rintro x ⟨z, hz⟩
    rw [hz, hy]
    simp [hz, hγg]
  have hI : ∀ᶠ x : ℝ in 𝓝ˢ (Icc 1 2), f ((x : ℂ) + i, 0) = g ((y x : ℂ) + j, 0) := by
    have h3 : Tendsto (fun x : ℝ => x + i) (𝓝ˢ (Icc 1 2)) (𝓝ˢ (Icc (i + 1 : ℝ) (i + 2))) :=
      (continuous_add_const (i : ℝ)).tendsto_nhdsSet fun x hx =>
        ⟨by linarith [hx.1], by linarith [hx.2]⟩
    filter_upwards [h3.eventually hax] with x hx using hyx (by simpa using hx)
  have hIx : ∀ x ∈ Icc (1 : ℝ) 2, f ((x : ℂ) + i, 0) = g ((y x : ℂ) + j, 0) := fun x hx =>
    hI.self_of_nhdsSet x hx
  have hyc : ∀ x ∈ Icc (1 : ℝ) 2, ContinuousAt y x := fun x hx => by
    have h3 : ContinuousAt γ (f ((x : ℂ) + i, 0)) :=
      hγ.continuousOn.continuousAt (hgo.mem_nhds ⟨_, (hIx x hx).symm⟩)
    have h4 : ContinuousAt (fun x : ℝ => f ((x : ℂ) + i, 0)) x :=
      hf.contDiff.continuous.continuousAt.comp (f := fun x : ℝ => ((x : ℂ) + i, (0 : ℝ)))
        (by fun_prop)
    have h5 := ContinuousAt.comp (f := fun x : ℝ => f ((x : ℂ) + i, 0)) h3 h4
    exact (Complex.continuous_re.continuousAt.comp (continuous_fst.continuousAt.comp h5)).sub
      continuousAt_const
  have hyi : InjOn y (Icc 1 2) := fun x hx x' hx' h => by
    have h3 := (hIx x hx).trans (h ▸ (hIx x' hx').symm)
    simpa using hf.injective h3
  have hy1 : y 1 = 1 := by
    simp [hy, add_comm (1 : ℂ), h1, hγg]
  have hy2 : y 2 = 2 := by
    simp [hy, add_comm (2 : ℂ), h2, hγg]
  have hym : ∀ x ∈ Icc (1 : ℝ) 2, y x ∈ Ioo (1 / 2 : ℝ) (5 / 2) := fun x hx => by
    have h3 := (ContinuousOn.strictMonoOn_of_injOn_Icc one_le_two (by rw [hy1, hy2]; norm_num)
      (fun x hx => (hyc x hx).continuousWithinAt) hyi).monotoneOn
    have h4 := h3 (left_mem_Icc.2 one_le_two) hx hx.1
    have h5 := h3 hx (right_mem_Icc.2 one_le_two) hx.2
    constructor <;> linarith
  refine isotopicIn_implant_tube_two hf' hg' hfU' hgU' ?_ ?_ ?_
  · have h3 : ∀ᶠ x : ℝ in 𝓝ˢ (Icc 1 2), y x ∈ Ioo (1 / 2 : ℝ) (5 / 2) :=
      eventually_nhdsSet_iff_forall.2 fun x hx =>
        (hyc x hx).eventually (isOpen_Ioo.mem_nhds (hym x hx))
    have h4 : ∀ᶠ x : ℝ in 𝓝ˢ (Icc 1 2), x ∈ Icc (1 / 2 : ℝ) (5 / 2) :=
      eventually_nhdsSet_iff_forall.2 fun x hx =>
        Icc_mem_nhds (by linarith [hx.1]) (by linarith [hx.2])
    filter_upwards [hI, h3, h4] with x hx h3 h4
    exact ⟨y x, by rw [hff' x h4, hgg' _ (Ioo_subset_Icc_self h3), hx]⟩
  · have h3 := (hff' 1 (by norm_num)).trans (hIx 1 (by norm_num))
    rw [hy1, ← hgg' 1 (by norm_num)] at h3
    simpa using h3
  · have h3 := (hff' 2 (by norm_num)).trans (hIx 2 (by norm_num))
    rw [hy2, ← hgg' 2 (by norm_num)] at h3
    simpa using h3

end RefinedNotions.EmbeddedLocal
