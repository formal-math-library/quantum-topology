/-
The band along the longitude that follows the band of the meridian near the crossing.
-/
import Canon.Lemmas.FloerAnalysis.BP.CircleCollar
import Canon.Lemmas.FloerAnalysis.SURG.EndClassCurves
import Canon.Lemmas.Manifold.PartialDiffeomorphInjOn
import Canon.Lemmas.Manifold.SmoothFlow

/-!
# A band along the longitude

A longitude that crosses the band of the meridian along one radius has a thin band which runs
through that of the meridian along the neighbouring radii.  It is swept out by the flow of a
field transverse to the longitude that is the horizontal field of the meridian band near the
crossing.

## Main results

* `FloerAnalysis.Surgery.exists_isBand_thin`: a map of the plane that is a band to first order
  along its core is a band in every thin enough strip.
* `FloerAnalysis.Surgery.exists_isLongBand`: the band along the longitude.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter HeegaardFloer

noncomputable section

namespace FloerAnalysis.Surgery

open Isotopy (IsBand bandDeriv)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- A linear map of the plane to the complex numbers that sends the unit vectors to independent
numbers is bijective. -/
theorem bijective_of_signedArea_ne_zero {A : ℝ × ℝ →L[ℝ] ℂ}
    (h : signedArea (A (1, 0)) (A (0, 1)) ≠ 0) : Bijective A := by
  have hi : Injective A := (injective_iff_map_eq_zero A).2 fun v hv => by
    have h1 := Isotopy.signedArea_map A v (0, 1)
    have h2 := Isotopy.signedArea_map A (1, 0) v
    rw [hv] at h1 h2
    simp [signedArea] at h1 h2
    exact Prod.ext (h1.resolve_right h) (h2.resolve_right h)
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := A.toLinearMap) (by simp [Complex.finrank_real_complex])).1 hi⟩

/-- A map of the plane, periodic in the first variable, injective on the core up to the period and
a local diffeomorphism along it, becomes a band when the heights are scaled by a small factor. -/
theorem exists_isBand_thin [RiemannSurface S] {B : ℝ × ℝ → S}
    (hB : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ B) (hper : ∀ s t, B (s + 2 * π, t) = B (s, t))
    (hloc : ∀ s, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ B (s, 0))
    (hinj : ∀ s t, B (s, 0) = B (t, 0) → ∃ k : ℤ, s - t = k * (2 * π)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ κ ∈ Ioc 0 ε, IsBand fun p : ℝ × ℝ => B (p.1, κ * p.2) := by
  have hperZ : ∀ (k : ℤ) s t, B (s + k * (2 * π), t) = B (s, t) := fun k s t =>
    (show Periodic (fun u => B (u, t)) (2 * π) from fun u => hper u t).int_mul k s
  set P : Set ℝ := Icc (-π) π
  have hdiff : ∀ᶠ t : ℝ in 𝓝 0, ∀ a ∈ P,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ B (a, t) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun a _ => ?_
    obtain ⟨Φ, haΦ, hΦ⟩ := hloc a
    filter_upwards [continuous_swap.continuousAt.preimage_mem_nhds (x := ((0 : ℝ), a))
      (Φ.open_source.mem_nhds haΦ)] with z hz using ⟨Φ, hz, hΦ⟩
  have hsep : ∀ᶠ z : ℝ × ℝ in 𝓝 (0, 0), ∀ ab ∈ P ×ˢ P, B (ab.1, z.1) = B (ab.2, z.2) →
      z.1 = z.2 ∧ ∃ k : ℤ, ab.1 - ab.2 = k * (2 * π) := by
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
      fun ab _ => ?_
    by_cases he : B (ab.1, 0) = B (ab.2, 0)
    · obtain ⟨k, hk⟩ := hinj _ _ he
      obtain ⟨W, hW, hWinj⟩ := (hloc ab.1).exists_injOn
      have c1 : ContinuousAt (fun z : (ℝ × ℝ) × ℝ × ℝ => (z.2.1, z.1.1)) ((0, 0), ab) := by
        fun_prop
      have c2 : ContinuousAt (fun z : (ℝ × ℝ) × ℝ × ℝ => (z.2.2 + (k : ℝ) * (2 * π), z.1.2))
          ((0, 0), ab) := by
        fun_prop
      have e : ab.2 + (k : ℝ) * (2 * π) = ab.1 := by linarith
      filter_upwards [c1.preimage_mem_nhds hW, c2.preimage_mem_nhds (by rw [e]; exact hW)]
        with z h1 h2 hz
      have := hWinj h1 h2 (hz.trans (hperZ k _ _).symm)
      simp only [Prod.mk.injEq] at this
      exact ⟨this.2, k, by linarith [this.1]⟩
    · have hne : IsOpen {z : (ℝ × ℝ) × ℝ × ℝ | B (z.2.1, z.1.1) ≠ B (z.2.2, z.1.2)} :=
        isOpen_ne_fun (hB.continuous.comp (by fun_prop)) (hB.continuous.comp (by fun_prop))
      filter_upwards [hne.mem_nhds (x := ((0, 0), ab)) he] with z hz h using absurd h hz
  obtain ⟨ε₁, hε₁, hd⟩ := Metric.eventually_nhds_iff.1 hdiff
  obtain ⟨ε₂, hε₂, hs⟩ := Metric.eventually_nhds_iff.1 hsep
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun κ hκ => ?_⟩
  have hsc : ∀ r : ℝ, |r| < 1 → |κ * r| < min ε₁ ε₂ := fun r hr => by
    rw [abs_mul, abs_of_pos hκ.1]
    exact (mul_lt_of_lt_one_right hκ.1 hr).trans_le hκ.2
  refine ⟨hB.comp (ContDiff.contMDiff (by fun_prop)), fun s t => hper s _, fun p hp => ?_,
    fun p q hp hq h => ?_⟩
  · obtain ⟨m, hm⟩ := exists_int_abs_le_pi p.1
    have he : (fun x : ℝ × ℝ => B (x.1, κ * x.2)) =
        B ∘ fun x : ℝ × ℝ => (x.1 + m * (2 * π), κ * x.2) :=
      funext fun x => (hperZ m _ _).symm
    rw [he]
    refine IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℂ) S ?_
      (hd (y := κ * p.2) (by simpa [Real.dist_eq] using (hsc _ hp).trans_le (min_le_left _ _))
        _ (abs_le.1 hm))
    have hA : HasFDerivAt (fun x : ℝ × ℝ => (x.1 + m * (2 * π), κ * x.2))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (κ • ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
      (hasFDerivAt_fst.add_const _).prodMk (hasFDerivAt_snd.const_smul κ)
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y =>
        (ContDiff.contMDiff (by fun_prop)) y) ?_
    have hb : Bijective ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (κ • ContinuousLinearMap.snd ℝ ℝ ℝ)) :=
      bijective_iff_has_inverse.2 ⟨fun x => (x.1, κ⁻¹ * x.2),
        fun x => by simp [hκ.1.ne'], fun x => by simp [hκ.1.ne']⟩
    rw [mfderiv_eq_fderiv, hA.fderiv]
    exact hb
  · obtain ⟨m, hm⟩ := exists_int_abs_le_pi p.1
    obtain ⟨n, hn⟩ := exists_int_abs_le_pi q.1
    have hz : dist (κ * p.2, κ * q.2) ((0 : ℝ), (0 : ℝ)) < ε₂ := by
      rw [Prod.dist_eq]
      simp only [Real.dist_eq, sub_zero, max_lt_iff]
      exact ⟨(hsc _ hp).trans_le (min_le_right _ _), (hsc _ hq).trans_le (min_le_right _ _)⟩
    obtain ⟨h2, k, hk⟩ := hs hz (p.1 + m * (2 * π), q.1 + n * (2 * π))
      ⟨abs_le.1 hm, abs_le.1 hn⟩ (by simpa only [hperZ] using h)
    exact ⟨mul_left_cancel₀ hκ.1.ne' h2, k - m + n, by push_cast; simp only at hk; linarith⟩

/-- **The band along the longitude.**  A longitude that crosses the band of the meridian along a
radius has a band off a closed set that it misses, which runs through the band of the meridian
along the radii next to that one. -/
theorem exists_isLongBand [CompactSpace S] [RiemannSurface S] {G : ℝ × ℝ → S}
    {c : Circle → S} {s₀ : ℝ} (hG : IsBand G) (hc : IsBandRadius G c s₀) {K : Set S}
    (hK : IsClosed K) (hcK : Disjoint (range c) K) :
    ∃ L κ, IsLongBand G c s₀ κ L ∧ ∀ q : ℝ × ℝ, |q.2| < 1 → L q ∉ K := by
  obtain ⟨hcm, hci, hcd⟩ :=
    (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).1 hc.isSmoothEmbedding
  set γ : ℝ → S := fun θ => c (Circle.exp θ) with hγdef
  have hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ γ := hcm.comp contMDiff_circleExp
  have hper : Periodic γ (2 * π) := fun θ => congrArg c (Circle.periodic_exp θ)
  have hinj : ∀ s t, γ s = γ t → ∃ k : ℤ, s - t = k * (2 * π) := fun s t h => by
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (hci h)
    exact ⟨k, by linarith⟩
  have hne : ∀ s, curveVelocity γ s ≠ 0 := fun s h => by
    have e : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) γ s (1 : ℝ) =
        mfderiv (𝓡 1) 𝓘(ℝ, ℂ) c (Circle.exp s) (Manifold.circleExpVelocity s) :=
      mfderiv_comp_apply s (hcm.mdifferentiableAt (by simp))
        (Manifold.mdifferentiableAt_circleExp s) _
    exact Manifold.circleExpVelocity_ne_zero s
      (hcd (Circle.exp s) ((e.symm.trans h).trans (map_zero _).symm))
  have hvel : ∀ s t, γ s = γ t → curveVelocity γ s = curveVelocity γ t := fun s t h => by
    obtain ⟨k, hk⟩ := hinj s t h
    rw [show s = t + k * (2 * π) by linarith]
    exact (periodic_curveVelocity hγ hper).int_mul k t
  -- coordinates about the radius
  set H : ℂ → S := fun z => G (s₀ + z.re, z.im) with hH
  set U₀ : Set ℂ := Ioo (-2) 2 ×ℂ Ioo (-1) 1 with hU₀
  have hHloc : ∀ z ∈ U₀, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ H z := fun z hz => by
    have hA : HasFDerivAt (fun z : ℂ => (s₀ + z.re, z.im))
        (Complex.reCLM.prod Complex.imCLM) z :=
      (Complex.reCLM.hasFDerivAt.const_add s₀).prodMk Complex.imCLM.hasFDerivAt
    refine IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℂ) S
      (f := fun z : ℂ => (s₀ + z.re, z.im))
      (Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y =>
          (((contDiff_const.add Complex.reCLM.contDiff).prodMk
            Complex.imCLM.contDiff).contMDiff) y) ?_)
      (hG.isLocalDiffeomorphAt _ (abs_lt.2 hz.2))
    rw [mfderiv_eq_fderiv, hA.fderiv]
    exact Complex.equivRealProd.bijective
  have hHinj : InjOn H U₀ := fun z hz w hw h => by
    have := hG.eq_of_abs_lt (p := (s₀ + z.re, z.im)) (q := (s₀ + w.re, w.im))
      (abs_lt.2 hz.2) (abs_lt.2 hw.2) h
      (abs_lt.2 ⟨by linarith [hz.1.1, hw.1.2, Real.pi_gt_three],
        by linarith [hz.1.2, hw.1.1, Real.pi_gt_three]⟩)
    simp only [Prod.mk.injEq, add_right_inj] at this
    exact Complex.ext this.1 this.2
  obtain ⟨e, hes, -, hee⟩ := Manifold.exists_partialDiffeomorph_of_injOn hHloc hHinj
    (isOpen_Ioo.reProdIm isOpen_Ioo)
  have hseg : ∀ θ : ℝ, |θ| < 1 → θ • Complex.I ∈ e.source := fun θ hθ => by
    rw [hes]
    exact ⟨by simp, by simpa using abs_lt.1 hθ⟩
  have heγ : ∀ θ : ℝ, |θ| < 1 → e (θ • Complex.I) = γ θ := fun θ hθ => by
    rw [hee]
    simpa [hH] using (hc.apply_exp θ hθ).symm
  have hzero : ∀ θ ∈ Ioo (-1 : ℝ) 1,
      signedArea (curveVelocity γ θ) (BP.pushField e 1 (γ θ)) ≠ 0 := fun θ hθ h0 => by
    have hm := hseg θ (abs_lt.2 hθ)
    have hl : HasDerivAt (fun t : ℝ => t • Complex.I) Complex.I θ := by
      simpa using (hasDerivAt_id θ).smul_const Complex.I
    have hv : curveVelocity γ θ =
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (θ • Complex.I) : ℂ →L[ℝ] ℂ) Complex.I :=
      (BP.curveVelocity_congr (g := e ∘ fun t : ℝ => t • Complex.I)
        (eventually_of_mem (Ioo_mem_nhds hθ.1 hθ.2) fun t ht => (heγ t (abs_lt.2 ht)).symm)).trans
      (BP.curveVelocity_comp ((e.contMDiffOn_toFun.contMDiffAt
        (e.open_source.mem_nhds hm)).mdifferentiableAt (by simp)) hl)
    obtain ⟨A, hA⟩ : ∃ A : ℂ →L[ℝ] ℂ, A = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (θ • Complex.I) :=
      ⟨_, rfl⟩
    have hy : (BP.pushField e 1 (γ θ) : ℂ) = A 1 := by
      rw [hA, ← heγ θ (abs_lt.2 hθ)]
      exact congrArg (fun w => (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e w : ℂ →L[ℝ] ℂ) (1 : ℂ)) (e.left_inv hm)
    rw [← hA] at hv
    obtain ⟨y, hy'⟩ : ∃ y : ℂ, y = BP.pushField e 1 (γ θ) := ⟨_, rfl⟩
    rw [← hy'] at h0
    obtain ⟨r, hr⟩ := exists_smul_of_signedArea_eq_zero (hne θ) h0
    rw [hy', hy, hv] at hr
    replace hr : A 1 = A (r • Complex.I) := hr.trans (A.map_smul r Complex.I).symm
    have hd : Injective A := by
      rw [hA]
      exact ((show IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e (θ • Complex.I) from
        ⟨e, hm, fun _ _ => rfl⟩).bijective_mfderiv (by simp)).1
    simpa using congrArg Complex.re (hd hr)
  have hneg : ∀ p, (BP.pushField e (-1) p : ℂ) = -(BP.pushField e 1 p : ℂ) := fun p =>
    map_neg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (e.symm p) : ℂ →L[ℝ] ℂ) (1 : ℂ)
  have htar : ∀ θ : ℝ, |θ| < 1 → γ θ ∈ e.target := fun θ hθ =>
    heγ θ hθ ▸ e.map_source (hseg θ hθ)
  obtain ⟨σ, hσ, hσpos⟩ : ∃ σ : ℝ, σ * σ = 1 ∧ ∀ θ ∈ Ioo (-1 : ℝ) 1,
      0 < signedArea (curveVelocity γ θ) (BP.pushField e (σ : ℂ) (γ θ)) := by
    set f : ℂ → ℝ → ℝ := fun v θ => signedArea (curveVelocity γ θ) (BP.pushField e v (γ θ))
    have hint : ∀ v, ∀ θ ∈ Ioo (-1 : ℝ) 1, 0 < f v θ → θ ∈ interior {θ | 0 < f v θ} :=
      fun v θ hθ h => mem_interior_iff_mem_nhds.2 (BP.eventually_signedArea_pos hγ e.open_target
        (BP.contMDiffOn_pushField e v) (htar θ (abs_lt.2 hθ)) h)
    have hf : ∀ θ, f (-1) θ = -f 1 θ := fun θ => by
      simp only [f]
      obtain ⟨y, hy⟩ : ∃ y : ℂ, y = BP.pushField e 1 (γ θ) := ⟨_, rfl⟩
      rw [show (BP.pushField e (-1) (γ θ) : ℂ) = -y by rw [hy]; exact hneg _, ← hy]
      simp [signedArea]
      ring
    have hdis : Disjoint (interior {θ | 0 < f 1 θ}) (interior {θ | 0 < f (-1) θ}) :=
      disjoint_left.2 fun θ h1 h2 => by
        have a : 0 < f 1 θ := interior_subset (s := {θ | 0 < f 1 θ}) h1
        have b : 0 < f (-1) θ := interior_subset (s := {θ | 0 < f (-1) θ}) h2
        rw [hf] at b
        linarith
    rcases isPreconnected_Ioo.subset_or_subset isOpen_interior isOpen_interior hdis
      (fun θ hθ => by
        rcases (hzero θ hθ).lt_or_gt with h | h
        · exact Or.inr (hint _ θ hθ (by rw [hf]; exact neg_pos.2 h))
        · exact Or.inl (hint _ θ hθ h)) with h | h
    · exact ⟨1, by norm_num, fun θ hθ => by
        rw [Complex.ofReal_one]; exact interior_subset (s := {θ | 0 < f 1 θ}) (h hθ)⟩
    · exact ⟨-1, by norm_num, fun θ hθ => by
        rw [Complex.ofReal_neg, Complex.ofReal_one]
        exact interior_subset (s := {θ | 0 < f (-1) θ}) (h hθ)⟩
  -- a field transverse to the longitude, horizontal near the radius
  set box : Set ℂ := Icc (-1) 1 ×ℂ Icc (-(7 / 8)) (7 / 8)
  have hbox : box ⊆ e.source := fun z hz => by
    rw [hes]
    exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩,
      by linarith [hz.2.1], by linarith [hz.2.2]⟩
  obtain ⟨X, hX, hXpos, hXK⟩ := BP.exists_curveField (κ := Unit) (K := fun _ => e '' box)
    (O := fun _ => e.target) (Y := fun _ => BP.pushField e (σ : ℂ)) hγ
    (isCompact_Icc (a := -π) (b := π)) (fun s _ => hne s) (fun s _ t _ => hvel s t)
    (fun _ => ((isCompact_Icc.reProdIm isCompact_Icc).image_of_continuousOn
      (e.contMDiffOn_toFun.continuousOn.mono hbox)).isClosed)
    (fun i j h => absurd (Subsingleton.elim i j) h) (fun _ => e.open_target)
    (fun _ => by rintro _ ⟨z, hz, rfl⟩; exact e.map_source (hbox hz))
    (fun _ => BP.contMDiffOn_pushField e (σ : ℂ))
    (fun _ s _ hs => by
      obtain ⟨z, hz, he⟩ := hs
      rw [hee] at he
      have hz2 : |z.im| < 1 := abs_lt.2 ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩
      obtain ⟨θ, hθ, hθs⟩ := hc.eq_exp (Circle.exp s) (s₀ + z.re, z.im) hz2 he.symm
      have hγs : γ s = γ θ := congrArg c hθs
      rw [hγs, hvel s θ hγs]
      exact hσpos θ (abs_lt.1 hθ))
  obtain ⟨Θ, hΘ, hΘ0, hΘint, -, -, -, huniq⟩ := Manifold.exists_contMDiff_flow hX isCompact_univ
    (fun _ _ => BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, ℂ)))
    (fun p hp => absurd (mem_univ p) hp)
  set B : ℝ × ℝ → S := fun p => Θ (-(σ * p.2)) (γ p.1) with hBdef
  have hB : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ B :=
    hΘ.comp (ContMDiff.prodMk (contDiff_const.mul contDiff_snd).neg.contMDiff
      (hγ.comp contDiff_fst.contMDiff))
  have hB0 : ∀ s, B (s, 0) = γ s := fun s => by simp [hBdef, hΘ0]
  have hloc : ∀ s, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ B (s, 0) := fun s => by
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => hB y) ?_
    have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) B (s, 0) := hB.mdifferentiableAt (by simp)
    obtain ⟨A, hA⟩ : ∃ A : ℝ × ℝ →L[ℝ] ℂ, A = mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) B (s, 0) :=
      ⟨_, rfl⟩
    rw [← hA]
    have hline : ∀ (g : ℝ → ℝ × ℝ) (v : ℝ × ℝ) (t : ℝ), g t = (s, 0) → HasDerivAt g v t →
        curveVelocity (B ∘ g) t = A v := fun g v t hg hgd => by
      have h : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (B ∘ g) t (1 : ℝ) =
          mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) B (g t)
            (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) g t (1 : ℝ)) :=
        mfderiv_comp_apply t (hg.symm ▸ hd) hgd.hasFDerivAt.hasMFDerivAt.mdifferentiableAt _
      rw [hgd.hasFDerivAt.hasMFDerivAt.mfderiv, hg] at h
      exact h.trans (by rw [hA]; exact congrArg _ (one_smul ℝ v))
    have h1 : curveVelocity γ s = A (1, 0) := by
      rw [← hline (fun u => (u, 0)) (1, 0) s rfl ((hasDerivAt_id s).prodMk (hasDerivAt_const s 0))]
      exact congrArg (curveVelocity · s) (funext fun u => (hB0 u).symm)
    obtain ⟨x, hx⟩ : ∃ x : ℂ, x = X (γ s) := ⟨_, rfl⟩
    have h2 : x = A (0, -σ) := by
      rw [← hline (fun u => (s, -σ * u)) (0, -σ) 0 (by simp)
        ((hasDerivAt_const (0 : ℝ) s).prodMk
          (((hasDerivAt_id (0 : ℝ)).const_mul (-σ)).congr_deriv (mul_one _))),
        show (B ∘ fun u => (s, -σ * u)) = fun u => Θ u (γ s) from funext fun u => by
          simp only [comp_apply, hBdef]
          rw [show -(σ * (-σ * u)) = σ * σ * u by ring, hσ, one_mul]]
      obtain ⟨y, hy⟩ : ∃ y : ℂ, y = X (Θ 0 (γ s)) := ⟨_, rfl⟩
      show x = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun u => Θ u (γ s)) 0 (1 : ℝ)
      rw [(hΘint (γ s) 0).mfderiv]
      refine Eq.trans ?_ (one_smul ℝ _).symm
      show x = X (Θ 0 (γ s))
      rw [hΘ0]
      exact hx
    refine bijective_of_signedArea_ne_zero fun h0 => ?_
    obtain ⟨m, hm⟩ := exists_int_abs_le_pi s
    have hp := hXpos _ (abs_le.1 hm)
    rw [hper.int_mul m s, (periodic_curveVelocity hγ hper).int_mul m s] at hp
    have hp' : 0 < signedArea (curveVelocity γ s) x := hx ▸ hp
    rw [h1, h2, Isotopy.signedArea_map, h0, mul_zero] at hp'
    exact lt_irrefl _ hp'
  -- along the radius the band is that of the meridian
  have hseq : ∀ᶠ t : ℝ in 𝓝 0, ∀ a ∈ Icc (-(3 / 4) : ℝ) (3 / 4),
      B (a, t) = G (s₀ - t, a) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun a ha => ?_
    have hU : Ioo (-1 : ℝ) 1 ×ℂ Ioo (-(7 / 8)) (7 / 8) ∈ 𝓝 (a • Complex.I) :=
      (isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds ⟨by simp,
        show (a • Complex.I).im ∈ Ioo (-(7 / 8) : ℝ) (7 / 8) by
          rw [Complex.smul_im, Complex.I_im, smul_eq_mul, mul_one]
          exact ⟨by linarith [ha.1], by linarith [ha.2]⟩⟩
    have hfl := BP.eventually_flow_eq_pushField huniq e (v := (σ : ℂ)) hU
      (fun z hz => hbox ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩)
      (fun z hz => hXK () _ ⟨z, ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩, rfl⟩)
    have hmap : Tendsto (fun z : ℝ × ℝ => (z.2 • Complex.I, -(σ * z.1))) (𝓝 ((0 : ℝ), a))
        (𝓝 (a • Complex.I, 0)) := by
      have hcont : Continuous fun z : ℝ × ℝ => (z.2 • Complex.I, -(σ * z.1)) := by fun_prop
      simpa using hcont.tendsto ((0 : ℝ), a)
    filter_upwards [hmap.eventually hfl, continuous_snd.continuousAt.preimage_mem_nhds
      (x := ((0 : ℝ), a)) (Ioo_mem_nhds (show (-1 : ℝ) < a by linarith [ha.1])
        (show a < 1 by linarith [ha.2]))] with z hz hz1
    show Θ (-(σ * z.1)) (γ z.2) = _
    rw [← heγ z.2 (abs_lt.2 hz1), hz, hee]
    simp only [hH, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, smul_eq_mul, mul_zero,
      mul_one, zero_add, add_zero]
    rw [show -(σ * z.1) * σ = -(σ * σ * z.1) by ring, hσ, one_mul, ← sub_eq_add_neg]
  set M : Set S := G '' (Icc (-π) π ×ˢ Icc (-(1 / 2)) (1 / 2))
  have hM : IsClosed M :=
    ((isCompact_Icc.prod isCompact_Icc).image hG.contMDiff.continuous).isClosed
  have haway : ∀ᶠ t : ℝ in 𝓝 0, ∀ a ∈ Icc (-π) π \ Ioo (-(3 / 4) : ℝ) (3 / 4),
      B (a, t) ∉ M := by
    refine (isCompact_Icc.diff isOpen_Ioo).eventually_forall_of_forall_eventually fun a ha => ?_
    refine (hB.continuous.comp continuous_swap).continuousAt.preimage_mem_nhds
      (hM.isOpen_compl.mem_nhds ?_)
    show B (a, 0) ∉ M
    rw [hB0]
    rintro ⟨p, hp, he⟩
    have hp2 : |p.2| ≤ 1 / 2 := abs_le.2 hp.2
    have hp1 : |p.2| < 1 := hp2.trans_lt (by norm_num)
    obtain ⟨θ, hθ, hθa⟩ := hc.eq_exp (Circle.exp a) p hp1 he.symm
    have e0 : G p = G (s₀, θ) := he.trans ((congrArg c hθa).trans (hc.apply_exp θ hθ))
    have hθ2 : p.2 = θ := (hG.injective p (s₀, θ) hp1 hθ e0).1
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hθa
    have hπ := Real.pi_gt_three
    obtain ⟨b1, b2⟩ := abs_le.1 hp2
    rw [hθ2] at b1 b2
    rcases lt_trichotomy m 0 with h | h | h
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
      nlinarith [ha.1.1]
    · exact ha.2 ⟨by rw [h] at hm; push_cast at hm; linarith,
        by rw [h] at hm; push_cast at hm; linarith⟩
    · have : (1 : ℝ) ≤ m := by exact_mod_cast h
      nlinarith [ha.1.2]
  have hoff : ∀ᶠ t : ℝ in 𝓝 0, ∀ a ∈ Icc (-π) π, B (a, t) ∉ K := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun a _ => ?_
    refine (hB.continuous.comp continuous_swap).continuousAt.preimage_mem_nhds
      (hK.isOpen_compl.mem_nhds ?_)
    show B (a, 0) ∉ K
    rw [hB0]
    exact disjoint_left.1 hcK (mem_range_self _)
  obtain ⟨ε₀, hε₀, hband⟩ := exists_isBand_thin hB (fun s t => congrArg (Θ _) (hper s)) hloc
    fun s t h => hinj s t (by rw [← hB0, ← hB0]; exact h)
  obtain ⟨ε₁, hε₁, hev⟩ := Metric.eventually_nhds_iff.1 (hseq.and (haway.and hoff))
  set κ := min (min ε₀ ε₁) 1
  have hκ : 0 < κ := lt_min (lt_min hε₀ hε₁) one_pos
  have hsmall : ∀ r : ℝ, |r| < 1 → dist (κ * r) 0 < ε₁ := fun r hr => by
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos hκ]
    exact (mul_lt_of_lt_one_right hκ hr).trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hrep : ∀ (m : ℤ) s t, B (s + m * (2 * π), t) = B (s, t) := fun m s t =>
    congrArg (Θ _) (hper.int_mul m s)
  refine ⟨fun p => B (p.1, κ * p.2), κ, ⟨hband κ ⟨hκ, (min_le_left _ _).trans (min_le_left _ _)⟩,
    hκ, min_le_right _ _, fun θ => by simp only [mul_zero]; exact hB0 θ, fun θ r hθ hr =>
      (hev (hsmall r hr)).1 θ (abs_le.1 hθ.le), fun p q hp hq he => ?_⟩, fun q hq => ?_⟩
  · obtain ⟨m, hm⟩ := exists_int_abs_le_pi q.1
    refine ⟨m, ?_⟩
    obtain ⟨e1, e2, -⟩ := hev (hsmall _ hq)
    rcases lt_or_ge |q.1 + m * (2 * π)| (3 / 4) with h | h
    · have := e1 _ (abs_le.1 h.le)
      rw [hrep] at this
      obtain ⟨h2, -⟩ := hG.injective _ p (h.trans (by norm_num) : |(_, q.1 + m * (2 * π)).2| < 1)
        (hp.trans_lt (by norm_num)) (this.symm.trans he)
      simp only at h2
      rw [h2]
      exact hp
    · obtain ⟨k, hk⟩ := exists_int_abs_le_pi p.1
      refine absurd ?_ (e2 _ ⟨abs_le.1 hm, fun h' => (abs_lt.2 h').not_ge h⟩)
      rw [hrep, he, ← hG.periodic_int k p.1 p.2]
      exact ⟨(p.1 + k * (2 * π), p.2), ⟨abs_le.1 hk, abs_le.1 hp⟩, rfl⟩
  · obtain ⟨m, hm⟩ := exists_int_abs_le_pi q.1
    have := (hev (hsmall _ hq)).2.2 _ (abs_le.1 hm)
    rwa [hrep] at this

end FloerAnalysis.Surgery
