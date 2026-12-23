/-
Holomorphic discs across the cylinder over a closed orbit.
-/
import Canon.Lemmas.EmbeddedContact.Ends.GradientBound
import Canon.Lemmas.EmbeddedContact.ManyValued.HolomorphicDiscs
import Canon.Lemmas.EmbeddedContact.SheetedEnd.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Fibred tubes

Through the points of a closed orbit there are holomorphic discs across the cylinder over the orbit.
They give coordinates in which the planes across this cylinder are complex lines.

## Main results

* `EmbeddedContact.Ends.exists_discs`: these discs.
* `EmbeddedContact.Ends.IsTubeStructure.exists_isFibredTube`: the coordinates.
-/

open Complex Metric Set
open scoped ContDiff Topology

noncomputable section

namespace EmbeddedContact.Ends

variable {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ}

/-- **Holomorphic discs** across the cylinder over a closed orbit. -/
theorem exists_discs (hK : ContDiff ℝ ∞ K) (hp : ∀ θ w, K (θ + 1, w) = K (θ, w))
    (hKK : ∀ p v, K p (K p v) = -v) (h0 : ∀ θ v, K (θ, 0) v = (-v.2.1, v.1, I * v.2.2)) :
    ∃ r > 0, ∃ G : ℝ × ℂ → ℝ × ℝ × ℂ, ContDiffOn ℝ ∞ G (univ ×ˢ ball 0 r) ∧
      (∀ θ z, G (θ + 1, z) = G (θ, z) + (0, 1, 0)) ∧ (∀ θ, G (θ, 0) = (0, θ, 0)) ∧
      (∀ θ h, fderiv ℝ G (θ, 0) (0, h) = (0, 0, h)) ∧ ∀ θ z h, ‖z‖ < r →
        fderiv ℝ G (θ, z) (0, I * h) = K (G (θ, z)).2 (fderiv ℝ G (θ, z) (0, h)) := by
  let e : (ℂ × ℂ) ≃L[ℝ] (ℝ × ℝ × ℂ) := (equivRealProdCLM.prodCongr (.refl ℝ ℂ)).trans
    (.prodAssoc ℝ ℝ ℝ ℂ)
  have he : ∀ u, e u = (u.1.re, u.1.im, u.2) := fun u => rfl
  let J : ℝ × ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ := fun q =>
    (e.symm : (ℝ × ℝ × ℂ) →L[ℝ] (ℂ × ℂ)) ∘L K (q.1 + (e q.2).2.1, (e q.2).2.2) ∘L
      (e : (ℂ × ℂ) →L[ℝ] (ℝ × ℝ × ℂ))
  have hJ : ContDiff ℝ ∞ J := contDiff_const.clm_comp ((hK.comp (by fun_prop)).clm_comp
    contDiff_const)
  obtain ⟨r, hr, D, hD, hDp, -, hD'⟩ := exists_holomorphicDiscs_periodic (J := J) hJ.contDiffOn
    (fun t p => by
      simp only [J, add_right_comm t 1, hp]) fun t u => by
    refine (e.symm_apply_eq).2 ?_
    show K (t + 0, 0) (u.1.re, u.1.im, u.2) = ((I * u.1).re, (I * u.1).im, I * u.2)
    rw [add_zero, h0]
    simp
  have hr0 : ‖(0 : ℂ)‖ < r := by rwa [norm_zero]
  let c : ℝ × ℂ → ℝ × ℂ × ℂ × ℂ := fun p => (p.1, 0, 0, p.2)
  have hc : MapsTo c (univ ×ˢ ball 0 r) (univ ×ˢ ball 0 r) := fun p hp => by
    refine ⟨mem_univ _, mem_ball_zero_iff.2 (max_lt hr0 (max_lt hr0 (mem_ball_zero_iff.1 hp.2)))⟩
  have hG : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => ((0, p.1, 0) : ℝ × ℝ × ℂ) + e (D (c p)))
      (univ ×ˢ ball 0 r) :=
    (ContDiff.contDiffOn (by fun_prop)).add (e.contDiff.comp_contDiffOn
      (hD.comp (ContDiff.contDiffOn (by fun_prop)) hc))
  -- the derivatives of the discs
  have hd : ∀ θ z h, ‖z‖ < r → fderiv ℝ (fun p : ℝ × ℂ => ((0, p.1, 0) : ℝ × ℝ × ℂ) + e (D (c p)))
      (θ, z) (0, h) = e (fderiv ℝ (fun z => D (θ, 0, 0, z)) z h) := fun θ z h hz => by
    have h1 := ((hG.contDiffAt ((isOpen_univ.prod isOpen_ball).mem_nhds
      (⟨mem_univ θ, mem_ball_zero_iff.2 hz⟩ : (θ, z) ∈ univ ×ˢ ball 0 r))).differentiableAt
        (by simp)).hasFDerivAt
    have h2 : HasFDerivAt (fun z : ℂ => (θ, z)) (ContinuousLinearMap.inr ℝ ℝ ℂ) z :=
      (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
    have h3 : HasFDerivAt (fun z => D (θ, 0, 0, z)) (fderiv ℝ (fun z => D (θ, 0, 0, z)) z) z :=
      ((hD.contDiffAt ((isOpen_univ.prod isOpen_ball).mem_nhds (hc (x := (θ, z))
        ⟨mem_univ θ, mem_ball_zero_iff.2 hz⟩))).comp (f := fun z : ℂ => (θ, (0 : ℂ), (0 : ℂ), z)) z
          (ContDiff.contDiffAt (by fun_prop))).differentiableAt (by simp) |>.hasFDerivAt
    have h4 : HasFDerivAt (fun z => ((0, θ, 0) : ℝ × ℝ × ℂ) + e (D (θ, 0, 0, z))) _ z :=
      (e.hasFDerivAt.comp z h3).const_add (0, θ, 0)
    exact DFunLike.congr_fun ((h1.comp z h2).unique h4) h
  have hI : ∀ θ z, ‖z‖ < r → e (fderiv ℝ (fun z => D (θ, 0, 0, z)) z I) =
      K (((0, θ, 0) : ℝ × ℝ × ℂ) + e (D (θ, 0, 0, z))).2
        (e (fderiv ℝ (fun z => D (θ, 0, 0, z)) z 1)) := fun θ z hz => by
    rw [(hD' θ 0 0 hr0 hr0).2.2 z hz]
    rw [show (((0, θ, 0) : ℝ × ℝ × ℂ) + e (D (θ, 0, 0, z))).2 = (θ + (e (D (θ, 0, 0, z))).2.1,
      (e (D (θ, 0, 0, z))).2.2) from Prod.ext rfl (zero_add _)]
    exact e.apply_symm_apply _
  have hri : ∀ h : ℂ, h = h.re • 1 + h.im • I := fun h => by simp [re_add_im]
  refine ⟨r, hr, _, hG, fun θ z => ?_, fun θ => ?_, fun θ h => ?_, fun θ z h hz => ?_⟩
  · show ((0, θ + 1, 0) : ℝ × ℝ × ℂ) + e (D (θ + 1, 0, 0, z)) =
      (0, θ, 0) + e (D (θ, 0, 0, z)) + (0, 1, 0)
    rw [hDp, add_right_comm]
    simp
  · show ((0, θ, 0) : ℝ × ℝ × ℂ) + e (D (θ, 0, 0, 0)) = _
    rw [(hD' θ 0 0 hr0 hr0).1]
    exact (congrArg _ (map_zero e)).trans (add_zero _)
  · have h1 := hI θ 0 hr0
    rw [(hD' θ 0 0 hr0 hr0).1, (hD' θ 0 0 hr0 hr0).2.1,
      show (((0, θ, 0) : ℝ × ℝ × ℂ) + e (0, 0)).2 = (θ, 0) by simp [he],
      show e ((0, 1) : ℂ × ℂ) = (0, 0, 1) by simp [he], h0] at h1
    rw [hd θ 0 h hr0]
    nth_rw 1 [hri h]
    rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul, h1, (hD' θ 0 0 hr0 hr0).2.1]
    simp [he, re_add_im]
  · rw [hd θ z _ hz, hd θ z _ hz]
    have h1 : I * h = h.re • I - h.im • 1 := Complex.ext (by simp) (by simp)
    have h2 := hKK (((0, θ, 0) : ℝ × ℝ × ℂ) + e (D (θ, 0, 0, z))).2
    show _ = K (((0, θ, 0) : ℝ × ℝ × ℂ) + e (D (θ, 0, 0, z))).2 _
    nth_rw 2 [hri h]
    rw [h1]
    simp only [map_add, map_neg, map_smul, hI θ z hz, h2, smul_neg, sub_eq_add_neg]

/-- The differential of the map `(s, p) ↦ (s, 0, 0) + G p`. -/
def discsDeriv (G : ℝ × ℂ → ℝ × ℝ × ℂ) (p : ℝ × ℂ) : ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ :=
  .inl ℝ ℝ (ℝ × ℂ) ∘L .fst ℝ ℝ (ℝ × ℂ) + fderiv ℝ G p ∘L .snd ℝ ℝ (ℝ × ℂ)

/-- The value of this differential. -/
theorem discsDeriv_apply (G : ℝ × ℂ → ℝ × ℝ × ℂ) (p : ℝ × ℂ) (v : ℝ × ℝ × ℂ) :
    discsDeriv G p v = (v.1, 0, 0) + fderiv ℝ G p v.2 := rfl

/-- **Fibred tubes**: holomorphic discs across the cylinder over a closed orbit. -/
theorem IsTubeStructure.exists_isFibredTube (hK : IsTubeStructure K) :
    ∃ (K' : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ) (G : ℝ × ℂ → ℝ × ℝ × ℂ) (r : ℝ), 0 < r ∧
      IsFibredTube K' ∧ normalTerm K' = normalTerm K ∧ ContDiff ℝ ∞ G ∧
      (∀ θ z, G (θ + 1, z) = G (θ, z) + (0, 1, 0)) ∧ (∀ θ, G (θ, 0) = (0, θ, 0)) ∧
      (∀ θ h, fderiv ℝ G (θ, 0) (0, h) = (0, 0, h)) ∧ ∀ θ z v, ‖z‖ < r →
        K (G (θ, z)).2 ((v.1, 0, 0) + fderiv ℝ G (θ, z) v.2) =
          ((K' (θ, z) v).1, 0, 0) + fderiv ℝ G (θ, z) (K' (θ, z) v).2 := by
  obtain ⟨r, hr, G, hG, hGp, hG0, hGd, hGJ⟩ :=
    exists_discs hK.contDiff hK.periodic hK.apply_apply hK.apply_zero
  have hr0 : ‖(0 : ℂ)‖ < r := by rwa [norm_zero]
  have hGc : ∀ p : ℝ × ℂ, ‖p.2‖ < r → ContDiffAt ℝ ∞ G p := fun p hp => hG.contDiffAt
    ((isOpen_univ.prod isOpen_ball).mem_nhds ⟨mem_univ _, mem_ball_zero_iff.2 hp⟩)
  have hDc : ∀ p : ℝ × ℂ, ‖p.2‖ < r → ContDiffAt ℝ ∞ (discsDeriv G) p := fun p hp =>
    contDiffAt_const.add (((hGc p hp).fderiv_right (m := ∞) (by simp)).clm_comp contDiffAt_const)
  have hDp : ∀ θ z, discsDeriv G (θ + 1, z) = discsDeriv G (θ, z) := fun θ z => by
    have h1 : fderiv ℝ G (θ + 1, z) = fderiv ℝ (fun p => G (p + (1, 0))) (θ, z) := by
      rw [fderiv_comp_add_right]
      simp
    have h2 : (fun p : ℝ × ℂ => G (p + (1, 0))) = fun p => G p + (0, 1, 0) := funext fun p => by
      rw [show p + ((1 : ℝ), (0 : ℂ)) = (p.1 + 1, p.2) from Prod.ext rfl (add_zero _), hGp]
    rw [discsDeriv, h1, h2, fderiv_add_const, discsDeriv]
  have hD0 : ∀ θ, discsDeriv G (θ, 0) = .id ℝ (ℝ × ℝ × ℂ) := fun θ => by
    refine ContinuousLinearMap.ext fun v => ?_
    have h1 : HasFDerivAt (fun θ : ℝ => G (θ, 0)) _ θ := HasFDerivAt.comp
      (f := fun θ : ℝ => (θ, (0 : ℂ))) θ ((hGc (θ, 0) hr0).differentiableAt (by simp)).hasFDerivAt
      ((hasFDerivAt_id θ).prodMk (hasFDerivAt_const _ _))
    have h2 : HasFDerivAt (fun θ : ℝ => ((0, θ, 0) : ℝ × ℝ × ℂ)) _ θ :=
      (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℂ) ∘L ContinuousLinearMap.inl ℝ ℝ ℂ).hasFDerivAt
    simp only [hG0] at h1
    have h3 : fderiv ℝ G (θ, 0) (v.2.1, 0) = (0, v.2.1, 0) :=
      DFunLike.congr_fun (h1.unique h2) v.2.1
    have h4 : v.2 = (v.2.1, 0) + (0, v.2.2) := by simp
    rw [discsDeriv_apply, h4, map_add, h3, hGd]
    exact Prod.ext (by simp) (Prod.ext (by simp) (by simp))
  obtain ⟨r₁, hr₁, hr₁r, hinv⟩ : ∃ r₁ > 0, r₁ ≤ r ∧ ∀ θ z, ‖z‖ < r₁ →
      (discsDeriv G (θ, z)).IsInvertible := by
    have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ θ ∈ Icc (0 : ℝ) 1, (discsDeriv G (θ, z)).IsInvertible := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun θ _ => ?_
      have h2 := ContinuousLinearEquiv.nhds (.refl ℝ (ℝ × ℝ × ℂ))
      rw [show ((ContinuousLinearEquiv.refl ℝ (ℝ × ℝ × ℂ) : (ℝ × ℝ × ℂ) ≃L[ℝ] (ℝ × ℝ × ℂ)) :
        ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ) = discsDeriv G (θ, 0) from (hD0 θ).symm] at h2
      exact ContinuousAt.comp (f := fun x : ℂ × ℝ => (x.2, x.1)) (x := (0, θ))
        (hDc (θ, 0) hr0).continuousAt (by fun_prop) |>.eventually h2
    obtain ⟨r₁, hr₁, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
    refine ⟨min r₁ r, lt_min hr₁ hr, min_le_right _ _, fun θ z hz => ?_⟩
    have h3 : Function.Periodic (fun θ => discsDeriv G (θ, z)) 1 := fun θ => hDp θ z
    have h4 := h3.sub_zsmul_eq ⌊θ⌋ (x := θ)
    rw [zsmul_one] at h4
    have h5 := h2 z (mem_ball_zero_iff.2 (hz.trans_le (min_le_left _ _))) (Int.fract θ)
      ⟨Int.fract_nonneg θ, (Int.fract_lt_one θ).le⟩
    rwa [Int.fract, h4] at h5
  -- the structure in the coordinates
  let K₀ : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ := fun p =>
    (discsDeriv G p).inverse ∘L K (G p).2 ∘L discsDeriv G p
  have hK₀ : ∀ p : ℝ × ℂ, ‖p.2‖ < r₁ → ∀ v,
      discsDeriv G p (K₀ p v) = K (G p).2 (discsDeriv G p v) := fun p hp v =>
    (hinv p.1 p.2 hp).self_apply_inverse _
  have hK₀c : ∀ p : ℝ × ℂ, ‖p.2‖ < r₁ → ContDiffAt ℝ ∞ K₀ p := fun p hp =>
    ((hinv p.1 p.2 hp).contDiffAt_map_inverse.comp p (hDc p (hp.trans_le hr₁r))).clm_comp
      ((hK.contDiff.contDiffAt.comp p (hGc p (hp.trans_le hr₁r)).snd).clm_comp
        (hDc p (hp.trans_le hr₁r)))
  have hK₀0 : ∀ θ, K₀ (θ, 0) = K (θ, 0) := fun θ => by
    refine ContinuousLinearMap.ext fun v => ?_
    have h1 := hK₀ (θ, 0) (by rwa [norm_zero]) v
    rwa [hD0, hG0] at h1
  have hK₀p : ∀ θ z, K₀ (θ + 1, z) = K₀ (θ, z) := fun θ z => by
    simp only [K₀, hDp, hGp]
    rw [show (G (θ, z) + ((0, 1, 0) : ℝ × ℝ × ℂ)).2 = ((G (θ, z)).2.1 + 1, (G (θ, z)).2.2) from
      Prod.ext rfl (add_zero _), hK.periodic]
  -- the cut-off
  let ρ : ContDiffBump (0 : ℂ) := ⟨r₁ / 4, r₁ / 2, by positivity, by linarith⟩
  let m : ℝ × ℂ → ℝ × ℂ := fun p => (p.1, ρ p.2 • p.2)
  have hm : ContDiff ℝ ∞ m := contDiff_fst.prodMk ((ρ.contDiff.comp contDiff_snd).smul contDiff_snd)
  have hmr : ∀ p, ‖(m p).2‖ < r₁ := fun p => by
    show ‖ρ p.2 • p.2‖ < r₁
    rcases lt_or_ge ‖p.2‖ (r₁ / 2) with h | h
    · rw [norm_smul, Real.norm_of_nonneg ρ.nonneg]
      exact (mul_le_of_le_one_left (norm_nonneg _) ρ.le_one).trans_lt
          (h.trans_le (half_le_self hr₁.le))
    · rwa [ρ.zero_of_le_dist (by rwa [dist_zero_right]), zero_smul, norm_zero]
  have hm1 : ∀ p : ℝ × ℂ, ‖p.2‖ < r₁ / 4 → m =ᶠ[𝓝 p] id := fun p hp => by
    filter_upwards [(continuous_snd.norm.tendsto p).eventually (gt_mem_nhds hp)] with q hq
    refine Prod.ext rfl ?_
    show ρ q.2 • q.2 = q.2
    rw [ρ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hq.le), one_smul]
  have hGm : ∀ p : ℝ × ℂ, ‖p.2‖ < r₁ / 4 → fderiv ℝ (fun p => G (m p)) p = fderiv ℝ G p :=
    fun p hp => ((hm1 p hp).fun_comp G).fderiv_eq
  have hm0 : ∀ θ, m (θ, 0) = (θ, 0) := fun θ => Prod.ext rfl (smul_zero _)
  have hnt : normalTerm (fun p => K₀ (m p)) = normalTerm K := by
    refine funext fun θ => ContinuousLinearMap.ext fun h => congrArg (fun v => v.2.2)
      (?_ : fderiv ℝ (fun p => K₀ (m p)) (θ, 0) (0, h) (0, 1, 0) =
        fderiv ℝ K (θ, 0) (0, h) (0, 1, 0))
    have h0 : fderiv ℝ (fun p => K₀ (m p)) (θ, 0) = fderiv ℝ K₀ (θ, 0) :=
      ((hm1 (θ, 0) (by rw [norm_zero]; positivity)).fun_comp K₀).fderiv_eq
    rw [h0]
    have hr10 : ‖(0 : ℂ)‖ < r₁ := by rwa [norm_zero]
    have d1 := ((hDc (θ, 0) hr0).differentiableAt (by simp)).hasFDerivAt
    have d2 := ((hK₀c (θ, 0) hr10).differentiableAt (by simp)).hasFDerivAt
    have d3 := ((hGc (θ, 0) hr0).differentiableAt (by simp)).hasFDerivAt
    have d4 : HasFDerivAt K (fderiv ℝ K (θ, 0)) (G (θ, 0)).2 := by
      rw [hG0]
      exact (hK.contDiff.differentiable (by simp) _).hasFDerivAt
    have e1 := d1.clm_apply (d2.clm_apply (hasFDerivAt_const ((0, 1, 0) : ℝ × ℝ × ℂ) (θ, 0)))
    have e2 := (d4.comp (θ, (0 : ℂ)) d3.snd).clm_apply
      (d1.clm_apply (hasFDerivAt_const ((0, 1, 0) : ℝ × ℝ × ℂ) (θ, 0)))
    have e3 := DFunLike.congr_fun (e1.unique (e2.congr_of_eventuallyEq (by
      filter_upwards [(continuous_snd.norm.tendsto (θ, (0 : ℂ))).eventually
        (gt_mem_nhds hr10)] with p hp
      exact hK₀ p hp _))) (0, h)
    -- the derivative of the differential does not contribute
    have f1 : ∀ a : ℝ, fderiv ℝ (discsDeriv G) (θ, 0) (0, h) (a, 0, 0) = 0 := fun a => by
      have g1 := d1.clm_apply (hasFDerivAt_const ((a, 0, 0) : ℝ × ℝ × ℂ) (θ, 0))
      have g2 : (fun p => discsDeriv G p (a, 0, 0)) = fun _ => (a, 0, 0) := funext fun p => by
        rw [discsDeriv_apply]
        exact (congrArg _ (map_zero _)).trans (add_zero _)
      rw [g2] at g1
      simpa using DFunLike.congr_fun (g1.unique (hasFDerivAt_const _ _)) (0, h)
    have f2 : fderiv ℝ (discsDeriv G) (θ, 0) (0, h) (0, 1, 0) = 0 := by
      have d5 := (((hGc (θ, 0) hr0).fderiv_right (m := ∞) (by simp)).differentiableAt
        (by simp)).hasFDerivAt
      have g1 := d1.clm_apply (hasFDerivAt_const ((0, 1, 0) : ℝ × ℝ × ℂ) (θ, 0))
      have g2 := d5.clm_apply (hasFDerivAt_const ((1, 0) : ℝ × ℂ) (θ, 0))
      have g3 : (fun p => discsDeriv G p (0, 1, 0)) = fun p => fderiv ℝ G p (1, 0) :=
        funext fun p => zero_add _
      have g4 : IsSymmSndFDerivAt ℝ G (θ, 0) := ((hGc (θ, 0) hr0).of_le
        (WithTop.coe_le_coe.2 le_top : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ∞)).isSymmSndFDerivAt (by simp)
      have g5 : HasFDerivAt (fun θ : ℝ => fderiv ℝ G (θ, 0) (0, h)) _ θ :=
        (HasFDerivAt.comp (f := fun θ : ℝ => (θ, (0 : ℂ))) θ d5
          (ContinuousLinearMap.inl ℝ ℝ ℂ).hasFDerivAt).clm_apply (hasFDerivAt_const (0, h) θ)
      simp only [hGd] at g5
      have g6 := DFunLike.congr_fun (g5.unique (hasFDerivAt_const _ _)) 1
      rw [g3] at g1
      have g7 := DFunLike.congr_fun (g1.unique g2) (0, h)
      have g8 : fderiv ℝ (discsDeriv G) (θ, 0) (0, h) (0, 1, 0) =
          fderiv ℝ (fderiv ℝ G) (θ, 0) (0, h) (1, 0) := by simpa using g7
      rw [g8, g4]
      simpa using g6
    have f3 : K₀ (θ, 0) (0, 1, 0) = (-1, 0, 0) := by
      simp [hK₀0, hK.apply_zero]
    simpa [f1, f2, f3, hD0, hG0, hGd] using e3
  refine ⟨fun p => K₀ (m p), fun p => G (m p), r₁ / 4, by positivity,
    ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, hnt, ?_, ?_, ?_, ?_, ?_⟩
  · exact contDiff_iff_contDiffAt.2 fun p => (hK₀c _ (hmr p)).comp p hm.contDiffAt
  · exact fun θ w => hK₀p θ _
  · intro p v
    refine (hinv (m p).1 (m p).2 (hmr p)).injective ?_
    show discsDeriv G (m p) _ = discsDeriv G (m p) _
    rw [hK₀ _ (hmr p), hK₀ _ (hmr p), hK.apply_apply, map_neg]
  · intro θ
    show K₀ (m (θ, 0)) _ = _
    rw [hm0, hK₀0, hK.apply_height]
  · intro θ h
    show K₀ (m (θ, 0)) _ = _
    rw [hm0, hK₀0, hK.apply_normal]
  · rw [hnt]
    exact hK.isSymmetricLoop
  · intro p h
    refine (hinv (m p).1 (m p).2 (hmr p)).injective ?_
    have h1 := hK₀ _ (hmr p) (0, 0, h)
    have h2 : ∀ h : ℂ, discsDeriv G (m p) (0, 0, h) = fderiv ℝ G (m p) (0, h) := fun h =>
      zero_add _
    rw [h2, ← hGJ _ _ _ ((hmr p).trans_le hr₁r)] at h1
    exact h1.trans (h2 _).symm
  · exact contDiff_iff_contDiffAt.2 fun p => (hGc _ ((hmr p).trans_le hr₁r)).comp p hm.contDiffAt
  · exact fun θ z => hGp θ _
  · intro θ
    show G (m (θ, 0)) = _
    rw [hm0, hG0]
  · intro θ h
    rw [hGm (θ, 0) (by rw [norm_zero]; positivity), hGd]
  · intro θ z v hz
    rw [hGm (θ, z) hz]
    have h1 : m (θ, z) = (θ, z) := (hm1 (θ, z) hz).self_of_nhds
    simp only [h1]
    exact (hK₀ (θ, z) (hz.trans_le (div_le_self hr₁.le (by norm_num))) v).symm

end EmbeddedContact.Ends
