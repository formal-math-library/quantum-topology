/-
Discs that are changed to planes near the axis of a tube.
-/
import Canon.Lemmas.Analysis.LipschitzPerturbation
import Canon.Lemmas.EmbeddedContact.Flat.CutDisc
import Canon.Lemmas.EmbeddedContact.Flat.TubeInverse

/-!
# Discs that are planes near the axis

Holomorphic discs across a closed orbit, orthogonal to it, are tangent to the planes of the tube.
We change them to the planes themselves for `‖z‖ ≤ δ`.  The new discs fill the tube as well: the
points on them are `p + v p`, where `v` has a small derivative, and this map has an inverse.

## Main definitions

* `EmbeddedContact.Flat.flatDisc G δ`: the new discs.
* `EmbeddedContact.Flat.discDeriv k δ`: their derivative.
* `EmbeddedContact.Flat.discShift k δ`: the map `v`.

## Main results

* `EmbeddedContact.Flat.exists_norm_flatDisc_sub_le`: the new discs are near the old ones.
* `EmbeddedContact.Flat.exists_discInverse`: the inverse of the map `p ↦ p + v p`.
* `EmbeddedContact.Flat.isTubeFamily_discDeriv`: the derivative of the discs as a function on the
  tube.
-/

open Complex Filter Topology
open scoped ContDiff

noncomputable section

namespace EmbeddedContact.Flat

variable {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {T r r' C C' δ : ℝ} {G k : ℝ × ℂ → ℝ × ℝ × ℂ}

theorem HasNormalDiscs.mono (h : HasNormalDiscs K T r C G) (hr : r' ≤ r) (hC : C ≤ C') :
    HasNormalDiscs K T r' C' G :=
  { h with
    norm_le := fun p hp => (h.norm_le p (hp.trans_le hr)).trans hC
    apply_fderiv := fun p w hp => h.apply_fderiv p w (hp.trans_le hr) }

/-- The difference between the discs and the planes. -/
theorem HasNormalDiscs.sub (hG : HasNormalDiscs K T r C G) :
    ContDiff ℝ ∞ (fun p => G p - (0, p)) ∧
      (∀ t z, G (t + T, z) - (0, t + T, z) = G (t, z) - (0, t, z)) ∧
      (∀ t, G (t, 0) - (0, t, 0) = 0) ∧ ∀ t, fderiv ℝ (fun p => G p - (0, p)) (t, 0) = 0 := by
  refine ⟨hG.contDiff.sub (by fun_prop), fun t z => ?_, fun t => ?_, fun t => ?_⟩
  · rw [hG.periodic, sub_eq_sub_iff_add_eq_add, add_assoc]
    simp [add_comm]
  · rw [hG.apply_zero, sub_self]
  · have h1 : HasFDerivAt (fun p : ℝ × ℂ => ((0 : ℝ), p)) (.inr ℝ ℝ (ℝ × ℂ)) (t, 0) :=
      (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℂ)).hasFDerivAt
    have h2 := (hG.contDiff.differentiable (by simp) (t, 0)).hasFDerivAt
    rw [(h2.fun_sub h1).fderiv, sub_eq_zero]
    have h3 : fderiv ℝ G (t, 0) (1, 0) = (0, 1, 0) := by
      have h3 := h2.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℂ)))
      have h4 : HasDerivAt (fun t : ℝ => ((0 : ℝ), t, (0 : ℂ))) (0, 1, 0) t :=
        (hasDerivAt_const t 0).prodMk ((hasDerivAt_id t).prodMk (hasDerivAt_const t 0))
      exact h3.unique (h4.congr_of_eventuallyEq (.of_forall hG.apply_zero))
    refine ContinuousLinearMap.ext fun u => ?_
    have h4 : u = u.1 • (1, 0) + (0, u.2) := Prod.ext (by simp) (by simp)
    rw [h4, map_add, map_smul, h3, hG.fderiv_zero]
    simp

/-- The discs that are planes near the axis. -/
def flatDisc (G : ℝ × ℂ → ℝ × ℝ × ℂ) (δ : ℝ) (p : ℝ × ℂ) : ℝ × ℝ × ℂ :=
  (0, p) + cutDisc (fun q => G q - (0, q)) δ p

theorem flatDisc_eq (hδ : 0 < δ) {p : ℝ × ℂ} (hp : 3 * δ ^ 2 ≤ ‖p.2‖ ^ 2) :
    flatDisc G δ p = G p := by
  rw [flatDisc, cutDisc_eq_of_le hδ hp, add_sub_cancel]

theorem flatDisc_eventuallyEq (hδ : 0 < δ) {p : ℝ × ℂ} (hp : 3 * δ ^ 2 < ‖p.2‖ ^ 2) :
    flatDisc G δ =ᶠ[𝓝 p] G := by
  filter_upwards [(isOpen_lt continuous_const (continuous_snd.norm.pow 2)).mem_nhds hp] with q hq
  exact flatDisc_eq hδ (le_of_lt hq)

theorem flatDisc_eq_of_le (hδ : 0 < δ) {p : ℝ × ℂ} (hp : ‖p.2‖ ≤ δ) : flatDisc G δ p = (0, p) := by
  rw [flatDisc, cutDisc_eq_zero hδ hp, add_zero]

theorem hasNormalDiscs_flatDisc (hG : HasNormalDiscs K T r C G)
    {K' : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} (hδ : 0 < δ)
    (hC : ∀ p : ℝ × ℂ, ‖p.2‖ < r' → ‖fderiv ℝ (fderiv ℝ (flatDisc G δ)) p‖ ≤ C')
    (hK' : ∀ (p : ℝ × ℂ) (w : ℂ), ‖p.2‖ < r' → K' (flatDisc G δ p).2
      (fderiv ℝ (flatDisc G δ) p (0, w)) = fderiv ℝ (flatDisc G δ) p (0, I * w)) :
    HasNormalDiscs K' T r' C' (flatDisc G δ) := by
  obtain ⟨hg, hgp, -⟩ := hG.sub
  refine ⟨ContDiff.add (by fun_prop) (contDiff_cutDisc hg δ), fun t z => ?_, fun t => ?_,
    fun t w => ?_, hC, hK'⟩
  · simp only [flatDisc, cutDisc, hgp]
    rw [add_right_comm]
    simp
  · exact flatDisc_eq_of_le hδ (by simpa using hδ.le)
  · have h1 : flatDisc G δ =ᶠ[𝓝 (t, 0)] fun p => ContinuousLinearMap.inr ℝ ℝ (ℝ × ℂ) p := by
      filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds
        (show ‖((t, 0) : ℝ × ℂ).2‖ < δ by simpa using hδ)] with p hp
      exact flatDisc_eq_of_le hδ (le_of_lt hp)
    rw [h1.fderiv_eq, ContinuousLinearMap.fderiv]
    rfl

/-- The derivative of the discs that are planes near the axis. -/
def discDeriv (k : ℝ × ℂ → ℝ × ℝ × ℂ) (δ : ℝ) (p : ℝ × ℂ) : ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ :=
  ContinuousLinearMap.inr ℝ ℝ (ℝ × ℂ) + fderiv ℝ (cutDisc k δ) p

theorem fderiv_flatDisc (hG : ContDiff ℝ ∞ G) (δ : ℝ) (p : ℝ × ℂ) :
    fderiv ℝ (flatDisc G δ) p = discDeriv (fun q => G q - (0, q)) δ p := by
  have h1 : HasFDerivAt (fun p : ℝ × ℂ => ((0 : ℝ), p)) (.inr ℝ ℝ (ℝ × ℂ)) p :=
    (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℂ)).hasFDerivAt
  have h2 : ContDiff ℝ ∞ fun q => G q - (0, q) := hG.sub (by fun_prop)
  exact (h1.add ((contDiff_cutDisc h2 δ).differentiable (by simp) p).hasFDerivAt).fderiv

/-- The discs are near the old ones. -/
theorem exists_norm_flatDisc_sub_le (hT : 0 < T) (hG : HasNormalDiscs K T r C G) :
    ∃ C', ∀ᶠ δ in 𝓝[>] (0 : ℝ), (∀ p, ‖flatDisc G δ p - G p‖ ≤ C' * δ) ∧
      ∀ p : ℝ × ℂ, ‖p.2‖ < r → ‖fderiv ℝ (fderiv ℝ (flatDisc G δ)) p‖ ≤ C' := by
  obtain ⟨hg, hgp, hg0, hg1⟩ := hG.sub
  have h2 := iteratedFDeriv_eq_zero_of_lt_two hg0 hg1
  obtain ⟨C₁, hC₁, h3⟩ := exists_norm_iteratedFDeriv_le hT hg hgp h2 0
  obtain ⟨C₂, hC₂, h4⟩ := exists_norm_iteratedFDeriv_smul_le contDiff_discCutoff hT hg hgp h2 2 2
  refine ⟨max (4 * C₁) (max C₂ C), ?_⟩
  filter_upwards [eventually_mul_le_one two_pos, self_mem_nhdsWithin] with δ hδ (hδ0 : 0 < δ)
  refine ⟨fun p => ?_, fun p hp => ?_⟩
  · rcases le_or_gt ‖p.2‖ (2 * δ) with h | h
    · have h5 : flatDisc G δ p - G p = (discCutoff (δ⁻¹ • p.2) - 1) • (G p - (0, p)) := by
        rw [flatDisc, cutDisc]
        module
      have h6 := h3 p.1 p.2 (h.trans hδ.2)
      rw [norm_iteratedFDeriv_zero] at h6
      have h7 : ‖discCutoff (δ⁻¹ • p.2) - 1‖ ≤ 1 := by
        rw [norm_sub_rev, discCutoff,
          Real.norm_of_nonneg (sub_nonneg.2 (Real.smoothTransition.le_one _))]
        exact sub_le_self _ (Real.smoothTransition.nonneg _)
      rw [h5, norm_smul]
      calc _ ≤ 1 * (C₁ * (2 * δ) ^ 2) := by gcongr; exact h6.trans (by gcongr)
        _ = 4 * C₁ * (δ * δ) := by ring
        _ ≤ 4 * C₁ * (1 * δ) := by gcongr; exact hδ.1
        _ ≤ _ := by rw [one_mul]; gcongr; exact le_max_left _ _
    · rw [flatDisc_eq hδ0 (by nlinarith), sub_self, norm_zero]
      positivity
  · rcases le_or_gt ‖p.2‖ (2 * δ) with h | h
    · have h5 := h4 δ hδ0 hδ.1 hδ.2 p h
      have h6 : fderiv ℝ (flatDisc G δ) = fun p => ContinuousLinearMap.inr ℝ ℝ (ℝ × ℂ) +
          fderiv ℝ (cutDisc (fun q => G q - (0, q)) δ) p := funext fun p =>
        fderiv_flatDisc hG.contDiff δ p
      rw [h6, fderiv_const_add, norm_fderiv_fderiv]
      exact (le_of_mul_le_mul_right h5 (by positivity)).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · rw [(flatDisc_eventuallyEq hδ0 (by nlinarith)).fderiv.fderiv_eq]
      exact (hG.norm_le p hp).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- The map that moves the points of the tube to the discs. -/
def discShift (k : ℝ × ℂ → ℝ × ℝ × ℂ) (δ : ℝ) (p : ℝ × ℂ) : ℝ × ℂ := (cutDisc k δ p).2

theorem contDiff_discShift (hk : ContDiff ℝ ∞ k) (δ : ℝ) : ContDiff ℝ ∞ (discShift k δ) :=
  contDiff_snd.comp (contDiff_cutDisc hk δ)

theorem fderiv_discShift (hk : ContDiff ℝ ∞ k) (δ : ℝ) (p : ℝ × ℂ) :
    fderiv ℝ (discShift k δ) p =
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ)).comp (fderiv ℝ (cutDisc k δ) p) :=
  ((contDiff_cutDisc hk δ).differentiable (by simp) p).hasFDerivAt.snd.fderiv

/-- The inverse of the map that moves the points to the discs. -/
theorem exists_discInverse (hk : ContDiff ℝ ∞ k)
    (h : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ p, ‖fderiv ℝ (cutDisc k δ) p‖ ≤ 1 / 2) :
    ∃ ψ : ℝ → ℝ × ℂ → ℝ × ℂ, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ((∀ p, ‖fderiv ℝ (discShift k δ) p‖ ≤ 1 / 2) ∧ ContDiff ℝ ∞ (ψ δ) ∧
        ∀ q, ψ δ q + discShift k δ (ψ δ q) = q) ∧ ∀ p, ψ δ (p + discShift k δ p) = p := by
  refine Eventually.choice (r := fun δ (ψ : ℝ × ℂ → ℝ × ℂ) =>
    ((∀ p, ‖fderiv ℝ (discShift k δ) p‖ ≤ 1 / 2) ∧ ContDiff ℝ ∞ ψ ∧
      ∀ q, ψ q + discShift k δ (ψ q) = q) ∧ ∀ p, ψ (p + discShift k δ p) = p)
    (h.mono fun δ h => ?_)
  have h1 (p : ℝ × ℂ) : ‖fderiv ℝ (discShift k δ) p‖ ≤ 1 / 2 := by
    rw [fderiv_discShift hk]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (ContinuousLinearMap.norm_snd_le ..)).trans (h p))
  have h2 := contDiff_discShift hk δ
  have h3 : LipschitzWith (1 / 2) (discShift k δ) :=
    lipschitzWith_of_nnnorm_fderiv_le (h2.differentiable (by simp)) h1
  let ψ := LipschitzPerturbation.homeomorph _ h3 (by norm_num)
  exact ⟨ψ.symm, ⟨h1, LipschitzPerturbation.contDiff_homeomorph_symm h3 (by norm_num) (by simp) h2,
    ψ.apply_symm_apply⟩, ψ.symm_apply_apply⟩

/-- **The derivative of the discs** as a function on the tube. -/
theorem isTubeFamily_discDeriv {ψ : ℝ → ℝ × ℂ → ℝ × ℂ} {c : ℝ} (hc : 0 < c) (hT : 0 < T)
    (hk : ContDiff ℝ ∞ k) (hp : ∀ t z, k (t + T, z) = k (t, z)) (h0 : ∀ t, k (t, 0) = 0)
    (h1 : ∀ t, fderiv ℝ k (t, 0) = 0)
    (hψ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (∀ p, ‖fderiv ℝ (discShift k δ) p‖ ≤ 1 / 2) ∧
      ContDiff ℝ ∞ (ψ δ) ∧ ∀ q, ψ δ q + discShift k δ (ψ δ q) = q) :
    IsTubeFamily c (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℂ)) fun δ q => discDeriv k δ (ψ δ q) := by
  have hc2 : 0 < 2 * c := by positivity
  have h2 : IsTubeFamily (2 * c) 0 fun δ => fderiv ℝ (cutDisc k δ) :=
    isTubeFamily_fderiv_smul hc2 contDiff_discCutoff hT hk hp h0 h1
  have h3 : IsTubeFamily (2 * c) 0 fun δ => fderiv ℝ (discShift k δ) := by
    have h3 := h2.comp_contDiff hc2 (F := fun L : ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ =>
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ)).comp L) (contDiff_const.clm_comp contDiff_id)
    rw [ContinuousLinearMap.comp_zero] at h3
    exact h3.congr (.of_forall fun δ => funext fun p => (fderiv_discShift hk δ p).symm)
  have h4 := h2.comp_contDiff hc2 (F := fun L => ContinuousLinearMap.inr ℝ ℝ (ℝ × ℂ) + L)
    (by fun_prop)
  rw [add_zero] at h4
  refine h4.comp_inverse hc (contDiff_discShift hk) (fun δ t => ?_) h3 hψ
  rw [discShift, cutDisc, h0, smul_zero]
  rfl

end EmbeddedContact.Flat
