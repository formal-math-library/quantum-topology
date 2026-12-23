/-
Holomorphic discs across a closed Reeb orbit.
-/
import Canon.Lemmas.EmbeddedContact.Flat.FrameCoordinates
import Canon.Lemmas.EmbeddedContact.Flat.QuadraticPart
import Canon.Lemmas.EmbeddedContact.SheetedEnd.FibredTubes

/-!
# Holomorphic discs across a closed orbit

An almost complex structure on the product of the line with a contact manifold is standard on a
closed Reeb orbit, in the coordinates of a tube.  Then there are holomorphic discs across the orbit,
orthogonal to it.

## Main definition

* `EmbeddedContact.Flat.rescale T`: the change of the unit of length.

## Main results

* `EmbeddedContact.Flat.exists_rescaledStructure`: the structure near the orbit, with period one.
* `EmbeddedContact.Flat.exists_hasNormalDiscs`: the discs.
-/

open Complex Manifold3 Set Topology
open EmbeddedContact.Ends (tubeDeriv)
open FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact.Flat

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {T ρ : ℝ} {Ψ : ℝ × ℂ → M} {H : ℝ × ℂ → ℝ}

/-- The change of the unit of length. -/
def rescale (T : ℝ) : ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ :=
  (T • ContinuousLinearMap.id ℝ ℝ).prodMap ((T • ContinuousLinearMap.id ℝ ℝ).prodMap (.id ℝ ℂ))

theorem rescale_apply (T : ℝ) (v : ℝ × ℝ × ℂ) : rescale T v = (T * v.1, T * v.2.1, v.2.2) := rfl

theorem rescale_injective (hT : T ≠ 0) : Function.Injective (rescale T) := fun v w h => by
  simpa [rescale_apply, hT, Prod.ext_iff] using h

/-- The structure near a closed orbit, with the period changed to one. -/
theorem exists_rescaledStructure (hX : IsInvariantStructure X) (hα : IsContactForm o α) (hT : 0 < T)
    (h : IsContactTube α T ρ Ψ H) :
    ∃ K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ, ContDiff ℝ ∞ K ∧
      (∀ θ w, K (θ + 1, w) = K (θ, w)) ∧ (∀ p v, K p (K p v) = -v) ∧
      ∀ᶠ w in 𝓝 (0 : ℂ), ∀ θ v,
        tubeStructure X Ψ (T * θ, w) (rescale T v) = rescale T (K (θ, w) v) := by
  obtain ⟨r, hr, hpos⟩ := exists_pos hT h.contDiff h.periodic h.apply_zero h.fderiv_zero
  obtain ⟨s, hs, hsr, hsρ⟩ : ∃ s > 0, s ≤ r ∧ s ≤ ρ :=
    ⟨min r ρ, lt_min hr h.radius_pos, min_le_left _ _, min_le_right _ _⟩
  have hb (p : ℝ × ℂ) (hp : ‖p.2‖ < s) : (tubeDeriv 1 Ψ p).IsInvertible :=
    Ends.isInvertible_tubeDeriv (Function.Injective.prodMap
      (fun a b hab => (one_mul a).symm.trans (hab.trans (one_mul b)))
      (h.bijective_mfderiv (hp.trans_le hsρ) (hα.1.differentiableWithinAt _)
        (hpos p (hp.trans_le hsr)).1.ne').1)
  let χ : ContDiffBump (0 : ℂ) := ⟨s / 4, s / 2, by positivity, by linarith⟩
  have hχ (w : ℂ) : ‖χ w • w‖ < s := by
    rcases lt_or_ge ‖w‖ s with hw | hw
    · rw [norm_smul, Real.norm_of_nonneg χ.nonneg]
      exact (mul_le_of_le_one_left (norm_nonneg w) χ.le_one).trans_lt hw
    · rw [χ.zero_of_le_dist (by rw [dist_zero_right]; change s / 2 ≤ _; linarith), zero_smul,
        norm_zero]
      exact hs
  let Φ (p : ℝ × ℂ) : M := Ψ (T * p.1, χ p.2 • p.2)
  have hΦ : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Φ := fun p =>
    (h.contMDiffAt ((hχ p.2).trans_le hsρ)).comp p (ContDiff.contMDiff
      ((contDiff_const.mul contDiff_fst).prodMk
        ((χ.contDiff.comp contDiff_snd).smul contDiff_snd)) p)
  have hΦp (θ : ℝ) (w : ℂ) : Φ (θ + 1, w) = Φ (θ, w) :=
    ((h.eq_iff (T * θ, χ w • w) (T * (θ + 1), χ w • w) ((hχ w).trans_le hsρ)
      ((hχ w).trans_le hsρ)).2 ⟨rfl, 1, by simp [mul_add]⟩).symm
  have hD (w : ℂ) (hw : ‖w‖ < s / 4) (θ : ℝ) :
      tubeDeriv T Φ (θ, w) = (tubeDeriv 1 Ψ (T * θ, w)).comp (rescale T) := by
    let L : ℝ × ℂ →L[ℝ] ℝ × ℂ := (T • ContinuousLinearMap.id ℝ ℝ).prodMap (.id ℝ ℂ)
    have h1 : Φ =ᶠ[𝓝 (θ, w)] Ψ ∘ L := by
      filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds hw] with q hq
      change Ψ (T * q.1, χ q.2 • q.2) = Ψ (T * q.1, q.2)
      rw [χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (le_of_lt hq)), one_smul]
    have h2 := (((h.contMDiffAt (p := L (θ, w)) (hw.trans_le (by linarith))).mdifferentiableAt
      (by simp)).hasMFDerivAt.comp (θ, w) L.hasFDerivAt.hasMFDerivAt).congr_of_eventuallyEq h1
    refine ContinuousLinearMap.ext fun v => Prod.ext ?_ ?_
    · change T * v.1 = 1 * (T * v.1)
      rw [one_mul]
    · exact congrArg (· v.2) h2.mfderiv
  have hi (θ : ℝ) : Function.Injective (tubeDeriv T Φ (θ, 0)) := by
    rw [hD 0 (by simpa using hs)]
    obtain ⟨L, hL⟩ := hb (T * θ, 0) (by simpa using hs)
    rw [← hL]
    exact L.injective.comp (rescale_injective hT.ne')
  obtain ⟨K, hK, hKp, hKK, hKX⟩ :=
    Ends.exists_pulledStructure hX.contDiffOn hX.apply_apply hΦ hΦp hi
  refine ⟨K, hK, hKp, hKK, ?_⟩
  filter_upwards [hKX, Metric.ball_mem_nhds (0 : ℂ) (by positivity : 0 < s / 4)] with w h1 hw θ v
  rw [mem_ball_zero_iff] at hw
  have h2 := congrArg (· v) (h1 θ)
  have h3 : Φ (θ, w) = Ψ (T * θ, w) := by
    change Ψ (T * θ, χ w • w) = _
    rw [χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hw.le), one_smul]
  rw [hD w hw, h3] at h2
  exact (hb (T * θ, w) (hw.trans (by linarith))).inverse_apply_eq.2 h2.symm

/-- **Holomorphic discs across a closed orbit.** -/
theorem exists_hasNormalDiscs (hX : IsInvariantStructure X) (hα : IsContactForm o α) (hT : 0 < T)
    (h : IsContactTube α T ρ Ψ H)
    (h0 : ∀ t a b w, tubeStructure X Ψ (t, 0) (a, b, w) = (-b, a, I * w)) :
    ∃ r > 0, ∃ C G, HasNormalDiscs (tubeStructure X Ψ) T r C G := by
  obtain ⟨K, hK, hKp, hKK, hKX⟩ := exists_rescaledStructure hX hα hT h
  have hK0 (θ : ℝ) (v : ℝ × ℝ × ℂ) : K (θ, 0) v = (-v.2.1, v.1, I * v.2.2) := by
    refine rescale_injective hT.ne' ((hKX.self_of_nhds θ v).symm.trans ?_)
    rw [rescale_apply, h0, rescale_apply, mul_neg]
  obtain ⟨r, hr, G, hG, hGp, hG0, hGd, hGJ⟩ := Ends.exists_discs hK hKp hKK hK0
  have hT' (t : ℝ) : T * (T⁻¹ * t) = t := mul_inv_cancel_left₀ hT.ne' t
  let c (p : ℝ × ℂ) : ℝ × ℂ := (T⁻¹ * p.1, p.2)
  have hGc {p : ℝ × ℂ} (hp : ‖p.2‖ < r) : ContDiffAt ℝ ∞ G (c p) :=
    hG.contDiffAt ((isOpen_univ.prod Metric.isOpen_ball).mem_nhds
      ⟨mem_univ _, mem_ball_zero_iff.2 hp⟩)
  have hc : ContDiff ℝ ∞ c := by fun_prop
  let ℓ : ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ :=
    (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℂ)).comp ((ContinuousLinearMap.inl ℝ ℝ ℂ).comp (.fst ℝ ℝ ℂ))
  obtain ⟨g, hg, hgp, hgf⟩ := exists_contDiff_eq (T := T) hr
    (f := fun p => rescale T (G (c p)) - ℓ p) (fun p hp =>
      (((rescale T).contDiff.contDiffAt.comp p ((hGc hp).comp p hc.contDiffAt)).sub
        ℓ.contDiff.contDiffAt).contDiffWithinAt) fun t z hz => by
      have h1 : c (t + T, z) = (T⁻¹ * t + 1, z) := by simp [c, mul_add, hT.ne']
      rw [h1, hGp, map_add]
      simp [c, ℓ, rescale_apply]
  have hg0 (t : ℝ) : g (t, 0) = 0 := by
    rw [hgf (t, 0) (by simpa using (by positivity : 0 ≤ r / 4))]
    change rescale T (G (T⁻¹ * t, 0)) - (0, t, 0) = 0
    rw [hG0, rescale_apply, hT', mul_zero, sub_self]
  let F (p : ℝ × ℂ) : ℝ × ℝ × ℂ := ℓ p + g p
  have hF {p : ℝ × ℂ} (hp : ‖p.2‖ < r / 4) : F =ᶠ[𝓝 p] fun p => rescale T (G (c p)) := by
    filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds hp] with q hq
    change ℓ q + g q = _
    rw [hgf q (le_of_lt hq), add_sub_cancel]
  have hFd {p : ℝ × ℂ} (hp : ‖p.2‖ < r / 4) (w : ℂ) :
      fderiv ℝ F p (0, w) = rescale T (fderiv ℝ G (c p) (0, w)) := by
    have h1 : HasFDerivAt c ((T⁻¹ • ContinuousLinearMap.id ℝ ℝ).prodMap (.id ℝ ℂ)) p :=
      ((T⁻¹ • ContinuousLinearMap.id ℝ ℝ).prodMap (.id ℝ ℂ)).hasFDerivAt
    have h2 := (rescale T).hasFDerivAt.comp p
      (((hGc (hp.trans_le (by linarith))).differentiableAt (by simp)).hasFDerivAt.comp p h1)
    rw [(hF hp).fderiv_eq]
    refine (congrArg (· (0, w)) h2.fderiv).trans ?_
    change rescale T (fderiv ℝ G (c p) (T⁻¹ * 0, w)) = _
    rw [mul_zero]
  obtain ⟨ε, hε, hKε⟩ := Metric.eventually_nhds_iff_ball.1 hKX
  obtain ⟨C, hC, hgC⟩ := exists_norm_iteratedFDeriv_le hT hg hgp (m := 1) (fun j hj t => by
    rw [Nat.lt_one_iff.1 hj, ← norm_eq_zero, norm_iteratedFDeriv_zero, hg0, norm_zero]) 0
  obtain ⟨C', -, hgC'⟩ := exists_norm_le hT (G := fderiv ℝ (fderiv ℝ g))
    (((hg.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).continuous)
    (periodic_fderiv (periodic_fderiv hgp))
  refine ⟨min (r / 4) (min 1 (ε / C)), by positivity, C', F, ℓ.contDiff.add hg, fun t z => ?_,
    fun t => ?_, fun t w => ?_, fun p hp => ?_, fun p w hp => ?_⟩
  · change ℓ (t + T, z) + g (t + T, z) = ℓ (t, z) + g (t, z) + (0, T, 0)
    rw [hgp, add_right_comm]
    simp [ℓ]
  · change ℓ (t, 0) + g (t, 0) = _
    rw [hg0, add_zero]
    rfl
  · rw [hFd (by simpa using hr)]
    change rescale T (fderiv ℝ G (T⁻¹ * t, 0) (0, w)) = _
    rw [hGd, rescale_apply, mul_zero]
  · have h1 : fderiv ℝ F = fun p => ℓ + fderiv ℝ g p := funext fun p =>
      (ℓ.hasFDerivAt.add (hg.differentiable (by simp) p).hasFDerivAt).fderiv
    rw [h1, fderiv_const_add]
    exact hgC' p.1 p.2 (hp.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
  · obtain ⟨hp1, hp2⟩ := lt_min_iff.1 hp
    obtain ⟨hp2, hp3⟩ := lt_min_iff.1 hp2
    have h1 : F p = rescale T (G (c p)) := (hF hp1).self_of_nhds
    have h2 : ‖(G (c p)).2.2‖ < ε := by
      have h3 := hgC p.1 p.2 hp2.le
      rw [norm_iteratedFDeriv_zero, pow_one] at h3
      have h4 : (G (c p)).2.2 = (g p).2.2 := by
        have h4 := congrArg (fun x => x.2.2) h1
        exact h4.symm.trans (zero_add _)
      rw [h4]
      refine ((norm_snd_le _).trans (norm_snd_le _)).trans_lt (h3.trans_lt ?_)
      rwa [← lt_div_iff₀' hC]
    rw [hFd hp1, hFd hp1, h1, rescale_apply]
    have h5 := hKε _ (mem_ball_zero_iff.2 h2) (G (c p)).2.1 (fderiv ℝ G (c p) (0, w))
    rw [h5]
    exact congrArg (rescale T) (hGJ _ _ _ (hp1.trans (by linarith))).symm

end EmbeddedContact.Flat
