import Canon.Lemmas.DiscEmbedding.Grope.Slide.Crossing
import Canon.Lemmas.DiscEmbedding.Plumbing.Crossing

/-!
# The normal form of a crossing with a sheet

A local diffeomorphism of `ℂ × ℂ` whose core crosses the plane transversally is brought, by a
change of the fibres near the crossing and two supported families which keep the plane, to the
exchange of the factors at any point of the plane reachable in a given open set.

## Main results

* `DiscEmbedding.exists_crossingNormalForm`: the normal form.
-/

open Set Function Filter Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

/-- The straight normal germ at the point `z₁` of the plane, with flips of the two factors. -/
def normalGerm (z₁ : ℂ) (sa sb : Bool) (p : ℂ × ℂ) : ℂ × ℂ :=
  (z₁ + sheetFlip sb p.2, sheetFlip sa p.1)

/-- **The normal form of a crossing.**  `Q` crosses the plane at `z₀`; near its crossing, after
the fibre change `Ψ` and the two families, it is the exchange of the factors at `z₁`. -/
theorem exists_crossingNormalForm {Q : ℂ × ℂ → ℂ × ℂ} {S : Set (ℂ × ℂ)} (hS : IsOpen S)
    (hQ : ContDiffOn ℝ ∞ Q S) {x₀ z₀ z₁ : ℂ} (hx₀ : (x₀, (0 : ℂ)) ∈ S)
    (hQb : Bijective (fderiv ℝ Q (x₀, 0))) (hQ0 : Q (x₀, 0) = (z₀, 0))
    (htr : ∀ u : ℂ, (fderiv ℝ Q (x₀, 0) (u, 0)).2 = 0 → u = 0)
    {O : Set (ℂ × ℂ)} (hO : IsOpen O) {N : Set ℂ} (hN : IsOpen N) (hNc : IsPreconnected N)
    (hNO : ∀ y ∈ N, (y, (0 : ℂ)) ∈ O) (hz₀ : z₀ ∈ N) (hz₁ : z₁ ∈ N) {r : ℝ} (hr : 0 < r) :
    ∃ (Ψ : ℂ × ℂ → ℂ × ℂ) (Θ Θ' : ℝ → ℂ × ℂ → ℂ × ℂ) (sa sb : Bool),
      ContDiff ℝ ∞ Ψ ∧ (∀ x : ℂ, Ψ (x, 0) = (x, 0)) ∧
      (∀ x : ℂ, Bijective (fderiv ℝ Ψ (x, 0))) ∧ (∀ p, r ≤ ‖p.1‖ → Ψ p = p) ∧
      (Manifold.IsSupportedFamily O Θ ∧ Manifold.IsSupportedFamily O Θ') ∧
      ((∀ t z, (Θ t z).2 = 0 ↔ z.2 = 0) ∧ ∀ t z, (Θ' t z).2 = 0 ↔ z.2 = 0) ∧
      ∀ᶠ p in 𝓝 (0 : ℂ × ℂ), Θ' 1 (Θ 1 (Q ((x₀, 0) + Ψ p))) = normalGerm z₁ sa sb p := by
  obtain ⟨Θ, hΘ, hkeep, hpush⟩ := exists_planePush hO hN hNc hNO hz₀ hz₁
  -- the sheet through the crossing, with the orientation of `Q`
  set dQ := fderiv ℝ Q (x₀, 0) with hdQ
  let eQ : (ℂ × ℂ) ≃ₗ[ℝ] ℂ × ℂ := LinearEquiv.ofBijective (dQ : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ) hQb
  obtain ⟨s, hs⟩ : ∃ s : Bool, 0 < LinearMap.det ((eQ.symm : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ).comp
      (LinearMap.id.prodMap (flipCLM s : ℂ →ₗ[ℝ] ℂ))) := by
    have hd := (LinearEquiv.isUnit_det' eQ.symm).ne_zero
    rcases hd.lt_or_gt with h | h
    · refine ⟨false, ?_⟩
      rw [LinearMap.det_comp, LinearMap.det_prodMap, LinearMap.det_id, one_mul]
      have := det_flipCLM false
      simp only [Bool.false_eq_true, if_false] at this
      rw [show LinearMap.det (flipCLM false : ℂ →ₗ[ℝ] ℂ) = -1 from this]
      linarith
    · refine ⟨true, ?_⟩
      rw [LinearMap.det_comp, LinearMap.det_prodMap, LinearMap.det_id, one_mul]
      have := det_flipCLM true
      simp only [if_true] at this
      rw [show LinearMap.det (flipCLM true : ℂ →ₗ[ℝ] ℂ) = 1 from this, mul_one]
      exact h
  set σ : ℂ × ℂ →L[ℝ] ℂ × ℂ := (ContinuousLinearMap.id ℝ ℂ).prodMap (flipCLM s)
  set T : ℂ × ℂ → ℂ × ℂ := fun q => (z₀, 0) + σ q with hTdef
  have hT : ContDiff ℝ ∞ T := contDiff_const.add σ.contDiff
  have hTd : ∀ q, HasFDerivAt T σ q := fun q => σ.hasFDerivAt.const_add _
  have hσ : ∀ q, σ q = (q.1, flipCLM s q.2) := fun q => rfl
  clear_value σ
  have hσ0 : σ (0, 0) = 0 := map_zero σ
  have hσb : Bijective σ := by
    have hinv : ∀ q, σ (σ q) = q := fun q => by
      rw [hσ, hσ]
      simp [flipCLM_apply, sheetFlip_sheetFlip]
    exact ⟨fun a b h => by simpa [hinv] using congrArg σ h, fun q => ⟨σ q, hinv q⟩⟩
  set τ : ℂ × ℂ → ℂ × ℂ := fun q => (x₀, 0) + q with hτdef
  set S₀ : Set (ℂ × ℂ) := τ ⁻¹' S
  have hS₀ : IsOpen S₀ := hS.preimage (continuous_const.add continuous_id)
  have h0S : ((0 : ℂ), (0 : ℂ)) ∈ S₀ := by simpa [S₀, τ] using hx₀
  have hQτ : ContDiffOn ℝ ∞ (Q ∘ τ) S₀ :=
    hQ.comp (contDiff_const.add contDiff_id).contDiffOn fun q hq => hq
  have hQτd : HasFDerivAt (Q ∘ τ) dQ (0, 0) := by
    have h1 : HasFDerivAt Q dQ (τ (0, 0)) := by
      rw [show τ (0, 0) = (x₀, 0) by simp [τ]]
      exact ((hQ.contDiffAt (hS.mem_nhds hx₀)).differentiableAt (by simp)).hasFDerivAt
    exact h1.comp _ ((hasFDerivAt_id _).const_add _)
  have hmQ : mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (Q ∘ τ) (0, 0) = dQ := by
    rw [mfderiv_eq_fderiv, hQτd.fderiv]
  have hmT : mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) T (0, 0) = σ := by
    rw [mfderiv_eq_fderiv, (hTd _).fderiv]
  obtain ⟨R, -, hΨ⟩ := Plumbing.exists_crossing (J := 𝓘(ℝ, ℂ × ℂ)) hS₀ hQτ.contMDiffOn
    hT.contMDiff.contMDiffOn h0S h0S (by rw [hmQ]; exact hQb) (by rw [hmT]; exact hσb)
    (by simp [τ, T, hQ0, hσ0]) (fun u w huw => by
      rw [hmQ, hmT] at huw
      replace huw : dQ (u, 0) = (w, flipCLM s (0 : ℂ)) := (show dQ (u, 0) = σ (w, 0) from huw).trans (hσ _)
      have h2 : (dQ (u, 0)).2 = 0 := by
        have := congrArg Prod.snd huw
        simpa using this
      have hu := htr u h2
      refine ⟨hu, ?_⟩
      have := congrArg Prod.fst huw
      simpa [hu, Prod.mk_zero_zero] using this.symm)
    fun A hA => by
      have hAe : A = (eQ.symm : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ).comp
          (LinearMap.id.prodMap (flipCLM s : ℂ →ₗ[ℝ] ℂ)) := by
        refine LinearMap.ext fun v => eQ.injective ?_
        have h1 := hA v
        rw [hmT, hmQ] at h1
        replace h1 : (v.1, flipCLM s v.2) = dQ (A v) :=
          (hσ v).symm.trans (show σ v = dQ (A v) from h1)
        simpa [eQ] using h1.symm
      rw [hAe]
      exact hs
  obtain ⟨Ψ, Ψ₂, ⟨hΨs, hΨ₂s⟩, hcore, hbij, hid, hev⟩ := hΨ r hr
  -- the germ sends the second factor into the plane
  set L : ℂ × ℂ → ℂ × ℂ := fun p => Θ 1 (Q (τ (Ψ p))) with hLdef
  have hfam := hΘ.1
  have hΘs : ContDiff ℝ ∞ (Θ 1) := hfam.comp (contDiff_const.prodMk contDiff_id)
  have hΨ0 : Ψ 0 = 0 := (hcore 0).1
  have hLs : ∀ᶠ p in 𝓝 (0 : ℂ × ℂ), ContDiffAt ℝ ∞ L p := by
    filter_upwards [hΨs.continuous.continuousAt.preimage_mem_nhds
      (show S₀ ∈ 𝓝 (Ψ 0) by rw [hΨ0]; exact hS₀.mem_nhds h0S)] with p hp
    exact hΘs.contDiffAt.comp p ((hQτ.contDiffAt (hS₀.mem_nhds hp)).comp p hΨs.contDiffAt)
  have hL0 : L 0 = (z₁, 0) := by
    simp only [L, hΨ0, τ, add_zero, hQ0, hpush]
  have hdLi : Injective (fderiv ℝ L 0) := by
    obtain ⟨-, -, ⟨Θi, hΘis, hΘi⟩, -⟩ := id hΘ
    have hd₁ : HasFDerivAt (fun p => Q (τ (Ψ p))) (dQ.comp (fderiv ℝ Ψ 0)) 0 := by
      have h1 : HasFDerivAt (Q ∘ τ) dQ (Ψ 0) := by rw [hΨ0]; exact hQτd
      exact h1.comp 0 (hΨs.differentiable (by simp) 0).hasFDerivAt
    have hd₂ := (hΘs.differentiable (by simp) (Q (τ (Ψ 0)))).hasFDerivAt
    rw [(show HasFDerivAt L _ 0 from hd₂.comp 0 hd₁).fderiv]
    intro a b hab
    refine (hQb.1.comp (hbij 0).1.1) ?_
    refine (?_ : Injective (fderiv ℝ (Θ 1) (Q (τ (Ψ 0))))) hab
    have hΘ's : ContDiff ℝ ∞ (Θi 1) := hΘis.comp (contDiff_const.prodMk contDiff_id)
    have h3 : (fderiv ℝ (Θi 1) (Θ 1 (Q (τ (Ψ 0))))).comp (fderiv ℝ (Θ 1) (Q (τ (Ψ 0)))) =
        ContinuousLinearMap.id ℝ (ℂ × ℂ) :=
      ((hΘ's.differentiable (by simp) _).hasFDerivAt.comp _ hd₂).unique
        ((hasFDerivAt_id _).congr_of_eventuallyEq (.of_forall fun q => (hΘi 1 q).1))
    exact fun a b h => by
      simpa using (congrArg (fun B : ℂ × ℂ →L[ℝ] ℂ × ℂ => B a) h3).symm.trans
        ((congrArg (fderiv ℝ (Θi 1) (Θ 1 (Q (τ (Ψ 0))))) h).trans
          (congrArg (fun B : ℂ × ℂ →L[ℝ] ℂ × ℂ => B b) h3))
  have hfib : ∀ᶠ w in 𝓝 (0 : ℂ), (L (0, w)).2 = 0 := by
    filter_upwards [((Continuous.prodMk_right (0 : ℂ)).tendsto' 0 0 rfl).eventually hev] with w hw
    simp only [L]
    rw [hkeep]
    have hw' : Q (τ (Ψ (0, w))) = T ((0, 0) + Ψ₂ (R w, R 0)) := by simpa [τ, Prod.mk_zero_zero] using hw
    rw [hw', map_zero, (hcore (R w)).2]
    simp [T, hσ]
  obtain ⟨Θ', hΘ', hkeep', sa, sb, hnorm⟩ :=
    exists_planeNormalForm hLs hdLi hL0 hfib true hO (hNO _ hz₁)
  -- conjugate the factors
  set Φ : ℂ × ℂ → ℂ × ℂ := fun p => (sheetFlip sa p.1, sheetFlip sb p.2) with hΦ
  have hΦc : Tendsto Φ (𝓝 0) (𝓝 0) := by
    simp only [hΦ, ← flipCLM_apply]
    exact (((flipCLM sa).continuous.comp continuous_fst).prodMk
      ((flipCLM sb).continuous.comp continuous_snd)).tendsto' _ _ (by simp)
  refine ⟨Ψ, Θ, Θ', sa, sb, hΨs, fun x => (hcore x).1, fun x => (hbij x).1,
    fun p hp => (hid p hp).1, ⟨hΘ, hΘ'⟩, ⟨fun t z => by rw [hkeep], hkeep'⟩, ?_⟩
  filter_upwards [hΦc.eventually hnorm] with p hp
  simp only [Φ, sheetFlip_sheetFlip, L, τ, show ∀ z : ℂ, sheetFlip true z = z from fun z => rfl] at hp
  exact hp

end DiscEmbedding
