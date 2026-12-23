/-
An arc that crosses the core of a band crosses every thin graph in it once.
-/
import Canon.Lemmas.FloerAnalysis.HS.SmallTranslate
import Canon.Lemmas.FloerAnalysis.ISO.BandCoordinates
import Canon.Lemmas.FloerAnalysis.SURG.ThinZeros

/-!
# Crossings with the thin curves

Let a curve `c` cross the horizontal axis of local coordinates `G` of a surface transversally at
`G x₀`.  Then there are a window of its parameters and a box of the coordinates such that the
curve crosses in the box the graph of every `C¹`-small function exactly once in the window,
transversally.  This matches the generators of the middle diagram of the surgery triangle with
those of the outer two.

## Main results

* `FloerAnalysis.Surgery.exists_window_small_graph`: the window.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Manifold

noncomputable section

namespace FloerAnalysis

open Isotopy (signedArea_map signedArea_unit_ne_zero)

namespace Surgery

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The velocity of the image of a curve of the plane. -/
theorem curveVelocity_comp {G : ℝ × ℝ → S} {q : ℝ → ℝ × ℝ} {c : ℝ → S} {θ : ℝ} {v : ℝ × ℝ}
    (hG : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G (q θ)) (hq : HasDerivAt q v θ)
    (hc : c =ᶠ[𝓝 θ] G ∘ q) :
    curveVelocity c θ = mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G (q θ) v := by
  have h : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (G ∘ q) θ (1 : ℝ) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G (q θ) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) q θ (1 : ℝ)) :=
    mfderiv_comp_apply θ hG hq.hasFDerivAt.hasMFDerivAt.mdifferentiableAt _
  rw [hq.hasFDerivAt.hasMFDerivAt.mfderiv] at h
  rw [curveVelocity, hc.mfderiv_eq]
  exact h.trans (congrArg _ (one_smul ℝ v))

/-- **The window of a crossing.**  If the curve `c` crosses at `θ₀` the axis of the coordinates
`G` at `x₀`, then there are, inside given neighbourhoods, a window about `θ₀` and a box `I × J` about `x₀` on which `G` is
injective, with the image of the window in the image of the box, such that for every small `h` on
`I` the window has exactly one point on the graph in the box, and the crossing there is
transverse. -/
theorem exists_window_small_graph {c : ℝ → S}
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 c) {G : ℝ × ℝ → S} {x₀ : ℝ × ℝ}
    (hG : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ G x₀) (hx₀ : x₀.2 = 0) {θ₀ : ℝ}
    (hθ₀ : c θ₀ = G x₀)
    (htr : signedArea (curveVelocity c θ₀)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G x₀ ((1 : ℝ), (0 : ℝ))) ≠ 0)
    {U : Set (ℝ × ℝ)} (hU : U ∈ 𝓝 x₀) {P : Set ℝ} (hP : P ∈ 𝓝 θ₀) :
    ∃ ρ > 0, InjOn G (Metric.ball x₀ ρ) ∧ Metric.ball x₀ ρ ⊆ U ∧ ∃ a b, θ₀ ∈ Ioo a b ∧
      Icc a b ⊆ P ∧ b < a + 2 * Real.pi ∧
      c '' Icc a b ⊆ G '' Metric.ball x₀ ρ ∧
      ∃ ε > 0, ∀ h : ℝ → ℝ, (∀ s ∈ Metric.ball x₀.1 ρ, DifferentiableAt ℝ h s) →
        (∀ s ∈ Metric.ball x₀.1 ρ, |h s| ≤ ε ∧ |deriv h s| ≤ ε) →
        ∃ θ ∈ Ioo a b, ∃ s, (s, h s) ∈ Metric.ball x₀ ρ ∧ c θ = G (s, h s) ∧
          signedArea (curveVelocity c θ) (curveVelocity (fun u => G (u, h u)) s) ≠ 0 ∧
          ∀ θ' ∈ Icc a b, ∀ s', (s', h s') ∈ Metric.ball x₀ ρ → c θ' = G (s', h s') →
            θ' = θ := by
  set e := hG.localInverse with he
  -- a ball of coordinates
  obtain ⟨ρ, hρ, hρt⟩ := Metric.isOpen_iff.1
    (hG.localInverse.open_target.inter isOpen_interior) x₀
    ⟨hG.localInverse_mem_target, mem_interior_iff_mem_nhds.2 hU⟩
  have hinj : InjOn G (Metric.ball x₀ ρ) := fun x hx y hy h => by
    rw [← hG.localInverse_left_inv (hρt hx).1, ← hG.localInverse_left_inv (hρt hy).1, h]
  -- the curve in coordinates
  set q : ℝ → ℝ × ℝ := fun θ => e (c θ) with hq
  have hq0 : q θ₀ = x₀ := by
    rw [hq, he]
    dsimp only
    rw [hθ₀, hG.localInverse_left_inv hG.localInverse_mem_target]
  set V : Set ℝ := c ⁻¹' e.source with hV
  have hVo : IsOpen V := e.open_source.preimage hc.continuous
  have hqV : ContDiffOn ℝ 1 q V := contMDiffOn_iff_contDiffOn.1
    ((hG.localInverse_contMDiffOn.of_le (by simp)).comp hc.contMDiffOn fun θ hθ => hθ)
  have hGq : ∀ θ ∈ V, G (q θ) = c θ := fun θ hθ => hG.localInverse_right_inv hθ
  have hθV : θ₀ ∈ V := by
    rw [hV, mem_preimage, hθ₀]
    exact hG.localInverse_mem_source
  set g : ℝ → ℝ := fun θ => (q θ).2 with hg
  set σ : ℝ → ℝ := fun θ => (q θ).1 with hσ
  have hd : ∀ θ ∈ V, HasDerivAt q (deriv q θ) θ := fun θ hθ =>
    ((hqV.differentiableOn one_ne_zero).differentiableAt (hVo.mem_nhds hθ)).hasDerivAt
  have hvel : ∀ θ ∈ V, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G (q θ) → curveVelocity c θ =
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G (q θ) (deriv q θ) := fun θ hθ hGd =>
    curveVelocity_comp hGd (hd θ hθ)
      (eventually_of_mem (hVo.mem_nhds hθ) fun y hy => (hGq y hy).symm)
  have hg0 : (deriv q θ₀).2 ≠ 0 := by
    intro h0
    rw [hvel θ₀ hθV (hq0 ▸ hG.mdifferentiableAt (by simp)), hq0] at htr
    refine htr ((signedArea_map _ _ _).trans ?_)
    show ((deriv q θ₀).1 * 0 - (deriv q θ₀).2 * 1) * _ = 0
    rw [h0]
    ring
  have hdc : ContinuousOn (deriv q) V := hqV.continuousOn_deriv_of_isOpen hVo le_rfl
  -- the window
  obtain ⟨r, hr, hsub⟩ := Metric.eventually_nhds_iff.1
    (show ∀ᶠ θ in 𝓝 θ₀, θ ∈ V ∧ θ ∈ P ∧ q θ ∈ Metric.ball x₀ ρ ∧ (deriv q θ).2 ≠ 0 ∧
        IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ G (q θ) by
      have hqc : ContinuousAt q θ₀ := (hqV.continuousOn).continuousAt (hVo.mem_nhds hθV)
      filter_upwards [hVo.mem_nhds hθV, hP,
        hqc.preimage_mem_nhds (by rw [hq0]; exact Metric.ball_mem_nhds x₀ hρ),
        ((continuous_snd.comp_continuousOn hdc).continuousAt (hVo.mem_nhds hθV)).eventually_ne hg0,
        hqc.eventually (show ∀ᶠ y in 𝓝 (q θ₀),
          IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ G y by
            obtain ⟨Φ, hΦ, hE⟩ := id hG
            rw [hq0]
            exact eventually_of_mem (Φ.open_source.mem_nhds hΦ) fun y hy => ⟨Φ, hy, hE⟩)] with θ h1 hP' h2 h3 h4
      exact ⟨h1, hP', h2, h3, h4⟩)
  set δ : ℝ := min (r / 2) 1 with hδ
  have hδ0 : 0 < δ := lt_min (half_pos hr) one_pos
  have hmem : ∀ θ ∈ Icc (θ₀ - δ) (θ₀ + δ), dist θ θ₀ < r := fun θ hθ => by
    rw [Real.dist_eq, abs_lt]
    have := min_le_left (r / 2) 1
    constructor <;> linarith [hθ.1, hθ.2]
  obtain ⟨ε, hε, key⟩ := exists_small_existsUnique_zero (g := g) (σ := σ)
    (g' := fun θ => (deriv q θ).2) (σ' := fun θ => (deriv q θ).1)
    (p := θ₀) (a := θ₀ - δ) (b := θ₀ + δ) ⟨by linarith, by linarith⟩
    (fun θ hθ => (hd θ (hsub (hmem θ hθ)).1).snd)
    (continuous_snd.comp_continuousOn (hdc.mono fun θ hθ => (hsub (hmem θ hθ)).1))
    (fun θ hθ => (hsub (hmem θ hθ)).2.2.2.1) (by simp [hg, hq0, hx₀])
    (fun θ hθ => (hd θ (hsub (hmem θ hθ)).1).fst)
    (continuous_fst.comp_continuousOn (hdc.mono fun θ hθ => (hsub (hmem θ hθ)).1))
  refine ⟨ρ, hρ, hinj, fun x hx => interior_subset (hρt hx).2, θ₀ - δ, θ₀ + δ,
    ⟨by linarith, by linarith⟩, fun θ hθ => (hsub (hmem θ hθ)).2.1, ?_, ?_, ε, hε,
    fun h hdiff hsmall => ?_⟩
  · have := min_le_right (r / 2) 1
    linarith [Real.two_le_pi]
  · rintro _ ⟨θ, hθ, rfl⟩
    exact ⟨q θ, (hsub (hmem θ hθ)).2.2.1, hGq θ (hsub (hmem θ hθ)).1⟩
  have hfst : ∀ θ ∈ Icc (θ₀ - δ) (θ₀ + δ), σ θ ∈ Metric.ball x₀.1 ρ := fun θ hθ =>
    Metric.mem_ball.2 ((le_max_left _ _).trans_lt ((hsub (hmem θ hθ)).2.2.1))
  obtain ⟨θ, hθ, heq, hne, huniq⟩ := key h (fun θ hθ => hdiff _ (hfst θ hθ))
    fun θ hθ => hsmall _ (hfst θ hθ)
  obtain ⟨hθV', -, hqball, -, hθloc⟩ := hsub (hmem θ (Ioo_subset_Icc_self hθ))
  have hqe : (σ θ, h (σ θ)) = q θ := Prod.ext rfl heq.symm
  refine ⟨θ, hθ, σ θ, hqe ▸ hqball, by rw [hqe, hGq θ hθV'], ?_, fun θ' hθ' s' hs' hs => ?_⟩
  · rw [hvel θ hθV' (hθloc.mdifferentiableAt (by simp)),
      show (fun u => G (u, h u)) = G ∘ fun u => (u, h u) from rfl,
      curveVelocity_comp (G := G) (q := fun u => (u, h u))
        (hqe ▸ hθloc.mdifferentiableAt (by simp))
        ((hasDerivAt_id' (σ θ)).prodMk (hdiff _ (hfst θ (Ioo_subset_Icc_self hθ))).hasDerivAt)
        EventuallyEq.rfl]
    suffices ∀ y, y = q θ → signedArea (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G (q θ) (deriv q θ))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G y ((1 : ℝ), deriv h (σ θ))) ≠ 0 from this _ hqe
    rintro _ rfl
    refine (signedArea_map _ _ _).trans_ne (mul_ne_zero (fun h0 => hne ?_)
      (signedArea_unit_ne_zero (hθloc.bijective_mfderiv (by simp)).1))
    have h1 : (deriv q θ).1 * deriv h (σ θ) - (deriv q θ).2 * 1 = 0 := h0
    show (deriv q θ).2 - deriv h (σ θ) * (deriv q θ).1 = 0
    linear_combination -h1
  · refine huniq θ' hθ' ?_
    obtain ⟨hθV'', -, hqball', -, -⟩ := hsub (hmem θ' hθ')
    have := hinj hqball' hs' ((hGq θ' hθV'').trans hs)
    simp [hg, hσ, this]

end Surgery

end FloerAnalysis
