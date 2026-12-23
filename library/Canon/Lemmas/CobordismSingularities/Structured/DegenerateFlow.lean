import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.ODE.Gronwall

/-!
# Degenerate one-parameter deformations of immersions

A one-parameter deformation of an immersion that has no larger rank only slides the immersed
manifold along itself.  If its velocity at one point is then a continuously differentiable function
of the place on the manifold and vanishes at that point, Grönwall's inequality keeps the point
where it is.

## Main result

* `CobordismSingularities.eventually_eq_of_not_injective`: the point stays.
-/

open Filter Set
open scoped Topology

namespace CobordismSingularities

/-- If the deformation `Q` of an immersion at `(s₀, τ)` has no injective derivative for later
times, and moves the point of `s₀` with velocity `Z s` while that point is the point of `s`,
where `Z` is continuously differentiable with `Z s₀ = 0`, then the point of `s₀` does not move
shortly after `τ`. -/
theorem eventually_eq_of_not_injective {S E : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [FiniteDimensional ℝ S] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Q : S × ℝ → E} {Z : S → E} {s₀ : S} {τ : ℝ} (hQ : ContDiffAt ℝ 1 Q (s₀, τ))
    (hinj : ∀ v, fderiv ℝ Q (s₀, τ) (v, 0) = 0 → v = 0)
    (hdeg : ∀ᶠ p in 𝓝 (s₀, τ), τ < p.2 → ¬ Function.Injective (fderiv ℝ Q p))
    (hZ : ContDiffAt ℝ 1 Z s₀) (hZ0 : Z s₀ = 0)
    (hdot : ∀ᶠ p in 𝓝 (s₀, τ), τ ≤ p.2 → Q (p.1, τ) = Q (s₀, p.2) →
      fderiv ℝ Q (s₀, p.2) (0, 1) = Z p.1) :
    ∀ᶠ a in 𝓝[≥] τ, Q (s₀, a) = Q (s₀, τ) := by
  obtain ⟨L₀, hL₀⟩ := LinearMap.exists_leftInverse_of_injective
    ((fderiv ℝ Q (s₀, τ) : S × ℝ →ₗ[ℝ] E).comp (LinearMap.inl ℝ S ℝ))
    (LinearMap.ker_eq_bot'.2 hinj)
  let L : E →L[ℝ] S := LinearMap.toContinuousLinearMap L₀
  have hL : ∀ v, L (fderiv ℝ Q (s₀, τ) (v, 0)) = v := fun v ↦ LinearMap.congr_fun hL₀ v
  -- the chart that reads a point along the immersion and keeps the time
  let ψ : S × ℝ → S × ℝ := fun p ↦ (L (Q p), p.2)
  let D : S × ℝ →L[ℝ] S × ℝ :=
    (L.comp (fderiv ℝ Q (s₀, τ))).prod (ContinuousLinearMap.snd ℝ S ℝ)
  have hD : Function.Injective D := by
    refine (injective_iff_map_eq_zero D).2 ?_
    rintro ⟨v, w⟩ h
    obtain ⟨h₁, rfl⟩ : L (fderiv ℝ Q (s₀, τ) (v, w)) = 0 ∧ w = 0 := Prod.ext_iff.1 h
    rw [hL] at h₁
    exact Prod.ext h₁ rfl
  let e : (S × ℝ) ≃L[ℝ] S × ℝ :=
    (LinearEquiv.ofInjectiveEndo (D : S × ℝ →ₗ[ℝ] S × ℝ) hD).toContinuousLinearEquiv
  have hψ : ContDiffAt ℝ 1 ψ (s₀, τ) := (L.contDiff.contDiffAt.comp _ hQ).prodMk contDiffAt_snd
  have hψ' : HasFDerivAt ψ (e : S × ℝ →L[ℝ] S × ℝ) (s₀, τ) :=
    (L.hasFDerivAt.comp _ (hQ.differentiableAt one_ne_zero).hasFDerivAt).prodMk hasFDerivAt_snd
  have hstr := hψ.hasStrictFDerivAt' hψ' one_ne_zero
  let φ : S × ℝ → S × ℝ := hψ.localInverse hψ' one_ne_zero
  let z₀ : S := L (Q (s₀, τ))
  have hφ : ContDiffAt ℝ 1 φ (z₀, τ) := hψ.to_localInverse hψ' one_ne_zero
  have hφ₀ : φ (z₀, τ) = (s₀, τ) := hψ.localInverse_apply_image hψ' one_ne_zero
  have hleft : ∀ᶠ p in 𝓝 (s₀, τ), φ (ψ p) = p := hstr.eventually_left_inverse
  have hright : ∀ᶠ y in 𝓝 (z₀, τ), ψ (φ y) = y := hstr.eventually_right_inverse
  have hφt : Tendsto φ (𝓝 (z₀, τ)) (𝓝 (s₀, τ)) := hφ₀ ▸ hφ.continuousAt
  -- read in the chart, the deformation does not depend on the time
  have hvel : ∀ᶠ y in 𝓝 (z₀, τ), ContDiffAt ℝ 1 (Q ∘ φ) y ∧
      (τ < y.2 → fderiv ℝ (Q ∘ φ) y (0, 1) = 0) := by
    filter_upwards [hφ.eventually (by simp), hφt.eventually (hQ.eventually (by simp)),
      hφt.eventually hleft.eventually_nhds, hφt.eventually hdeg, hright] with y hφy hQy hid hdy hy
    refine ⟨hQy.comp y hφy, fun hlt ↦ ?_⟩
    have ht : (φ y).2 = y.2 := (congrArg Prod.snd hy :)
    have hni := hdy (ht.symm ▸ hlt)
    rw [injective_iff_map_eq_zero] at hni
    push Not at hni
    obtain ⟨w, hw, hw0⟩ := hni
    have hQd := (hQy.differentiableAt one_ne_zero).hasFDerivAt
    have hψd : HasFDerivAt ψ ((L.comp (fderiv ℝ Q (φ y))).prod (ContinuousLinearMap.snd ℝ S ℝ))
        (φ y) := (L.hasFDerivAt.comp _ hQd).prodMk hasFDerivAt_snd
    have hφd : HasFDerivAt φ (fderiv ℝ φ y) (ψ (φ y)) := by
      rw [hy]; exact (hφy.differentiableAt one_ne_zero).hasFDerivAt
    have hw' : fderiv ℝ φ y (0, w.2) = w := by
      have h := congrArg (fun A : S × ℝ →L[ℝ] S × ℝ ↦ A w) ((hφd.comp (φ y) hψd).unique
        ((hasFDerivAt_id (φ y)).congr_of_eventuallyEq hid))
      simpa [hw] using h
    have hne : w.2 ≠ 0 := fun h0 ↦ hw0 (by rw [← hw', h0, Prod.mk_zero_zero, map_zero])
    rw [fderiv_comp y (hQy.differentiableAt one_ne_zero) (hφy.differentiableAt one_ne_zero)]
    have hsmul : w.2 • fderiv ℝ Q (φ y) (fderiv ℝ φ y (0, 1)) = 0 := by
      rw [← map_smul, ← map_smul,
        show w.2 • ((0, 1) : S × ℝ) = (0, w.2) from Prod.ext (smul_zero _) (mul_one _), hw', hw]
    exact (smul_eq_zero.1 hsmul).resolve_left hne
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hvel
  have hconst : ∀ z ∈ Metric.ball z₀ δ, ∀ a ∈ Ico τ (τ + δ),
      (Q ∘ φ) (z, a) = (Q ∘ φ) (z, τ) := by
    intro z hz a ha
    have hmem : ∀ x ∈ Icc τ a, (z, x) ∈ Metric.ball (z₀, τ) δ := fun x hx ↦ by
      refine Metric.mem_ball.2 (max_lt (Metric.mem_ball.1 hz) ?_)
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hx.1)]
      linarith [hx.2, ha.2]
    have hd : ∀ x ∈ Icc τ a, HasDerivAt (fun x ↦ (Q ∘ φ) (z, x))
        (fderiv ℝ (Q ∘ φ) (z, x) (0, 1)) x := fun x hx ↦
      ((hball _ (hmem x hx)).1.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt x
        ((hasDerivAt_const x z).prodMk (hasDerivAt_id x))
    refine constant_of_has_deriv_right_zero (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ ?_) a ⟨ha.1, le_rfl⟩
    have hzero : fderiv ℝ (Q ∘ φ) (z, x) (0, 1) = 0 := by
      refine tendsto_nhds_unique (f := fun y ↦ fderiv ℝ (Q ∘ φ) (z, y) (0, 1)) (l := 𝓝[>] x) ?_
        (tendsto_const_nhds.congr' ?_)
      · exact (((hball _ (hmem x (Ico_subset_Icc_self hx))).1.continuousAt_fderiv one_ne_zero).comp
          (f := fun y ↦ (z, y)) (continuous_const.prodMk continuous_id).continuousAt
          |>.clm_apply continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioc_mem_nhdsGT hx.2] with y hy
        exact ((hball _ (hmem y ⟨hx.1.trans hy.1.le, hy.2⟩)).2 (hx.1.trans_lt hy.1)).symm
    simpa [hzero] using (hd x (Ico_subset_Icc_self hx)).hasDerivWithinAt (s := Ici x)
  -- the velocity of the point is a Lipschitz function of its place in the chart
  let g : S → S := fun z ↦ L (Z (φ (z, τ)).1)
  have hg : ContDiffAt ℝ 1 g z₀ := by
    have h₁ : ContDiffAt ℝ 1 (fun z ↦ (φ (z, τ)).1) z₀ :=
      contDiffAt_fst.comp z₀ (hφ.comp z₀ (contDiffAt_id.prodMk contDiffAt_const))
    exact L.contDiff.contDiffAt.comp z₀ (ContDiffAt.comp z₀ (by simpa [hφ₀] using hZ) h₁)
  have hg₀ : g z₀ = 0 := by simp [g, hφ₀, hZ0]
  obtain ⟨C, t, ht, hlip⟩ := hg.exists_lipschitzOnWith
  let u : ℝ → S := fun a ↦ L (Q (s₀, a))
  have hline : Tendsto (fun a ↦ (s₀, a)) (𝓝 τ) (𝓝 (s₀, τ)) :=
    (continuous_const.prodMk continuous_id).tendsto τ
  have hut : Tendsto u (𝓝 τ) (𝓝 z₀) :=
    (L.continuous.tendsto _).comp (hQ.continuousAt.tendsto.comp hline)
  have hflow : ∀ᶠ a in 𝓝 τ, τ ≤ a → Q (s₀, a) = Q (φ (u a, τ)) ∧
      HasDerivAt u (g (u a)) a ∧ u a ∈ t := by
    have hy : Tendsto (fun a ↦ (u a, τ)) (𝓝 τ) (𝓝 (z₀, τ)) := hut.prodMk_nhds tendsto_const_nhds
    have hp : Tendsto (fun a ↦ ((φ (u a, τ)).1, a)) (𝓝 τ) (𝓝 (s₀, τ)) :=
      ((continuous_fst.tendsto (s₀, τ)).comp (hφt.comp hy)).prodMk_nhds tendsto_id
    filter_upwards [hline.eventually hleft, hline.eventually (hQ.eventually (by simp)),
      hy.eventually hright, hp.eventually hdot, hut.eventually (Metric.ball_mem_nhds z₀ hδ),
      Iio_mem_nhds (show τ < τ + δ by linarith), hut.eventually ht]
      with a hψa hQa hψu hdota hz haδ hat ha
    have heq : Q (s₀, a) = Q (φ (u a, τ)) := by
      have h := hconst (u a) hz a ⟨ha, haδ⟩
      rwa [Function.comp_apply, show φ (u a, a) = (s₀, a) from hψa] at h
    refine ⟨heq, ?_, hat⟩
    have h2 : (φ (u a, τ)).2 = τ := (congrArg Prod.snd hψu :)
    have hvel' : fderiv ℝ Q (s₀, a) (0, 1) = Z (φ (u a, τ)).1 :=
      hdota ha ((congrArg Q (show ((φ (u a, τ)).1, τ) = φ (u a, τ) from
        Prod.ext rfl h2.symm)).trans heq.symm)
    show HasDerivAt u (L (Z (φ (u a, τ)).1)) a
    rw [← hvel']
    exact L.hasFDerivAt.comp_hasDerivAt a ((hQa.differentiableAt one_ne_zero).hasFDerivAt
      |>.comp_hasDerivAt a ((hasDerivAt_const a s₀).prodMk (hasDerivAt_id a)))
  obtain ⟨b, hb, hsub⟩ := Metric.eventually_nhds_iff_ball.1 hflow
  filter_upwards [Icc_mem_nhdsGE (show τ < τ + b / 2 by linarith)] with a ha
  have hI : ∀ x ∈ Icc τ (τ + b / 2), Q (s₀, x) = Q (φ (u x, τ)) ∧
      HasDerivAt u (g (u x)) x ∧ u x ∈ t := fun x hx ↦ hsub x (by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hx.1)]
    linarith [hx.2]) hx.1
  have hu : u a - z₀ = 0 := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (f := fun x ↦ u x - z₀) (f' := fun x ↦ g (u x)) (K := C)
    (fun x hx ↦ (hI x hx).2.1.continuousAt.continuousWithinAt.sub continuousWithinAt_const)
    (fun x hx ↦ ((hI x (Ico_subset_Icc_self hx)).2.1.sub_const z₀).hasDerivWithinAt)
    (sub_self _) (fun x hx ↦ by
      simpa [hg₀] using hlip.norm_sub_le (hI x (Ico_subset_Icc_self hx)).2.2 (mem_of_mem_nhds ht))
    a ha
  rw [(hI a ha).1, sub_eq_zero.1 hu, hφ₀]

end CobordismSingularities
