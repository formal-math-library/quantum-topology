/-
Lemmas only: the zero angle on the surface of a tube with tunnels is a regular level.
-/
import Canon.Lemmas.FloerApplications.LensSpace.Integral.LevelCircle
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.TubeFrame

/-!
# An angle on the surface of a tube with tunnels

Let an angle in the complement of a knot be the direction of the disc coordinate on the boundary
torus of a tube and a function `τ` of the first coordinate in the charts of tunnels, where `τ`
vanishes to the first order only at zero and has absolute value less than half a turn.  On the
surface of the tube with the tunnels the sine of the angle has nonzero differential wherever the
angle is zero: it changes along the meridians, and along the circles around the tunnels.

## Main results

* `FarFloer.LensSpace.deriv_sin_sideAngle_ne_zero`: the change along a circle around a tunnel.
* `FarFloer.LensSpace.mfderiv_sinAngle_ne_zero`: the differential.
-/

open Set Filter Function Topology Manifold3 Manifold3.TunnelFilling
open scoped Manifold ContDiff Real

noncomputable section

namespace FarFloer.LensSpace

open FloerAnalysis FloerAnalysis.Surgery FloerAnalysis.Diag

/-- An angle of absolute value less than half a turn is `1` only at zero. -/
theorem eq_zero_of_exp_eq_one {x : ℝ} (hx : |x| < π) (h : Circle.exp x = 1) : x = 0 := by
  obtain ⟨k, rfl⟩ := Circle.exp_eq_one.1 h
  rw [abs_mul, abs_of_pos Real.two_pi_pos] at hx
  have hk : |(k : ℝ)| < 1 := by nlinarith [Real.pi_pos, abs_nonneg (k : ℝ)]
  have hk0 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hk)
  simp [hk0]

/-- **Along a circle around a tunnel the sine of the angle changes at its zeros.** -/
theorem deriv_sin_sideAngle_ne_zero {τ : ℝ → ℝ} (hτ : deriv τ 0 ≠ 0)
    (hτ0 : ∀ x, τ x = 0 → x = 0) (hτb : ∀ x, |τ x| < π) {ρ r : ℝ} (hρ : 0 < ρ)
    (h : Circle.exp (τ (ρ * Real.cos r)) = 1) :
    deriv (fun x => Real.sin (τ (ρ * Real.cos x))) r ≠ 0 := by
  have hz := eq_zero_of_exp_eq_one (hτb _) h
  have h0 : ρ * Real.cos r = 0 := hτ0 _ hz
  have hc : Real.cos r = 0 := (mul_eq_zero.1 h0).resolve_left hρ.ne'
  have hd : HasDerivAt (fun x => Real.sin (τ (ρ * Real.cos x)))
      (Real.cos (τ (ρ * Real.cos r)) * (deriv τ 0 * (ρ * -Real.sin r))) r :=
    ((differentiableAt_of_deriv_ne_zero hτ).hasDerivAt.comp_of_eq r
      ((Real.hasDerivAt_cos r).const_mul ρ) h0.symm).sin
  rw [hz, Real.cos_zero, one_mul] at hd
  rw [hd.deriv]
  refine mul_ne_zero hτ (mul_ne_zero hρ.ne' (neg_ne_zero.2 fun hs => ?_))
  simpa [hc, hs] using Real.sin_sq_add_cos_sq r

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y]
  {K : Knot.Link (𝓡 3) Y 1} {t : ℕ} {T : Knot.Tube K} {φ : Fin t → E3 → Y}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  {C : X × ℝ → Y}

/-- A smooth curve on the surface of a collar lifts near a time to a differentiable curve. -/
theorem exists_lift_curve (hC : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ C)
    (hinj : Injective C) {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    (Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X) {γ : ℝ → Y} {r : ℝ}
    (hγ : ContMDiffAt 𝓘(ℝ) (𝓡 3) ∞ γ r)
    (hsub : ∀ᶠ x in 𝓝 r, γ x ∈ range (level C)) {x₀ : S} (hx₀ : level C (Φ x₀) = γ r) :
    ∃ c : ℝ → S, c r = x₀ ∧ MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) c r ∧
      ∀ᶠ x in 𝓝 r, level C (Φ (c x)) = γ x := by
  obtain ⟨Ψ, hm, he⟩ := hC (Φ x₀, 0)
  have hr : γ r = Ψ (Φ x₀, 0) := hx₀.symm.trans (he hm)
  have ht : γ r ∈ Ψ.target := hr ▸ Ψ.map_source hm
  have hs : ContMDiffAt (𝓡 3) ((𝓡 2).prod 𝓘(ℝ)) ∞ Ψ.symm (γ r) :=
    Ψ.contMDiffOn_invFun.contMDiffAt (Ψ.open_target.mem_nhds ht)
  refine ⟨fun x => Φ.symm (Ψ.symm (γ x)).1, ?_,
    ((Φ.symm.contMDiff.contMDiffAt.comp r (contMDiffAt_fst.comp r
      (hs.comp r hγ))).mdifferentiableAt (by simp)), ?_⟩
  · show Φ.symm (Ψ.symm (γ r)).1 = x₀
    rw [hr, show Ψ.symm (Ψ (Φ x₀, 0)) = (Φ x₀, 0) from Ψ.left_inv hm, Φ.symm_apply_apply]
  · filter_upwards [hsub, hγ.continuousAt.preimage_mem_nhds (Ψ.open_target.mem_nhds ht)]
      with x ⟨z, hz⟩ hxt
    have hCx : C (Ψ.symm (γ x)) = γ x :=
      (he (Ψ.map_target hxt)).trans (Ψ.right_inv hxt)
    have hpair : Ψ.symm (γ x) = (z, (0 : ℝ)) := hinj (hCx.trans hz.symm)
    show level C (Φ (Φ.symm (Ψ.symm (γ x)).1)) = γ x
    rw [Φ.apply_symm_apply, hpair]
    exact hz

variable [T2Space Y]

omit [T2Space Y] in
/-- A point of the surface in a chart of a tunnel between the planes of the feet or on a closed
foot is a point of the side or of the rim of a foot. -/
theorem exists_sidePoint_eq (hφ : IsTunnelCharts T.closedTube φ) {p : Y}
    (hp : p ∈ frontier (tunnelBody T φ))
    (hq : p ∈ ⋃ i, φ i '' (tunnelSide ∪ closedFeet)) :
    ∃ i z u, |z| ≤ 1 ∧ φ i (Surgery.sidePoint z u) = p := by
  obtain ⟨i, hi⟩ := mem_iUnion.1 hq
  obtain ⟨q, hqs, rfl⟩ := hi
  rcases hqs with hqs | ⟨hz, hle⟩
  · rw [tunnelSide_eq] at hqs
    obtain ⟨⟨z, u⟩, ⟨hz, -⟩, rfl⟩ := hqs
    exact ⟨i, z, u, (abs_lt.2 hz).le, rfl⟩
  · have hfr : q ∈ tunnelSide ∪ ({q | |q 2| = 1} \ tunnelFeet) :=
      preimage_frontier_tunnelBody hφ i ▸ hp
    rcases hfr with h | h
    · exact absurd h.1 hz.not_lt
    have h1 : q 0 ^ 2 + q 1 ^ 2 = 1 := le_antisymm hle (not_lt.1 fun hlt => h.2 ⟨hz, hlt⟩)
    obtain ⟨b, hb⟩ := exists_endHeight_eq hz
    obtain ⟨u, hu⟩ := exists_planePoint_eq hb (by rw [h1]; exact one_pos)
    refine ⟨i, endHeight b, u, (abs_endHeight b).le, ?_⟩
    rw [sidePoint_endHeight, ← hu, h1]

omit [T2Space Y] in
/-- The closed circles around a tunnel, rims included, lie on the surface. -/
theorem sidePoint_mem_frontier (hφ : IsTunnelCharts T.closedTube φ) (i : Fin t) {z : ℝ}
    (hz : |z| ≤ 1) (u : Circle) : φ i (Surgery.sidePoint z u) ∈ frontier (tunnelBody T φ) := by
  refine (preimage_frontier_tunnelBody hφ i).ge ?_
  rcases hz.lt_or_eq with h | h
  · refine Or.inl ?_
    rw [tunnelSide_eq]
    exact ⟨(z, u), ⟨abs_lt.1 h, mem_univ _⟩, rfl⟩
  · refine Or.inr ⟨by rw [mem_ofPred_eq, sidePoint_two, h], fun hf => ?_⟩
    have h2 := hf.2
    rw [sidePoint_sq, sideSq_eq_one h] at h2
    exact lt_irrefl _ h2

/-- The value of the sine of the angle at a point with a known angle. -/
theorem im_coe_exp (x : ℝ) : ((Circle.exp x : Circle) : ℂ).im = Real.sin x := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

omit [TopologicalSpace Y] [ChartedSpace E3 Y] [T2Space Y] in
/-- On a circle around a tunnel the sine of the angle is that of `τ` at the first coordinate. -/
theorem im_angle_sidePoint {A : Y → Circle} {τ : ℝ → ℝ}
    (hAφ : ∀ i q, A (φ i q) = Circle.exp (τ (q 0))) (i : Fin t) (z x : ℝ) :
    A (φ i (Surgery.sidePoint z (Circle.exp x))) = Circle.exp (τ (√(sideSq z) * Real.cos x)) := by
  rw [hAφ]
  simp [Surgery.sidePoint, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

/-- **The zero angle is a regular level on the surface.** -/
theorem mfderiv_sinAngle_ne_zero (hφ : IsTunnelCharts T.closedTube φ)
    (hC : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ C) (hinj : Injective C)
    (hr : range (level C) = frontier (tunnelBody T φ)) {S : Type} [TopologicalSpace S]
    [ChartedSpace ℂ S] (Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X) {A : Y → Circle}
    (hh : MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ) fun x => ((A (level C (Φ x)) : Circle) : ℂ).im)
    (hAT : ∀ a s : ℝ, A (T 0 (a, (Circle.exp s : ℂ))) = Circle.exp s) {τ : ℝ → ℝ}
    (hτ : deriv τ 0 ≠ 0) (hτ0 : ∀ x, τ x = 0 → x = 0) (hτb : ∀ x, |τ x| < π)
    (hAφ : ∀ i q, A (φ i q) = Circle.exp (τ (q 0))) {x₀ : S}
    (hx₀ : A (level C (Φ x₀)) = 1) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ) (fun x => ((A (level C (Φ x)) : Circle) : ℂ).im) x₀ ≠ 0 := by
  set p := level C (Φ x₀) with hp
  have hpf : p ∈ frontier (tunnelBody T φ) := hr ▸ mem_range_self _
  suffices key : ∃ (γ : ℝ → Y) (r : ℝ), ContMDiffAt 𝓘(ℝ) (𝓡 3) ∞ γ r ∧
      (∀ᶠ x in 𝓝 r, γ x ∈ range (level C)) ∧ γ r = p ∧
      deriv (fun x => ((A (γ x) : Circle) : ℂ).im) r ≠ 0 by
    obtain ⟨γ, r, hγ, hsub, hγr, hd⟩ := key
    obtain ⟨c, hc0, hc, hce⟩ := exists_lift_curve hC hinj Φ hγ hsub (x₀ := x₀) hγr.symm
    rw [← hc0]
    refine mfderiv_ne_zero_of_deriv_comp (hh _) hc ?_
    rwa [Filter.EventuallyEq.deriv_eq (f := fun x => ((A (γ x) : Circle) : ℂ).im)
      (hce.mono fun x hx => by simp only [hx])]
  by_cases hq : p ∈ ⋃ i, φ i '' (tunnelSide ∪ closedFeet)
  · obtain ⟨i, z, u, hz, hzp⟩ := exists_sidePoint_eq hφ hpf hq
    obtain ⟨r, rfl⟩ := Circle.exp_surjective u
    refine ⟨fun x => φ i (Surgery.sidePoint z (Circle.exp x)), r,
      ((hφ.1 i).1.contMDiff.comp ((isSmoothEmbedding_sidePoint hz).contMDiff.comp
        contMDiff_circleExp)).contMDiffAt,
      Eventually.of_forall fun x => hr ▸ sidePoint_mem_frontier hφ i hz _, hzp, ?_⟩
    simp only [im_angle_sidePoint hAφ, im_coe_exp]
    refine deriv_sin_sideAngle_ne_zero hτ hτ0 hτb (Real.sqrt_pos.2 (sideSq_pos hz)) ?_
    rw [← im_angle_sidePoint hAφ i, hzp, hx₀]
  · obtain ⟨hpT, hpF⟩ : p ∈ T.boundaryTorus 0 ∧ p ∉ ⋃ i, φ i '' tunnelFeet := by
      rw [frontier_tunnelBody hφ] at hpf
      exact hpf.resolve_right fun h => hq (iUnion_mono (fun i => image_mono subset_union_left) h)
    obtain ⟨⟨a, w⟩, ⟨-, hw⟩, hap⟩ := hpT
    rw [mem_sphere_zero_iff_norm] at hw
    obtain ⟨r, hrw⟩ := Circle.exp_surjective ⟨w, mem_sphere_zero_iff_norm.2 hw⟩
    have hwr : (Circle.exp r : ℂ) = w := congrArg Subtype.val hrw
    have hr1 : Circle.exp r = 1 := by rw [← hAT a r, hwr, hap, hx₀]
    have hcont : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ fun x : ℝ => T 0 (a, (Circle.exp x : ℂ)) :=
      (T.contMDiff 0).comp (contMDiff_const.prodMk
        (Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.mul contDiff_const)).contMDiff)
    refine ⟨_, r, hcont.contMDiffAt, ?_, by simp only [hwr]; exact hap, ?_⟩
    · have hF : IsClosed (⋃ i, φ i '' closedFeet) := isClosed_iUnion_of_finite fun i =>
        (isCompact_closedFeet.image (continuous_chart hφ i)).isClosed
      have hpF' : T 0 (a, (Circle.exp r : ℂ)) ∉ ⋃ i, φ i '' closedFeet := by
        rw [hwr, hap]
        exact fun h => hq (iUnion_mono (fun i => image_mono subset_union_right) h)
      filter_upwards [hcont.continuous.continuousAt.preimage_mem_nhds
        (hF.isOpen_compl.mem_nhds hpF')] with x hx
      rw [hr, frontier_tunnelBody hφ]
      refine Or.inl ⟨T.apply_mem_boundaryTorus_iff.2 ⟨rfl, Circle.norm_coe _⟩, fun h => hx ?_⟩
      exact iUnion_mono (fun i => image_mono fun y (hy : y ∈ tunnelFeet) =>
        (⟨hy.1, hy.2.le⟩ : y ∈ closedFeet)) h
    · simp only [hAT, im_coe_exp, Real.deriv_sin]
      obtain ⟨k, rfl⟩ := Circle.exp_eq_one.1 hr1
      rw [Real.cos_int_mul_two_pi]
      exact one_ne_zero

end FarFloer.LensSpace

end
