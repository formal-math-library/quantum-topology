import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.GenericPath
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# Critical points of a slice away from bad points

At a point of a family that is not bad a critical point of the slice is isolated in the slice:
along a direction outside the kernel of the second derivative some first derivative leaves zero to
first order, along one inside it the derivative in that direction does so to second order.  In
two or more dimensions the second derivative does not vanish there.

## Main results

* `WaldhausenSphere.Sweep.eventually_fderiv_slice_ne_zero`
* `WaldhausenSphere.Sweep.fderiv_fderiv_slice_ne_zero`
-/

open Set Filter Metric Module Canon.BirthJet
open scoped Topology ContDiff

namespace WaldhausenSphere.Sweep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {U : Set (ℝ × E)} {G : ℝ × E → ℝ} {t : ℝ} {y : E}

omit [FiniteDimensional ℝ E] in
/-- The derivative of a function on a family along a segment of a slice. -/
theorem hasDerivAt_segment {ψ : ℝ × E → ℝ} (hU : IsOpen U) (hψ : ContDiffOn ℝ ∞ ψ U) {τ : ℝ}
    {k : E} (hτ : (t, y + τ • k) ∈ U) :
    HasDerivAt (fun s => ψ (t, y + s • k)) (spaceD ψ (t, y + τ • k) k) τ := by
  have h2 : HasDerivAt (fun s : ℝ => y + s • k) k τ := by
    simpa using ((hasDerivAt_id τ).smul_const k).const_add y
  have h1 : HasDerivAt (fun s : ℝ => (t, y + s • k)) ((0 : ℝ), k) τ :=
    (hasDerivAt_const τ t).prodMk h2
  simpa [spaceD, Function.comp_def] using
    (differentiableAt_of_mem hU hψ hτ).hasFDerivAt.comp_hasDerivAt τ h1

omit [FiniteDimensional ℝ E] in
/-- A function that vanishes at both ends of a segment of a slice has a zero derivative along it
between. -/
theorem exists_spaceD_eq_zero {ψ : ℝ × E → ℝ} (hU : IsOpen U) (hψ : ContDiffOn ℝ ∞ ψ U) {r : ℝ}
    {k : E} (hr : 0 < r) (hseg : ∀ τ ∈ Icc 0 r, (t, y + τ • k) ∈ U) (h0 : ψ (t, y) = 0)
    (h1 : ψ (t, y + r • k) = 0) : ∃ τ ∈ Ioo 0 r, spaceD ψ (t, y + τ • k) k = 0 := by
  refine exists_hasDerivAt_eq_zero hr (fun τ hτ =>
    (hasDerivAt_segment hU hψ (hseg τ hτ)).continuousAt.continuousWithinAt) (by simp [h0, h1])
    fun τ hτ => hasDerivAt_segment hU hψ (hseg τ (Ioo_subset_Icc_self hτ))

/-- Near a point that is not bad, the slice has no other critical point. -/
theorem eventually_fderiv_slice_ne_zero (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (hz : (t, y) ∈ U) (h0 : spaceD G (t, y) = 0) (hbad : ¬IsBadJet G (t, y)) :
    ∀ᶠ w in 𝓝 y, w ≠ y → fderiv ℝ (fun x => G (t, x)) w ≠ 0 := by
  have hseg : Continuous fun p : ℝ × E => (t, y + p.1 • p.2) := by fun_prop
  have hone : ∀ h ∈ sphere (0 : E) 1, ∀ᶠ p : ℝ × E in 𝓝 (0, h), 0 < p.1 →
      (t, y + p.1 • p.2) ∈ U → spaceD G (t, y + p.1 • p.2) ≠ 0 := by
    intro h hh
    have hh0 : h ≠ 0 := ne_zero_of_mem_sphere one_ne_zero ⟨h, hh⟩
    have hat : (t, y + (0 : ℝ) • h) = (t, y) := by simp
    have hinU : ∀ᶠ p : ℝ × E in 𝓝 (0, h), (t, y + p.1 • p.2) ∈ U :=
      hseg.continuousAt.eventually (hU.mem_nhds (show (t, y + (0 : ℝ) • h) ∈ U from hat.symm ▸ hz))
    by_cases hk : spaceD (dir h G) (t, y) = 0
    · -- inside the kernel
      have hψ := contDiffOn_dir hU hG h
      have hS₁ := contDiffOn_spaceD hU hψ
      set S₁ := spaceD (dir h G)
      set S₂ : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ := fun w => (fderiv ℝ S₁ w).comp (.inr ℝ ℝ E)
      have hS₂ : ContinuousOn S₂ U :=
        ((hS₁.fderiv_of_isOpen hU (m := ∞) (by simp)).clm_comp contDiffOn_const).continuousOn
      have hval : S₂ (t, y) h h = dir h (dir h (dir h G)) (t, y) := by
        have hd : DifferentiableAt ℝ S₁ (t, y) :=
          (hS₁.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
        show _ = fderiv ℝ (fun w => S₁ w h) (t, y) ((0 : ℝ), h)
        rw [fderiv_clm_apply hd (differentiableAt_const h)]
        simp [S₂]
      have hne : S₂ (t, y) h h ≠ 0 := fun h' => hbad ⟨h, ⟨hh0, h0, hk⟩, .inl (hval ▸ h')⟩
      have hc : ContinuousAt (fun p : ℝ × E => S₂ (t, y + p.1 • p.2) p.2 p.2) (0, h) :=
        ((ContinuousAt.comp' (hat.symm ▸ hS₂.continuousAt (hU.mem_nhds hz))
          hseg.continuousAt).clm_apply continuousAt_snd).clm_apply continuousAt_snd
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
        ((hc.eventually_ne (by simpa using hne)).and hinU)
      filter_upwards [ball_mem_nhds _ hε] with p hp hp0 _ hcrit
      have hin : ∀ τ ∈ Icc 0 p.1, ((τ, p.2) : ℝ × E) ∈ ball ((0 : ℝ), h) ε := fun τ hτ => by
        rw [mem_ball, Prod.dist_eq, max_lt_iff] at hp ⊢
        refine ⟨lt_of_le_of_lt ?_ hp.1, hp.2⟩
        simp [abs_of_nonneg hτ.1, abs_of_pos hp0, hτ.2]
      obtain ⟨τ₁, hτ₁, hd₁⟩ := exists_spaceD_eq_zero hU hψ hp0
        (fun τ hτ => (hball _ (hin τ hτ)).2) (by simp [dir, h0]) (by simp [dir, hcrit])
      have hS₁k : ContDiffOn ℝ ∞ (fun w => S₁ w p.2) U := hS₁.clm_apply contDiffOn_const
      obtain ⟨τ₂, hτ₂, hd₂⟩ := exists_spaceD_eq_zero hU hS₁k hτ₁.1
        (fun τ hτ => (hball _ (hin τ ⟨hτ.1, hτ.2.trans hτ₁.2.le⟩)).2) (by simp [hk]) hd₁
      have hd : DifferentiableAt ℝ S₁ (t, y + τ₂ • p.2) :=
        (hS₁.contDiffAt (hU.mem_nhds
          (hball _ (hin τ₂ ⟨hτ₂.1.le, hτ₂.2.le.trans hτ₁.2.le⟩)).2)).differentiableAt (by simp)
      refine (hball _ (hin τ₂ ⟨hτ₂.1.le, hτ₂.2.le.trans hτ₁.2.le⟩)).1 ?_
      rw [spaceD, fderiv_clm_apply hd (differentiableAt_const _)] at hd₂
      simpa [S₂] using hd₂
    · -- outside it
      obtain ⟨a, ha⟩ : ∃ a, spaceD (dir h G) (t, y) a ≠ 0 := by
        by_contra! h'
        exact hk (ContinuousLinearMap.ext h')
      rw [spaceD_dir_comm hU hG hz h a] at ha
      have hψ := contDiffOn_dir hU hG a
      have hc : ContinuousAt (fun p : ℝ × E => spaceD (dir a G) (t, y + p.1 • p.2) p.2) (0, h) :=
        (ContinuousAt.comp' (hat.symm ▸ (contDiffOn_spaceD hU hψ).continuousOn.continuousAt
          (hU.mem_nhds hz)) hseg.continuousAt).clm_apply continuousAt_snd
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
        ((hc.eventually_ne (by simpa using ha)).and hinU)
      filter_upwards [ball_mem_nhds _ hε] with p hp hp0 _ hcrit
      have hin : ∀ τ ∈ Icc 0 p.1, ((τ, p.2) : ℝ × E) ∈ ball ((0 : ℝ), h) ε := fun τ hτ => by
        rw [mem_ball, Prod.dist_eq, max_lt_iff] at hp ⊢
        refine ⟨lt_of_le_of_lt ?_ hp.1, hp.2⟩
        simp [abs_of_nonneg hτ.1, abs_of_pos hp0, hτ.2]
      obtain ⟨τ, hτ, hd⟩ := exists_spaceD_eq_zero hU hψ hp0
        (fun τ hτ => (hball _ (hin τ hτ)).2) (by simp [dir, h0]) (by simp [dir, hcrit])
      exact (hball _ (hin τ (Ioo_subset_Icc_self hτ))).1 hd
  have hall := (isCompact_sphere (0 : E) 1).eventually_forall_of_forall_eventually
    (x₀ := (0 : ℝ)) (P := fun r k => 0 < r → (t, y + r • k) ∈ U → spaceD G (t, y + r • k) ≠ 0) hone
  have hnorm : Tendsto (fun w => ‖w - y‖) (𝓝 y) (𝓝 0) :=
    (by fun_prop : Continuous fun w : E => ‖w - y‖).tendsto' y 0 (by simp)
  filter_upwards [hnorm.eventually hall,
    (Continuous.prodMk_right t).continuousAt.eventually (hU.mem_nhds hz)] with w hw hwU hne
  have hr : 0 < ‖w - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hk : ‖w - y‖⁻¹ • (w - y) ∈ sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne']
  have heq : y + ‖w - y‖ • ‖w - y‖⁻¹ • (w - y) = w := by
    rw [smul_inv_smul₀ hr.ne', add_sub_cancel]
  have := hw _ hk hr (by rwa [heq])
  rwa [heq, spaceD_eq_fderiv_slice (differentiableAt_of_mem hU hG hwU)] at this

omit [FiniteDimensional ℝ E] in
/-- At a critical point that is not bad the second derivative of the slice does not vanish, in two
or more dimensions. -/
theorem fderiv_fderiv_slice_ne_zero (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U) (hz : (t, y) ∈ U)
    (h0 : spaceD G (t, y) = 0) (hbad : ¬IsBadJet G (t, y)) (hE : 2 ≤ finrank ℝ E) :
    fderiv ℝ (fderiv ℝ fun x => G (t, x)) y ≠ 0 := by
  intro hH
  have hall : ∀ v : E, v ≠ 0 → IsDegenerateJet G (t, y) v := fun v hv =>
    ⟨hv, h0, ContinuousLinearMap.ext fun u => by
      rw [spaceD_dir_eq_fderiv_slice hU hG hz u v, hH]
      simp⟩
  have : Nontrivial E := nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  have hlt : Submodule.span ℝ {u} < ⊤ := lt_top_iff_ne_top.2 fun htop => by
    have h1 := finrank_span_singleton (K := ℝ) hu
    rw [htop, finrank_top] at h1
    omega
  obtain ⟨v, -, hv⟩ := SetLike.exists_of_lt hlt
  have hv0 : v ≠ 0 := fun e => hv (e ▸ zero_mem _)
  obtain ⟨a, rfl⟩ := IsBirthJet.eq_smul hU hG hz ⟨⟨u, hall u hu⟩, hbad⟩ (hall u hu) (hall v hv0)
  exact hv (Submodule.smul_mem _ a (Submodule.mem_span_singleton_self u))

end WaldhausenSphere.Sweep
