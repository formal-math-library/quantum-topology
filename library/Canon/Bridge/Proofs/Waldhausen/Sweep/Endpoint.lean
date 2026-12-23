import Canon.Bridge.Proofs.Waldhausen.Sweep.DiscFlattening
import Canon.Bridge.Proofs.Waldhausen.Sweep.Labels

/-!
# The label of a height that is flat on a compressing disc

A height proportional to a flat coordinate on a compressing disc has, near the rim of the disc,
no zeros on the surface but the rim, and is regular there.  So for a small change of the height
and a nearby level a loop of that level is homotopic in the surface to the rim.

## Main results

* `WaldhausenSphere.Sweep.exists_larger_disc`
* `WaldhausenSphere.Sweep.eventually_exists_rim_loop`
-/

open Set Filter Topology Function Metric Module Canon Manifold3.Sweep
open scoped Manifold ContDiff

noncomputable section

namespace WaldhausenSphere.Sweep

/-- A smooth disc across the surface with rim on it, whose open disc is off the surface and which
lies in `S`, essential in the surface. -/
structure IsCompressingDisc (G : RegularFunction) (S : Set (EuclideanSpace ℝ (Fin 3))) (D : ℂ →
    (EuclideanSpace ℝ (Fin 3))) : Prop where
  exists_contDiffOn : ∃ U, IsOpen U ∧ closedBall 0 1 ⊆ U ∧ ContDiffOn ℝ ∞ D U
  injOn : InjOn D (closedBall 0 1)
  injective_fderiv : ∀ z ∈ closedBall (0 : ℂ) 1, Injective (fderiv ℝ D z)
  toFun_rim : ∀ z ∈ sphere (0 : ℂ) 1, G.toFun (D z) = 0
  transverse : ∀ z ∈ sphere (0 : ℂ) 1, fderiv ℝ (G.toFun ∘ D) z ≠ 0
  toFun_ne_zero : ∀ z ∈ ball (0 : ℂ) 1, G.toFun (D z) ≠ 0
  mapsTo : MapsTo D (closedBall 0 1) S
  not_spansIn : ¬SpansIn D {x | G.toFun x = 0}

/-- A smooth embedded closed disc extends to a larger one. -/
theorem exists_larger_disc {D : ℂ → (EuclideanSpace ℝ (Fin 3))} {U : Set ℂ} (hU : IsOpen U) (hBU :
    closedBall 0 1 ⊆ U)
    (hD : ContDiffOn ℝ ∞ D U) (hinj : InjOn D (closedBall 0 1))
    (hd : ∀ z ∈ closedBall (0 : ℂ) 1, Injective (fderiv ℝ D z)) :
    ∃ ρ, 1 < ρ ∧ closedBall 0 ρ ⊆ U ∧ InjOn D (closedBall 0 ρ) ∧
      ∀ z ∈ closedBall (0 : ℂ) ρ, Injective (fderiv ℝ D z) := by
  set O := {z ∈ U | Injective (fderiv ℝ D z)}
  have hO : IsOpen O := (hD.continuousOn_fderiv_of_isOpen hU (by simp)).isOpen_inter_preimage hU
    ContinuousLinearMap.isOpen_injective
  obtain ⟨V, hV, hBV, hVinj⟩ := hinj.exists_isOpen_superset (isCompact_closedBall _ _)
    (fun z hz => hD.continuousOn.continuousAt (hU.mem_nhds (hBU hz))) fun z hz => by
      obtain ⟨L, hL⟩ := (fderiv ℝ D z).toLinearMap.exists_leftInverse_of_injective
        (LinearMap.ker_eq_bot.2 (hd z hz))
      have hstrict : HasStrictFDerivAt (fun w => L.toContinuousLinearMap (D w))
          ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) z :=
        (L.toContinuousLinearMap.hasStrictFDerivAt.comp z
          ((hD.contDiffAt (hU.mem_nhds (hBU hz))).hasStrictFDerivAt (by simp))).congr_fderiv
            (ContinuousLinearMap.ext fun v => LinearMap.congr_fun hL v)
      refine ⟨(hstrict.toOpenPartialHomeomorph _).source,
        (hstrict.toOpenPartialHomeomorph _).open_source.mem_nhds
          hstrict.mem_toOpenPartialHomeomorph_source, fun a ha b hb e => ?_⟩
      exact (hstrict.toOpenPartialHomeomorph _).injOn ha hb (congrArg L.toContinuousLinearMap e)
  obtain ⟨c, hc, hsub⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_cthickening_subset_open
    (hV.inter hO) fun z hz => ⟨hBV hz, hBU hz, hd z hz⟩
  rw [cthickening_closedBall hc.le zero_le_one] at hsub
  exact ⟨c + 1, by linarith, fun z hz => (hsub hz).2.1, hVinj.mono fun z hz => (hsub hz).1,
    fun z hz => (hsub hz).2.2⟩

/-- The differential of a function vanishing on the unit circle is radial there. -/
theorem fderiv_radial_ne_zero {ψ : ℂ → ℝ} {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1)
    (hd : DifferentiableAt ℝ ψ z) (h0 : ∀ w ∈ sphere (0 : ℂ) 1, ψ w = 0) (hne : fderiv ℝ ψ z ≠ 0) :
    fderiv ℝ ψ z z ≠ 0 := by
  have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
  have hI : fderiv ℝ ψ z (Complex.I * z) = 0 := by
    have h1 : HasDerivAt (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I) * z)
      (Complex.I * z) 0 := by
      have := (((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const Complex.I).cexp.mul_const z
      simpa using this
    have h2 := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 h1 (by simp)
    have h3 : (ψ ∘ fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I) * z) = fun _ => 0 :=
      funext fun θ => h0 _ (by simp [Complex.norm_exp, hz1])
    rw [h3] at h2
    exact h2.unique (hasDerivAt_const 0 0)
  intro h
  refine hne (ContinuousLinearMap.ext fun v => ?_)
  have hv : v = ((v / z).re) • z + ((v / z).im) • (Complex.I * z) := by
    have hz0 : z ≠ 0 := fun e => by simp [e] at hz1
    rw [Complex.real_smul, Complex.real_smul, ← mul_assoc, ← add_mul, Complex.re_add_im,
      div_mul_cancel₀ _ hz0]
  rw [hv, map_add, map_smul, map_smul, h, hI]
  simp

/-- About each point of the rim the surface and the plane of the disc meet in the rim alone. -/
theorem eventually_mem_rim {G : RegularFunction} {S : Set (EuclideanSpace ℝ (Fin 3))} {D : ℂ →
    (EuclideanSpace ℝ (Fin 3))}
    (hD : IsCompressingDisc G S D) {ρ : ℝ} (hρ : 1 < ρ) (hinj : InjOn D (closedBall 0 ρ))
    (hc : ContinuousOn D (closedBall 0 ρ))
    {H : EuclideanSpace ℝ (Fin 3) ≃ₘ[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hflat : ∀ w ∈ closedBall (0 : ℂ) ρ, H (D w) 2 = 0) {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) :
    ∀ᶠ x in 𝓝 (D z), G.toFun x = 0 → H x 2 = 0 → x ∈ D '' sphere 0 1 := by
  have hzρ : z ∈ ball (0 : ℂ) ρ :=
    mem_ball_zero_iff.2 ((mem_sphere_zero_iff_norm.1 hz).le.trans_lt hρ)
  obtain ⟨U, hU, hBU, hDU⟩ := hD.exists_contDiffOn
  have hzU : z ∈ U := hBU (sphere_subset_closedBall hz)
  set ψ := G.toFun ∘ D
  have hψ : ContDiffOn ℝ ∞ ψ U := G.contDiff.comp_contDiffOn hDU
  -- only the rim near `z` is on the surface
  have hev : ∀ᶠ p : ℝ × ℂ in 𝓝 (1, z), p.1 • p.2 ∈ U ∧ fderiv ℝ ψ (p.1 • p.2) p.2 ≠ 0 := by
    have hc1 : ContinuousAt (fun p : ℝ × ℂ => p.1 • p.2) (1, z) := by fun_prop
    have hmem : ∀ᶠ p : ℝ × ℂ in 𝓝 (1, z), p.1 • p.2 ∈ U :=
      hc1.preimage_mem_nhds (hU.mem_nhds (by simpa using hzU))
    refine hmem.and ?_
    have hcd : ContinuousAt (fun p : ℝ × ℂ => fderiv ℝ ψ (p.1 • p.2) p.2) (1, z) :=
      (ContinuousAt.comp' (by
        simpa using (hψ.continuousOn_fderiv_of_isOpen hU (by simp)).continuousAt (hU.mem_nhds hzU))
        hc1).clm_apply continuousAt_snd
    refine hcd.eventually_ne ?_
    simpa using fderiv_radial_ne_zero hz ((hψ.contDiffAt (hU.mem_nhds hzU)).differentiableAt
      (by simp)) hD.toFun_rim (hD.transverse z hz)
  obtain ⟨ε, hε, hball⟩ := eventually_nhds_iff_ball.1 hev
  have hrim : ∀ᶠ w in 𝓝 z, G.toFun (D w) = 0 → w ∈ sphere (0 : ℂ) 1 := by
    have hz0 : z ≠ 0 := ne_zero_of_mem_sphere one_ne_zero ⟨z, hz⟩
    have hcont : ContinuousAt (fun w : ℂ => ((‖w‖, ‖w‖⁻¹ • w) : ℝ × ℂ)) z := by
      refine continuous_norm.continuousAt.prodMk ((continuous_norm.continuousAt.inv₀ ?_).smul
        continuousAt_id)
      exact norm_ne_zero_iff.2 hz0
    have hval : ((‖z‖, ‖z‖⁻¹ • z) : ℝ × ℂ) = (1, z) := by simp [mem_sphere_zero_iff_norm.1 hz]
    have hnb : ball ((1 : ℝ), z) ε ∈ 𝓝 ((‖z‖, ‖z‖⁻¹ • z) : ℝ × ℂ) := by
      rw [hval]
      exact ball_mem_nhds _ hε
    filter_upwards [hcont.preimage_mem_nhds hnb,
      isOpen_ne.mem_nhds hz0] with w hw hw0 hGw
    by_contra hne
    rw [mem_sphere_zero_iff_norm] at hne
    set r := ‖w‖
    set k := r⁻¹ • w
    have hr : r ≠ 0 := norm_ne_zero_iff.2 hw0
    have hk : k ∈ sphere (0 : ℂ) 1 := by simp [k, r, hw0]
    have hwk : r • k = w := smul_inv_smul₀ hr w
    have hin : ∀ τ ∈ uIcc r 1, (τ, k) ∈ ball ((1 : ℝ), z) ε := fun τ hτ => by
      rw [mem_preimage, mem_ball, Prod.dist_eq, max_lt_iff] at hw
      rw [mem_ball, Prod.dist_eq, max_lt_iff]
      refine ⟨lt_of_le_of_lt ?_ hw.1, hw.2⟩
      rw [Real.dist_eq, Real.dist_eq, abs_sub_comm, abs_sub_comm _ (1 : ℝ)]
      exact abs_sub_le_of_uIcc_subset_uIcc (uIcc_subset_uIcc hτ right_mem_uIcc)
    have hg : ∀ τ ∈ uIcc r 1, HasDerivAt (fun τ : ℝ => ψ (τ • k)) (fderiv ℝ ψ (τ • k) k) τ := by
      intro τ hτ
      have h1 : HasDerivAt (fun τ : ℝ => τ • k) k τ := by simpa using (hasDerivAt_id τ).smul_const k
      exact ((hψ.contDiffAt (hU.mem_nhds (hball _ (hin τ hτ)).1)).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt τ h1
    have hends : ψ (r • k) = ψ ((1 : ℝ) • k) := by
      rw [hwk, one_smul]
      exact hGw.trans (hD.toFun_rim k hk).symm
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨τ, hτ, hd⟩ := exists_hasDerivAt_eq_zero (f := fun τ : ℝ => ψ (τ • k)) hlt
        (fun τ hτ => (hg τ (Icc_subset_uIcc hτ)).continuousAt.continuousWithinAt) hends
        fun τ hτ => hg τ (Icc_subset_uIcc (Ioo_subset_Icc_self hτ))
      exact (hball _ (hin τ (Icc_subset_uIcc (Ioo_subset_Icc_self hτ)))).2 hd
    · obtain ⟨τ, hτ, hd⟩ := exists_hasDerivAt_eq_zero (f := fun τ : ℝ => ψ (τ • k)) hgt
        (fun τ hτ => (hg τ (Icc_subset_uIcc' hτ)).continuousAt.continuousWithinAt) hends.symm
        fun τ hτ => hg τ (Icc_subset_uIcc' (Ioo_subset_Icc_self hτ))
      exact (hball _ (hin τ (Icc_subset_uIcc' (Ioo_subset_Icc_self hτ)))).2 hd
  -- in the plane of the disc only points of the disc are near
  obtain ⟨δ, hδ, hδball⟩ := Metric.eventually_nhds_iff_ball.1
    (hrim.and (isOpen_ball.eventually_mem hzρ))
  set π : ℂ → ℂ := fun w => planeNumber (H (D w))
  have hVsub : ball z δ ⊆ closedBall 0 ρ := fun w hw => ball_subset_closedBall (hδball w hw).2
  have heq : ∀ x w, w ∈ closedBall (0 : ℂ) ρ → H x 2 = 0 → planeNumber (H x) = π w → x = D w := by
    intro x w hw hx hxw
    simp only [π, planeNumber_apply, Complex.mk.injEq] at hxw
    refine H.injective (PiLp.ext fun i => ?_)
    fin_cases i
    exacts [hxw.1, hxw.2, hx.trans (hflat w hw).symm]
  have hπi : InjOn π (ball z δ) := fun a ha b hb e =>
    hinj (hVsub ha) (hVsub hb) (heq _ b (hVsub hb) (hflat a (hVsub ha)) e)
  have hπo : IsOpen (π '' ball z δ) := isOpen_image_of_planeCharts hasPlaneCharts_plane
    hasPlaneCharts_plane isOpen_ball
    ((planeNumber.continuous.comp H.continuous).comp_continuousOn (hc.mono hVsub)) hπi
  filter_upwards [(planeNumber.continuous.comp H.continuous).continuousAt.preimage_mem_nhds
    (hπo.mem_nhds (⟨z, mem_ball_self hδ, rfl⟩ : π z ∈ π '' ball z δ))] with x hx hGx hHx
  obtain ⟨w, hw, hwx⟩ := hx
  obtain rfl := heq x w (hVsub hw) hHx hwx.symm
  exact mem_image_of_mem D ((hδball w hw).1 hGx)

/-- A small change of a height proportional to the flat coordinate of a compressing disc has on
every nearby level a loop that is essential in the surface and spans a disc on the disc's side. -/
theorem eventually_exists_rim_loop {G : RegularFunction} (hY : IsCompact {x | G.toFun x = 0})
    {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : {x | G.toFun x = 0} ⊆ S)
    {D : ℂ → EuclideanSpace ℝ (Fin 3)} (hD : IsCompressingDisc G S D)
    {ρ : ℝ} (hρ : 1 < ρ) (hinj : InjOn D (closedBall 0 ρ)) (hc : ContinuousOn D (closedBall 0 ρ))
    {H : (EuclideanSpace ℝ (Fin 3)) ≃ₘ[ℝ] (EuclideanSpace ℝ (Fin 3))}
    (hflat : ∀ w ∈ closedBall (0 : ℂ) ρ, H (D w) 2 = 0) {f : (EuclideanSpace ℝ (Fin 3)) → ℝ} {c : ℝ}
    (hc0 : c ≠ 0) (hf : ∀ x, f x = c * H x 2) {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {Q : P × (EuclideanSpace ℝ (Fin 3)) → ℝ} (hQ : ContDiff ℝ ∞ Q) (hQ0 : ∀ x, Q (0, x) = 0) :
    ∀ᶠ q : P × ℝ in 𝓝 0, ∃ u : ℂ → (EuclideanSpace ℝ (Fin 3)), ContinuousOn u (sphere 0 1) ∧
      InjOn u (sphere 0 1) ∧
      (∀ z ∈ sphere (0 : ℂ) 1, G.toFun (u z) = 0 ∧ f (u z) + Q (q.1, u z) = q.2) ∧
      ¬SpansIn u {x | G.toFun x = 0} ∧ SpansIn u S := by
  obtain ⟨U, hU, hBU, hDU⟩ := hD.exists_contDiffOn
  have hDc : ContinuousOn D (sphere 0 1) :=
    hDU.continuousOn.mono (sphere_subset_closedBall.trans hBU)
  have hf' : ContDiff ℝ ∞ f := by
    rw [show f = fun x => c * H x 2 from funext hf]
    exact contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp H.contDiff)
  have hsphρ : ∀ z ∈ sphere (0 : ℂ) 1, z ∈ ball (0 : ℂ) ρ := fun z hz =>
    mem_ball_zero_iff.2 ((mem_sphere_zero_iff_norm.1 hz).le.trans_lt hρ)
  have hfD : ∀ w ∈ closedBall (0 : ℂ) ρ, f (D w) = 0 := fun w hw => by
    rw [hf, hflat w hw, mul_zero]
  -- regular along the rim
  have hsur : ∀ z ∈ sphere (0 : ℂ) 1,
      Surjective ((fderiv ℝ G.toFun (D z)).prod (fderiv ℝ f (D z))) := by
    intro z hz
    have hDd := ((hDU.contDiffAt (hU.mem_nhds (hBU (sphere_subset_closedBall hz)))).differentiableAt
      (by simp)).hasFDerivAt
    have hG1 : (fderiv ℝ G.toFun (D z)).comp (fderiv ℝ D z) = fderiv ℝ (G.toFun ∘ D) z :=
      (((G.contDiff.differentiable (by simp)) (D z)).hasFDerivAt.comp z hDd).fderiv.symm
    have hf1 : (fderiv ℝ f (D z)).comp (fderiv ℝ D z) = 0 := by
      refine (((hf'.differentiable (by simp)) (D z)).hasFDerivAt.comp z hDd).unique ?_
      exact (hasFDerivAt_const (0 : ℝ) z).congr_of_eventuallyEq (eventually_of_mem
        (isOpen_ball.mem_nhds (hsphρ z hz)) fun w hw => hfD w (ball_subset_closedBall hw))
    obtain ⟨a, ha⟩ : ∃ a, fderiv ℝ G.toFun (D z) (fderiv ℝ D z a) ≠ 0 := by
      by_contra! h
      exact hD.transverse z hz (hG1 ▸ ContinuousLinearMap.ext h)
    obtain ⟨b, hb⟩ : ∃ b, fderiv ℝ f (D z) b ≠ 0 := by
      let A := ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).comp (fderiv ℝ H (D z)))
      have hA : HasFDerivAt f (c • A) (D z) := by
        rw [show f = fun x => c * H x 2 from funext hf]
        exact ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp (D z)
          ((H.contDiff.differentiable (by simp)) (D z)).hasFDerivAt).const_mul c
      refine ⟨fderiv ℝ H.symm (H (D z)) (EuclideanSpace.single 2 1), ?_⟩
      have hinv : (fderiv ℝ H (D z)).comp (fderiv ℝ H.symm (H (D z))) = .id ℝ
          (EuclideanSpace ℝ (Fin 3)) := by
        have h1 : HasFDerivAt H (fderiv ℝ H (D z)) (H.symm (H (D z))) := by
          rw [H.symm_apply_apply]
          exact ((H.contDiff.differentiable (by simp)) (D z)).hasFDerivAt
        have h2 := h1.comp (H (D z)) ((H.symm.contDiff.differentiable (by simp)) _).hasFDerivAt
        rw [show H ∘ H.symm = id from funext H.apply_symm_apply] at h2
        exact h2.unique (hasFDerivAt_id _)
      rw [hA.fderiv]
      simp [A, hc0, show fderiv ℝ H (D z) (fderiv ℝ H.symm (H (D z)) (EuclideanSpace.single 2 1)) =
        EuclideanSpace.single 2 1 from DFunLike.congr_fun hinv _]
    rintro ⟨r, s⟩
    have hfa : fderiv ℝ f (D z) (fderiv ℝ D z a) = 0 := DFunLike.congr_fun hf1 a
    refine ⟨(s / fderiv ℝ f (D z) b) • b +
      ((r - s / fderiv ℝ f (D z) b * fderiv ℝ G.toFun (D z) b) /
      fderiv ℝ G.toFun (D z) (fderiv ℝ D z a)) • fderiv ℝ D z a, ?_⟩
    simp [hfa, div_mul_cancel₀ _ ha, div_mul_cancel₀ _ hb]
  -- a window in which the zeros are the rim
  set O := interior {x | G.toFun x = 0 → H x 2 = 0 → x ∈ D '' sphere 0 1}
  have hrimO : D '' sphere 0 1 ⊆ O := by
    rintro _ ⟨z, hz, rfl⟩
    exact mem_interior_iff_mem_nhds.2 (eventually_mem_rim hD hρ hinj hc hflat hz)
  obtain ⟨N, hN, hrimN, hNO⟩ :=
    exists_compact_between ((isCompact_sphere _ _).image_of_continuousOn hDc) isOpen_interior hrimO
  have hev : ∀ᶠ q : P × ℝ in 𝓝 0, ∀ y ∈ Icc (0 : ℝ) 1 ×ˢ (N ∩ {x | G.toFun x = 0}),
      f y.2 + y.1 * (Q (q.1, y.2) - q.2) = 0 → y.2 ∈ interior N ∧
        Surjective ((fderiv ℝ G.toFun y.2).prod
          (fderiv ℝ f y.2 + y.1 • (fderiv ℝ Q (q.1, y.2)).comp (.inr ℝ P
              (EuclideanSpace ℝ (Fin 3))))) := by
    refine (isCompact_Icc.prod (hN.inter_right (isClosed_eq G.contDiff.continuous
      continuous_const))).eventually_forall_of_forall_eventually ?_
    rintro ⟨t, x⟩ ⟨-, hxN, hxG⟩
    have hQd0 : (fderiv ℝ Q (0, x)).comp (.inr ℝ P (EuclideanSpace ℝ (Fin 3))) = 0 := by
      refine (HasFDerivAt.comp (g := Q) x ((hQ.differentiable (by simp)) (0, x)).hasFDerivAt
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : P) x)).unique ?_
      rw [show (Q ∘ fun y => ((0 : P), y)) = fun _ => 0 from funext hQ0]
      exact hasFDerivAt_const 0 x
    by_cases hfx : f x = 0
    · have hxrim : x ∈ D '' sphere 0 1 :=
        interior_subset (s := {x | G.toFun x = 0 → H x 2 = 0 → x ∈ D '' sphere 0 1}) (hNO hxN) hxG
          ((mul_eq_zero.1 ((hf x).symm.trans hfx)).resolve_left hc0)
      obtain ⟨z, hz, rfl⟩ := hxrim
      have hcont : Continuous fun p : (P × ℝ) × (ℝ × (EuclideanSpace ℝ (Fin 3))) =>
          (fderiv ℝ G.toFun p.2.2).prod
            (fderiv ℝ f p.2.2 + p.2.1 • (fderiv ℝ Q (p.1.1, p.2.2)).comp (.inr ℝ P
                (EuclideanSpace ℝ (Fin 3)))) := by
        refine continuous_clm_apply.2 fun v => ?_
        exact (((G.contDiff.continuous_fderiv (by simp)).comp (continuous_snd.comp continuous_snd)
          ).clm_apply continuous_const).prodMk
          ((((hf'.continuous_fderiv (by simp)).comp (continuous_snd.comp continuous_snd)).clm_apply
            continuous_const).add ((continuous_fst.comp continuous_snd).smul
            (((hQ.continuous_fderiv (by simp)).comp ((continuous_fst.comp continuous_fst).prodMk
              (continuous_snd.comp continuous_snd))).clm_apply continuous_const)))
      filter_upwards [(continuous_snd.comp continuous_snd).continuousAt.preimage_mem_nhds
        (isOpen_interior.mem_nhds (hrimN ⟨z, hz, rfl⟩)),
        hcont.continuousAt.preimage_mem_nhds (isOpen_setOf_surjective.mem_nhds
          (show Surjective ((fderiv ℝ G.toFun (D z)).prod (fderiv ℝ f (D z) +
            t • (fderiv ℝ Q ((0 : P × ℝ).1, D z)).comp (.inr ℝ P (EuclideanSpace ℝ (Fin 3))))) by
            simpa [hQd0] using hsur z hz))] with p hp1 hp2 _
      exact ⟨hp1, hp2⟩
    · have hcont : Continuous fun p : (P × ℝ) × (ℝ × (EuclideanSpace ℝ (Fin 3))) =>
          f p.2.2 + p.2.1 * (Q (p.1.1, p.2.2) - p.1.2) := by
        refine (hf'.continuous.comp (continuous_snd.comp continuous_snd)).add
          ((continuous_fst.comp continuous_snd).mul ((hQ.continuous.comp
            ((continuous_fst.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd))).sub
              (continuous_snd.comp continuous_fst)))
      filter_upwards [hcont.continuousAt.eventually_ne (show f x +
        t * (Q ((0 : P × ℝ).1, x) - (0 : P × ℝ).2) ≠ 0 by simpa [hQ0] using hfx)] with p hp h
      exact absurd h hp
  filter_upwards [hev] with q hq
  let σ : ℝ × (EuclideanSpace ℝ (Fin 3)) → ℝ := fun p => f p.2 + p.1 * (Q (q.1, p.2) - q.2)
  have hσ : ContDiff ℝ ∞ σ := (hf'.comp contDiff_snd).add (contDiff_fst.mul
    ((hQ.comp (contDiff_const.prodMk contDiff_snd)).sub contDiff_const))
  obtain ⟨M, hM, hM0, hMz, hMi⟩ := exists_moved_loop G hY hσ hN.isClosed (
    fun t ht x hxN hxG hx0 => by
      obtain ⟨h1, h2⟩ := hq (t, x) ⟨ht, hxN, hxG⟩ hx0
      refine ⟨h1, ?_⟩
      have hd : HasFDerivAt (fun y => σ (t, y))
          (fderiv ℝ f x + t • (fderiv ℝ Q (q.1, x)).comp (.inr ℝ P (EuclideanSpace ℝ (Fin 3)))) x :=
        ((hf'.differentiable (by simp)) x).hasFDerivAt.add
          (((HasFDerivAt.comp (g := Q) x ((hQ.differentiable (by simp)) (q.1, x)).hasFDerivAt
            (hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1 x)).sub_const q.2).const_mul t)
      rwa [hd.fderiv])
    hDc (hD.injOn.mono sphere_subset_closedBall) fun z hz => ⟨hD.toFun_rim z hz,
      interior_subset (hrimN ⟨z, hz, rfl⟩),
      by simp [σ, hfD z (ball_subset_closedBall (hsphρ z hz))]⟩
  have hM' : ContinuousOn M (Icc (0 : ℝ) 1 ×ˢ sphere 0 1) :=
    hM.mono (prod_mono (subset_univ _) Subset.rfl)
  have hMY : MapsTo M (Icc (0 : ℝ) 1 ×ˢ sphere 0 1) {x | G.toFun x = 0} :=
    fun p hp => (hMz p.1 hp.1 p.2 hp.2).1
  refine ⟨fun z => M (1, z), hM.comp (continuousOn_const.prodMk continuousOn_id)
    (fun z hz => ⟨mem_univ _, hz⟩), hMi 1, fun z hz => ⟨(hMz 1 ⟨zero_le_one, le_rfl⟩ z hz).1, ?_⟩,
    fun h => hD.not_spansIn ?_, ?_⟩
  · have := (hMz 1 ⟨zero_le_one, le_rfl⟩ z hz).2
    simp only [σ, one_mul] at this
    linarith
  · refine h.of_homotopy (H := fun p => M (1 - p.1, p.2)) (hM'.comp (by fun_prop) ?_)
      (hMY.comp ?_) (fun z _ => by simp) fun z hz => by simp [hM0 z hz]
    all_goals exact fun p hp => ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, hp.2⟩
  · exact SpansIn.of_homotopy (u := D)
      ⟨D, hDU.continuousOn.mono hBU, hD.mapsTo, fun _ _ => rfl⟩ hM' (hMY.mono_right hS) hM0
      fun _ _ => rfl

end WaldhausenSphere.Sweep
