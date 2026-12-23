/-
Germs at points of a region of the plane made translations by a motion of the region.
-/
import Canon.Lemmas.Manifold.BallNormalise
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.Manifold.SupportedFamilyConj
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Making germs translations

In a connected open set of the plane, positively oriented germs at finitely many different points
are carried by the last stage of a family supported in the set to translations at any other
different points.  On a disc this is the disc theorem, conjugated by a diffeomorphism of the
plane onto the disc.

## Main results

* `FloerAnalysis.MOV.exists_supportedFamily_translationGerms`.
-/

open Set Function Filter Topology Metric Manifold
open scoped ContDiff

noncomputable section

namespace FloerAnalysis.MOV

/-- The Jacobians of composed maps multiply. -/
private theorem det_fderiv_comp {f g : ℂ → ℂ} {x : ℂ} (hg : DifferentiableAt ℝ g (f x))
    (hf : DifferentiableAt ℝ f x) :
    (fderiv ℝ (fun u => g (f u)) x).det = (fderiv ℝ g (f x)).det * (fderiv ℝ f x).det := by
  rw [show (fun u => g (f u)) = g ∘ f from rfl, fderiv_comp x hg hf]
  exact LinearMap.det_comp _ _

/-- A positively oriented germ into a disc is, near the centre, the last stage of a family
supported in the disc. -/
theorem exists_supportedFamily_germ_ball {c : ℂ} {r : ℝ} (hr : 0 < r) {ψ : ℂ → ℂ}
    (hψe : ∀ᶠ v in 𝓝 0, ContDiffAt ℝ ∞ ψ v) (hdet : 0 < (fderiv ℝ ψ 0).det)
    (hmem : ψ 0 ∈ ball c r) :
    ∃ R, IsSupportedFamily (ball c r) R ∧ ∀ᶠ v in 𝓝 0, R 1 (c + v) = ψ v := by
  have hψ := hψe.self_of_nhds
  set φ := OpenPartialHomeomorph.univBall c r with hφdef
  have hφ : ContDiff ℝ ∞ φ := OpenPartialHomeomorph.contDiff_univBall
  have hφ' : ContDiffOn ℝ ∞ φ.symm (ball c r) := OpenPartialHomeomorph.contDiffOn_univBall_symm
  have hφ0 : φ 0 = c := OpenPartialHomeomorph.univBall_apply_zero c r
  have hsrc : φ.source = univ := OpenPartialHomeomorph.univBall_source c r
  have htgt : φ.target = ball c r := OpenPartialHomeomorph.univBall_target c hr
  have hl : ∀ u, φ.symm (φ u) = u := fun u => φ.left_inv (hsrc ▸ mem_univ u)
  have hφmem : ∀ u, φ u ∈ ball c r := fun u => htgt ▸ φ.map_source (hsrc ▸ mem_univ u)
  have hsd : ∀ y ∈ ball c r, ContDiffAt ℝ ∞ φ.symm y := fun y hy =>
    hφ'.contDiffAt (isOpen_ball.mem_nhds hy)
  have hprod : ∀ u, (fderiv ℝ φ.symm (φ u)).det * (fderiv ℝ φ u).det = 1 := fun u => by
    rw [← det_fderiv_comp ((hsd _ (hφmem u)).differentiableAt (by simp))
      (hφ.differentiable (by simp) u), funext hl]
    exact (congrArg ContinuousLinearMap.det fderiv_id).trans LinearMap.det_id
  have hne : ∀ u, (fderiv ℝ φ u).det ≠ 0 := fun u h => by simpa [h] using hprod u
  have hsign : ∀ u, 0 < (fderiv ℝ φ u).det * (fderiv ℝ φ 0).det := fun u => by
    have hc : Continuous fun u => (fderiv ℝ φ u).det * (fderiv ℝ φ 0).det :=
      (ContinuousLinearMap.continuous_det.comp (hφ.continuous_fderiv (by simp))).mul
        continuous_const
    by_contra hle
    obtain ⟨w, hw⟩ := intermediate_value_univ u 0 hc
      ⟨not_lt.1 hle, mul_self_nonneg ((fderiv ℝ φ 0).det)⟩
    exact mul_ne_zero (hne w) (hne 0) hw
  -- the germ in the coordinates of the disc
  set k : ℂ → ℂ := fun u => φ.symm (ψ (φ u - c)) with hk
  have hψ' : ContDiffAt ℝ ∞ ψ (φ 0 - c) := by rwa [hφ0, sub_self]
  have hksm : ContDiffAt ℝ ∞ k 0 :=
    ContDiffAt.comp (g := fun z => φ.symm (ψ z)) (f := fun u => φ u - c) 0
      ((hsd _ (by rwa [hφ0, sub_self])).comp _ hψ') (hφ.contDiffAt.sub contDiffAt_const)
  have hkdet : 0 < (fderiv ℝ k 0).det := by
    have hd : DifferentiableAt ℝ (fun u => φ u - c) 0 :=
      (hφ.differentiable (by simp) _).sub_const c
    have hy : ψ (φ 0 - c) ∈ ball c r := by rwa [hφ0, sub_self]
    rw [hk, det_fderiv_comp (g := φ.symm) (f := fun u => ψ (φ u - c))
      ((hsd _ hy).differentiableAt (by simp))
      ((hψ'.differentiableAt (by simp)).comp (0 : ℂ) hd),
      det_fderiv_comp (g := ψ) (f := fun u => φ u - c) (hψ'.differentiableAt (by simp)) hd]
    obtain ⟨y, hye⟩ : ∃ y, φ y = ψ (φ 0 - c) := ⟨_, φ.right_inv (htgt ▸ hy)⟩
    have h1 : 0 < (fderiv ℝ φ.symm (φ y)).det * (fderiv ℝ φ 0).det := by
      have h2 := hprod y
      have h3 := hsign y
      have : (fderiv ℝ φ.symm (φ y)).det * (fderiv ℝ φ 0).det =
          (fderiv ℝ φ.symm (φ y)).det ^ 2 * ((fderiv ℝ φ y).det * (fderiv ℝ φ 0).det) := by
        linear_combination -((fderiv ℝ φ.symm (φ y)).det * (fderiv ℝ φ 0).det) * h2
      rw [this]
      exact mul_pos (pow_two_pos_of_ne_zero fun h => by simp [h] at h2) h3
    rw [hye] at h1
    rw [fderiv_sub_const, hφ0, sub_self]
    rw [hφ0, sub_self] at h1
    have := mul_pos h1 hdet
    linear_combination this
  -- a neighbourhood on which it is an embedding
  have hcont : ContinuousAt (fun u => (fderiv ℝ k u).det) 0 :=
    ContinuousLinearMap.continuous_det.continuousAt.comp (hksm.continuousAt_fderiv (by simp))
  obtain ⟨V, hVm, hVinj⟩ : ∃ V ∈ 𝓝 (0 : ℂ), InjOn k V := by
    have he := ((hksm.hasStrictFDerivAt (by simp))).congr_fderiv
      (ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ hkdet.ne').symm
    exact ⟨_, (he.toOpenPartialHomeomorph k).open_source.mem_nhds
      he.mem_toOpenPartialHomeomorph_source, (he.toOpenPartialHomeomorph k).injOn⟩
  obtain ⟨W₀, hW₀, hsub⟩ : ∃ W₀ ∈ 𝓝 (0 : ℂ), ContDiffOn ℝ ∞ k W₀ ∧ InjOn k W₀ ∧
      ∀ u ∈ W₀, 0 < (fderiv ℝ k u).det := by
    have hs : ContinuousAt (fun u => φ u - c) 0 := (hφ.continuous.sub continuous_const).continuousAt
    have hz : Tendsto (fun u => φ u - c) (𝓝 0) (𝓝 0) := by simpa [hφ0] using hs.tendsto
    have h1 : ∀ᶠ u in 𝓝 (0 : ℂ), ContDiffAt ℝ ∞ k u := by
      filter_upwards [hz.eventually hψe, hz.eventually (hψ.continuousAt.preimage_mem_nhds
        (isOpen_ball.mem_nhds hmem))] with u hu hu'
      exact ContDiffAt.comp (g := fun z => φ.symm (ψ z)) (f := fun u => φ u - c) u
        ((hsd _ hu').comp _ hu) (hφ.contDiffAt.sub contDiffAt_const)
    refine ⟨{u | ContDiffAt ℝ ∞ k u} ∩ V ∩ {u | 0 < (fderiv ℝ k u).det},
      inter_mem (inter_mem h1 hVm) (hcont.eventually (lt_mem_nhds hkdet)),
      fun u hu => ContDiffAt.contDiffWithinAt hu.1.1, hVinj.mono fun u hu => hu.1.2, fun u hu => hu.2⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hW₀
  set δ : ℝ := ε / 3 with hδ
  have hδ0 : 0 < δ := by positivity
  have hsc : ∀ u ∈ ball (0 : ℂ) 2, δ • u ∈ W₀ := fun u hu => hball <| by
    rw [mem_ball_zero_iff] at hu ⊢
    rw [norm_smul, Real.norm_of_nonneg hδ0.le, hδ]
    nlinarith
  have hsd' : ∀ u ∈ ball (0 : ℂ) 2, ContDiffAt ℝ ∞ k (δ • u) ∧
      0 < (fderiv ℝ (fun u : ℂ => k (δ • u)) u).det := fun u hu => by
    have hk' : ContDiffAt ℝ ∞ k (δ • u) :=
      hsub.1.contDiffAt (mem_of_superset (isOpen_ball.mem_nhds
        (mem_ball_zero_iff.2 (by
          rw [mem_ball_zero_iff] at hu
          rw [norm_smul, Real.norm_of_nonneg hδ0.le, hδ]; nlinarith))) hball)
    refine ⟨hk', ?_⟩
    have hd : HasFDerivAt (fun u : ℂ => δ • u) (δ • ContinuousLinearMap.id ℝ ℂ) u :=
      (hasFDerivAt_id u).const_smul δ
    rw [det_fderiv_comp (g := k) (f := fun u : ℂ => δ • u) (hk'.differentiableAt (by simp))
      hd.differentiableAt, hd.fderiv]
    refine mul_pos (hsub.2.2 _ (hsc u hu)) ?_
    show 0 < LinearMap.det (δ • LinearMap.id : ℂ →ₗ[ℝ] ℂ)
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one]
    positivity
  have hsmul : ContDiff ℝ ∞ fun u : ℂ => δ • u := contDiff_id.const_smul δ
  obtain ⟨Θ, hΘ, hΘe⟩ := exists_supportedFamily_eqOn_ball (ψ := fun u : ℂ => k (δ • u))
    isOpen_ball (closedBall_subset_ball one_lt_two)
    (fun u hu => ((hsd' u hu).1.comp u hsmul.contDiffAt).contDiffWithinAt)
    (fun u hu v hv h => smul_right_injective ℂ hδ0.ne' (hsub.2.1 (hsc u hu) (hsc v hv) h))
    (fun u hu => ((fderiv ℝ (fun u : ℂ => k (δ • u)) u).toContinuousLinearEquivOfDetNeZero
      (hsd' u hu).2.ne').bijective) (hsd' 0 (mem_ball_self two_pos)).2
  have hscdet : ∀ u : ℂ, 0 < (fderiv ℝ (fun u : ℂ => δ • u) u).det := fun u => by
    have hd : HasFDerivAt (fun u : ℂ => δ • u) (δ • ContinuousLinearMap.id ℝ ℂ) u :=
      (hasFDerivAt_id u).const_smul δ
    rw [hd.fderiv]
    show 0 < LinearMap.det (δ • LinearMap.id : ℂ →ₗ[ℝ] ℂ)
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one]
    positivity
  obtain ⟨Λ, hΛ, hΛe⟩ := exists_supportedFamily_eqOn_ball (ψ := fun u : ℂ => δ • u)
    isOpen_ball (closedBall_subset_ball one_lt_two) hsmul.contDiffOn
    (smul_right_injective ℂ hδ0.ne').injOn
    (fun u _ => ((fderiv ℝ (fun u : ℂ => δ • u) u).toContinuousLinearEquivOfDetNeZero
      (hscdet u).ne').bijective) (hscdet 0)
  obtain ⟨Λ', hΛ', hinv⟩ := hΛ.exists_inverse
  obtain ⟨R, hR, hRe⟩ := (hΘ.comp hΛ').exists_conj isOpen_univ hφ.contDiffOn
    (fun u _ v _ h => by rw [← hl u, h, hl v])
    (fun u _ => ((fderiv ℝ φ u).toContinuousLinearEquivOfDetNeZero (hne u)).bijective)
  refine ⟨R, hR.mono (by rintro _ ⟨u, -, rfl⟩; exact hφmem u), ?_⟩
  -- near the centre
  have hev : ∀ᶠ u in 𝓝 (0 : ℂ), R 1 (φ u) = φ (k u) := by
    have hin : ∀ᶠ u in 𝓝 (0 : ℂ), δ⁻¹ • u ∈ ball (0 : ℂ) 1 :=
      (continuous_const_smul δ⁻¹).continuousAt.preimage_mem_nhds
        (by simpa using ball_mem_nhds (0 : ℂ) one_pos)
    filter_upwards [hin] with u hu
    have h1 := hΛe.self_of_nhdsSet _ (ball_subset_closedBall hu)
    have h2 := hΘe.self_of_nhdsSet _ (ball_subset_closedBall hu)
    rw [smul_smul, mul_inv_cancel₀ hδ0.ne', one_smul] at h1 h2
    rw [hRe 1 u (mem_univ u)]
    refine congrArg φ ?_
    have h3 := (hinv 1 (δ⁻¹ • u)).1
    rw [h1] at h3
    simp only [h3, h2]
  have hcv : ContinuousAt (fun v : ℂ => c + v) 0 := by fun_prop
  have hback : Tendsto (fun v : ℂ => φ.symm (c + v)) (𝓝 0) (𝓝 0) := by
    have h0 : φ.symm (c + 0) = 0 := by rw [add_zero, ← hφ0, hl]
    have : ContinuousAt (fun v : ℂ => φ.symm (c + v)) 0 :=
      ((hsd _ (by rw [add_zero]; exact mem_ball_self hr)).continuousAt).comp hcv
    have := this.tendsto
    rwa [h0] at this
  filter_upwards [hback.eventually hev,
    hcv.preimage_mem_nhds (isOpen_ball.mem_nhds (by rw [add_zero]; exact mem_ball_self hr)),
    hψ.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hmem)] with v hv hvb hψv
  have hr1 : φ (φ.symm (c + v)) = c + v := φ.right_inv (htgt ▸ hvb)
  rw [hr1] at hv
  rw [hv, hk]
  simp only [hr1, add_sub_cancel_left]
  exact φ.right_inv (htgt ▸ hψv)

/-- A positively oriented germ in a connected open set of the plane is made a translation at any
other point of the set by a family supported in it. -/
theorem exists_supportedFamily_translationGerm {O : Set ℂ} (hO : IsOpen O) (hc : IsPreconnected O)
    {ψ : ℂ → ℂ} (hψ : ∀ᶠ v in 𝓝 0, ContDiffAt ℝ ∞ ψ v) (hdet : 0 < (fderiv ℝ ψ 0).det)
    (hψO : ψ 0 ∈ O) {a : ℂ}
    (ha : a ∈ O) :
    ∃ R, IsSupportedFamily O R ∧ ∀ᶠ v in 𝓝 0, R 1 (ψ v) = a + v := by
  have htd : ∀ p : ℂ, (∀ᶠ v in 𝓝 (0 : ℂ), ContDiffAt ℝ ∞ (fun v => p + v) v) ∧
      0 < (fderiv ℝ (fun v => p + v) (0 : ℂ)).det := fun p => by
    refine ⟨Eventually.of_forall fun _ => contDiffAt_const.add contDiffAt_id, ?_⟩
    rw [fderiv_const_add, fderiv_fun_id]
    exact zero_lt_one.trans_eq LinearMap.det_id.symm
  have hmove : ∀ x ∈ O, ∀ y ∈ O,
      ∃ R, IsSupportedFamily O R ∧ ∀ᶠ v in 𝓝 (0 : ℂ), R 1 (x + v) = y + v := by
    intro x hx y hy
    refine hc.induction₂'
      (fun x y => ∃ R, IsSupportedFamily O R ∧ ∀ᶠ v in 𝓝 (0 : ℂ), R 1 (x + v) = y + v)
      (fun p hp => ?_) ?_ hx hy
    · obtain ⟨ρ, hρ, hρO⟩ := Metric.isOpen_iff.1 hO p hp
      filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds p hρ)] with q hq
      obtain ⟨R, hR, hRe⟩ := exists_supportedFamily_germ_ball (c := p) hρ (htd q).1 (htd q).2
        (by simpa using hq)
      obtain ⟨R', hR', hinv⟩ := hR.exists_inverse
      refine ⟨⟨R, hR.mono hρO, hRe⟩, R', hR'.mono hρO, ?_⟩
      filter_upwards [hRe] with v hv
      rw [← hv]; exact (hinv 1 _).1
    · rintro p q s - - - ⟨R₁, h₁, e₁⟩ ⟨R₂, h₂, e₂⟩
      exact ⟨_, h₂.comp h₁, by filter_upwards [e₁, e₂] with v hv hv'; rw [hv, hv']⟩
  obtain ⟨ρ, hρ, hρO⟩ := Metric.isOpen_iff.1 hO _ hψO
  obtain ⟨R, hR, hRe⟩ := exists_supportedFamily_germ_ball hρ hψ hdet (mem_ball_self hρ)
  obtain ⟨R', hR', hinv⟩ := hR.exists_inverse
  obtain ⟨T, hT, hTe⟩ := hmove (ψ 0) hψO a ha
  refine ⟨_, hT.comp (hR'.mono hρO), ?_⟩
  filter_upwards [hRe, hTe] with v hv hv'
  rw [← hv, (hinv 1 _).1, hv']

/-- Positively oriented germs at finitely many different points of a connected open set of the
plane are made translations at any other different points of the set by one family supported
in it. -/
theorem exists_supportedFamily_translationGerms {ι : Type*} [Finite ι] {O : Set ℂ}
    (hO : IsOpen O) (hc : IsPreconnected O) {ψ : ι → ℂ → ℂ} {a : ι → ℂ}
    (hψ : ∀ i, ∀ᶠ v in 𝓝 0, ContDiffAt ℝ ∞ (ψ i) v) (hdet : ∀ i, 0 < (fderiv ℝ (ψ i) 0).det)
    (hψi : Injective fun i => ψ i 0) (ha : Injective a) (hψO : ∀ i, ψ i 0 ∈ O)
    (haO : ∀ i, a i ∈ O) :
    ∃ R, IsSupportedFamily O R ∧ ∀ i, ∀ᶠ v in 𝓝 0, R 1 (ψ i v) = a i + v := by
  classical
  have := Fintype.ofFinite ι
  suffices h : ∀ s : Finset ι, ∃ R, IsSupportedFamily O R ∧
      ∀ i ∈ s, ∀ᶠ v in 𝓝 (0 : ℂ), R 1 (ψ i v) = a i + v by
    obtain ⟨R, hR, hRe⟩ := h Finset.univ
    exact ⟨R, hR, fun i => hRe i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨_, IsSupportedFamily.refl O, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨R, hR, hRe⟩ := ih
    set F : Set ℂ := a '' (s : Set ι) with hF
    have hFc : IsClosed F := (s.finite_toSet.image a).isClosed
    have hOF : IsPreconnected (O \ F) :=
      Manifold.isPreconnected_diff_finite (I := 𝓘(ℝ, ℂ))
        (Module.one_lt_rank_of_one_lt_finrank (one_lt_two.trans_eq
          Complex.finrank_real_complex.symm)) hO hc
        (fun x _ => BoundarylessManifold.isInteriorPoint) (s.finite_toSet.image a)
    have hRd : DifferentiableAt ℝ (R 1) (ψ i 0) :=
      (hR.contDiff 1).differentiable (by simp) _
    have hnF : R 1 (ψ i 0) ∉ F := by
      rintro ⟨l, hl, he⟩
      have hl0 := (hRe l hl).self_of_nhds
      rw [add_zero] at hl0
      exact hi (hψi ((hR.bijective 1).1 (hl0.trans he)) ▸ hl)
    obtain ⟨T, hT, hTe⟩ := exists_supportedFamily_translationGerm (hO.sdiff hFc) hOF
      (ψ := fun v => R 1 (ψ i v)) ((hψ i).mono fun v hv => (hR.contDiff 1).contDiffAt.comp v hv)
      (by
        rw [det_fderiv_comp hRd ((hψ i).self_of_nhds.differentiableAt (by simp))]
        exact mul_pos (hR.det_fderiv_pos 1 _) (hdet i))
      ⟨(hR.mem_iff 1 _).2 (hψO i), hnF⟩
      ⟨haO i, fun ⟨l, hl, he⟩ => hi (ha he ▸ hl)⟩
    refine ⟨_, (hT.mono sdiff_subset).comp hR, fun l hl => ?_⟩
    rcases Finset.mem_insert.1 hl with rfl | hl
    · exact hTe
    obtain ⟨-, -, -, C, hC, hCO, hid⟩ := id hT
    have hnear : ∀ᶠ v in 𝓝 (0 : ℂ), a l + v ∉ C :=
      (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
        (hC.isClosed.isOpen_compl.mem_nhds fun h => (hCO (by simpa using h)).2 ⟨l, hl, rfl⟩)
    filter_upwards [hRe l hl, hnear] with v hv hv'
    rw [hv, hid 1 _ hv']

end FloerAnalysis.MOV
