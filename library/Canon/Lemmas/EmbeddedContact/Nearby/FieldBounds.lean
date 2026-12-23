/-
Derivatives of functions on a punctured surface along a vector field.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.SolutionsConverge
import Canon.Lemmas.FloerApplications.Taubes.Surface.EndFunctions
import Canon.Lemmas.HeegaardFloer.SmoothEmbedding

/-!
# Derivatives along a vector field

On a punctured surface with a vector field `Y` without zeros let `F` be a smooth function that
depends only on the angle near the punctures.  Then `F`, `dF(Y)` and `dF(i Y)` are bounded.

## Main results

* `EmbeddedContact.exists_forall_norm_mfderiv_le`: the bounds.
* `EmbeddedContact.exists_interpolation`: linear maps with given limits at the punctures.
-/

universe u

open Complex EmbeddedContact.Ends FarFloer.Taubes Filter Set
open scoped ComplexConjugate ContDiff Manifold Topology

noncomputable section

namespace EmbeddedContact

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {Y : v.Domain → ℂ}

section Bounds

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The derivative along multiples of the field, in a coordinate. -/
theorem mfderiv_mul_field {Ψ : ℂ → v.Domain} {b : ℂ → ℂ} {Ω : Set ℂ} (h : IsCoordinate v Y Ψ b Ω)
    {ζ : ℂ} (hζ : ζ ∈ Ω) {F : v.Domain → W}
    (hF : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, W) F (Ψ ζ)) (u : ℂ) :
    (show ℂ →L[ℝ] W from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, W) F (Ψ ζ)) (u * Y (Ψ ζ)) =
      fderiv ℝ (F ∘ Ψ) ζ (u * (conj (b ζ))⁻¹) := by
  have h1 := (hF.hasMFDerivAt.comp ζ ((h.contMDiffOn.contMDiffAt
    (h.isOpen.mem_nhds hζ)).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  rw [mfderiv_eq_fderiv] at h1
  have h2 := h.mfderiv_apply hζ (u * (conj (b ζ))⁻¹)
  rw [mul_assoc, inv_mul_cancel_left₀ ((map_ne_zero conj).2 (h.ne_zero hζ))] at h2
  rw [← h2]
  exact (DFunLike.congr_fun h1 _).symm

/-- **Derivatives along the fields are bounded on compact sets.** -/
theorem exists_forall_norm_mfderiv_le_of_isCompact [T1Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain]
    (hY : IsSurfaceField v σ l Y) {F : v.Domain → W}
    (hF : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, W) ∞ F v.interior) {Q : Set v.Domain} (hQ : IsCompact Q)
    (hQv : Q ⊆ v.interior) : ∃ C : ℝ, ∀ z ∈ Q, ∀ u : ℂ,
      ‖(show ℂ →L[ℝ] W from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, W) F z) (u * Y z)‖ ≤ C * ‖u‖ := by
  refine hQ.induction_on (p := fun s => ∃ C : ℝ, ∀ z ∈ s, ∀ u : ℂ,
    ‖(show ℂ →L[ℝ] W from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, W) F z) (u * Y z)‖ ≤ C * ‖u‖) ⟨0, by simp⟩
    (fun s t hst ⟨C, hC⟩ => ⟨C, fun z hz => hC z (hst hz)⟩) (fun s t ⟨C, hC⟩ ⟨C', hC'⟩ =>
      ⟨max C C', fun z hz u => ?_⟩) fun z hz => ?_
  · obtain hz | hz := hz
    · exact (hC z hz u).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg u))
    · exact (hC' z hz u).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg u))
  · obtain ⟨Ψ, b, Ω, hΨ, ζ, hζ, rfl⟩ := exists_isCoordinate hY (hQv hz)
    obtain ⟨Φ, h0, h1, h2⟩ := hΨ.exists_inverse hζ
    have h3 : ContinuousAt (fun w => ‖fderiv ℝ (F ∘ Ψ) w‖ * ‖(conj (b w))⁻¹‖) ζ :=
      (((hΨ.contDiffOn_comp hF).continuousOn_fderiv_of_isOpen hΨ.isOpen (by simp)).continuousAt
        (hΨ.isOpen.mem_nhds hζ)).norm.mul ((continuous_conj.continuousAt.comp
          (hΨ.contDiffOn.continuousOn.continuousAt (hΨ.isOpen.mem_nhds hζ))).inv₀
            ((map_ne_zero conj).2 (hΨ.ne_zero hζ))).norm
    have h4 : Tendsto Φ (𝓝 (Ψ ζ)) (𝓝 ζ) := by
      simpa only [ContinuousAt, h0] using h1.continuousAt
    obtain ⟨C, hC⟩ := exists_gt (‖fderiv ℝ (F ∘ Ψ) ζ‖ * ‖(conj (b ζ))⁻¹‖)
    have h5 := h4.eventually ((h3.eventually_lt_const hC).and (hΨ.isOpen.mem_nhds hζ))
    refine ⟨_, mem_nhdsWithin_of_mem_nhds (h5.and h2), C, fun z hz u => ?_⟩
    obtain ⟨⟨h6, h7⟩, h8⟩ := hz
    rw [← h8, mfderiv_mul_field hΨ h7 ((hF.contMDiffAt (isOpen_punctured.mem_nhds
      (hΨ.mem_interior h7))).mdifferentiableAt (by simp))]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [norm_mul, mul_left_comm, mul_comm]
    exact mul_le_mul_of_nonneg_right h6.le (norm_nonneg u)

/-- Derivatives of functions of the angle near a puncture. -/
theorem exists_eventually_norm_mfderiv_le [T1Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain]
    (hY : IsSurfaceField v σ l Y) {p : v.Domain} (hp : p ∈ v.punctures) {F : v.Domain → W}
    (hF : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, W) ∞ F v.interior) {g : ℝ → W} (hg : ContDiff ℝ ∞ g)
    (hper : Function.Periodic g 1)
    (h : ∀ᶠ z in 𝓝[≠] p, F z = g (endCoordinate v p (σ p) z).im) : ∃ C : ℝ, ∀ᶠ z in 𝓝[≠] p,
      ∀ u : ℂ, ‖(show ℂ →L[ℝ] W from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, W) F z) (u * Y z)‖ ≤ C * ‖u‖ := by
  have hg' : Function.Periodic (deriv g) 1 := fun t => by
    rw [← deriv_comp_add_const, funext hper]
  obtain ⟨C, hC⟩ := (hg'.isBounded_of_continuous one_ne_zero
    (hg.continuous_deriv (by simp))).exists_norm_le
  obtain ⟨R₀, hR₀⟩ := exists_endMap (σ p) h
  obtain ⟨R₁, hΨ, -⟩ := exists_isCoordinate_end hY hp (P := fun _ => True) (by simp)
  have hev : ∀ᶠ z in 𝓝[≠] p, z ∈ (chartAt ℂ p).source ∧ z ≠ p ∧
      max R₀ R₁ < σ p * (endCoordinate v p (σ p) z).re := by
    filter_upwards [nhdsWithin_le_nhds ((chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p)),
      self_mem_nhdsWithin, (tendsto_re_endCoordinate p (σ p)).eventually_gt_atTop _] with z k1 k2 k3
    exact ⟨k1, k2, k3⟩
  refine ⟨C, ?_⟩
  filter_upwards [hev] with z ⟨hz, hzp, hzR⟩ u
  obtain ⟨h0, h1⟩ := max_lt_iff.1 hzR
  have hz₀ := endMap_endCoordinate (σ p) hz hzp
  set ζ := endCoordinate v p (σ p) z
  have h2 : F ∘ endMap v p (σ p) =ᶠ[𝓝 ζ] fun ζ => g ζ.im := by
    have hopen : IsOpen {ζ : ℂ | R₀ < σ p * ζ.re} :=
      isOpen_lt continuous_const (continuous_const.mul continuous_re)
    filter_upwards [hopen.mem_nhds h0] with w hw
    obtain ⟨k1, -, k2⟩ := hR₀ w hw
    obtain ⟨n, hn⟩ := exists_endCoordinate_endMap k1
    rw [Function.comp_apply, k2, hn, ← mul_one (n : ℂ)]
    simpa using hper.sub_int_mul_eq (x := w.im) n
  have h3 : HasFDerivAt (fun ζ : ℂ => g ζ.im) _ ζ :=
    ((hg.differentiable (by simp)) ζ.im).hasDerivAt.hasFDerivAt.comp ζ imCLM.hasFDerivAt
  rw [← hz₀, mfderiv_mul_field hΨ h1 ((hF.contMDiffAt (isOpen_punctured.mem_nhds
    (hΨ.mem_interior h1))).mdifferentiableAt (by simp)), h2.fderiv_eq, h3.fderiv]
  have h4 (w : ℂ) : ‖w.im • deriv g ζ.im‖ ≤ C * ‖w‖ := by
    rw [norm_smul, mul_comm]
    exact mul_le_mul (hC _ (mem_range_self _)) (abs_im_le_norm w) (norm_nonneg _)
      ((norm_nonneg _).trans (hC _ (mem_range_self 0)))
  refine (h4 _).trans_eq ?_
  rw [norm_mul, norm_inv, RCLike.norm_conj, norm_turn, inv_one, mul_one]

/-- **Functions of the angle near the punctures** are bounded with their derivatives along the
fields. -/
theorem exists_forall_norm_mfderiv_le [CompactSpace v.Domain] [T1Space v.Domain]
    [IsManifold 𝓘(ℂ) ω v.Domain] (hY : IsSurfaceField v σ l Y) {F : v.Domain → W}
    (hF : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, W) ∞ F v.interior)
    (h : ∀ p ∈ v.punctures, ∃ g : ℝ → W, ContDiff ℝ ∞ g ∧ Function.Periodic g 1 ∧
      ∀ᶠ z in 𝓝[≠] p, F z = g (endCoordinate v p (σ p) z).im) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ v.interior, ‖F z‖ ≤ C ∧ ∀ u : ℂ,
      ‖(show ℂ →L[ℝ] W from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, W) F z) (u * Y z)‖ ≤ C * ‖u‖ := by
  have h1 : ∀ p ∈ v.punctures, ∃ C : ℝ, ∀ᶠ z in 𝓝[≠] p, ‖F z‖ ≤ C ∧ ∀ u : ℂ,
      ‖(show ℂ →L[ℝ] W from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, W) F z) (u * Y z)‖ ≤ C * ‖u‖ := fun p hp => by
    obtain ⟨g, hg, hper, hgF⟩ := h p hp
    obtain ⟨C, hC⟩ := (hper.isBounded_of_continuous one_ne_zero hg.continuous).exists_norm_le
    obtain ⟨C', hC'⟩ := exists_eventually_norm_mfderiv_le hY hp hF hg hper hgF
    refine ⟨max C C', ?_⟩
    filter_upwards [hgF, hC'] with z k1 k2
    exact ⟨k1 ▸ (hC _ (mem_range_self _)).trans (le_max_left _ _), fun u =>
      (k2 u).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg u))⟩
  choose! C hC using h1
  obtain ⟨Q, hQ, hQc, hQN⟩ := exists_isCompact_of_punctures hC
  obtain ⟨C₁, hC₁⟩ := hQc.exists_bound_of_continuousOn (hF.continuousOn.mono hQ)
  obtain ⟨C₂, hC₂⟩ := exists_forall_norm_mfderiv_le_of_isCompact hY hF hQc hQ
  obtain ⟨A, hA⟩ : ∃ A : ℝ, ∀ p ∈ v.punctures, C p ≤ A :=
    ((Finset.eventually_all v.punctures).2 fun p _ => eventually_ge_atTop (C p)).exists
  refine ⟨max (max A 0) (max C₁ C₂), le_max_of_le_left (le_max_right _ _), fun z hz => ?_⟩
  by_cases hzQ : z ∈ Q
  · exact ⟨(hC₁ z hzQ).trans ((le_max_left _ _).trans (le_max_right _ _)), fun u =>
      (hC₂ z hzQ u).trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans
        (le_max_right _ _)) (norm_nonneg u))⟩
  · obtain ⟨p, hp, hzp⟩ := hQN z ⟨hz, hzQ⟩
    have h2 : C p ≤ max (max A 0) (max C₁ C₂) :=
      (hA p hp).trans ((le_max_left _ _).trans (le_max_left _ _))
    exact ⟨hzp.1.trans h2, fun u => (hzp.2 u).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg u))⟩

end Bounds

/-- Cut-offs near the punctures. -/
theorem exists_cutoff_of_isCompact [CompactSpace v.Domain] [T2Space v.Domain]
    [IsManifold 𝓘(ℂ) ω v.Domain] {N : v.Domain → Set v.Domain}
    (hN : ∀ p ∈ v.punctures, N p ∈ 𝓝[≠] p) {Q : Set v.Domain} (hQ : IsCompact Q)
    (hQv : Q ⊆ v.interior) :
    ∃ β : v.Domain → ℝ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ β ∧ (∀ z, β z ∈ Icc (0 : ℝ) 1) ∧
      (∀ z ∈ Q, β z = 0) ∧ (∀ p ∈ v.punctures, ∀ᶠ z in 𝓝[≠] p, β z = 1) ∧
        ∀ z ∈ v.interior, β z = 0 ∨ ∃ p ∈ v.punctures, z ∈ N p := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ v.Domain := HeegaardFloer.SmoothEmbedding.isManifold_real v.Domain
  obtain ⟨Q', hQ', hQc', hQN⟩ := exists_isCompact_of_punctures hN
  obtain ⟨β, h0, h1, h01⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤) 𝓘(ℝ, ℂ)
    (hQ.union hQc').isClosed v.punctures.finite_toSet.isClosed
    (disjoint_left.2 fun z hz hzp => union_subset hQv hQ' hz hzp)
  refine ⟨β, β.contMDiff, h01, fun z hz => h0.self_of_nhdsSet z (mem_union_left _ hz), fun p hp =>
    nhdsWithin_le_nhds (h1.filter_mono (nhds_le_nhdsSet hp)), fun z hz => ?_⟩
  by_cases hzQ : z ∈ Q'
  · exact .inl (h0.self_of_nhdsSet z (mem_union_right _ hzQ))
  · exact .inr (hQN z ⟨hz, hzQ⟩)

/-- **Linear maps with given limits** at the punctures. -/
theorem exists_interpolation [CompactSpace v.Domain] [T2Space v.Domain]
    [IsManifold 𝓘(ℂ) ω v.Domain] (hY : IsSurfaceField v σ l Y)
    {S : v.Domain → ℝ → ℂ →L[ℝ] ℂ} {T : v.Domain → ℂ →L[ℝ] ℂ}
    (hT : IsSurfacePotential v σ l T S) (hTS : ∀ p ∈ v.punctures, ∀ᶠ z in 𝓝[≠] p,
      endTurn v p (σ p) (l p) z • T z = S p (endCoordinate v p (σ p) z).im)
    {B : v.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ}
    (hB : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ × ℂ →L[ℝ] ℂ) ∞ B v.interior) {β : v.Domain → ℝ}
    (hβ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ β)
    (hβ1 : ∀ p ∈ v.punctures, ∀ᶠ z in 𝓝[≠] p, β z = 1) :
    let L : v.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ := fun z =>
      (1 - β z) • B z - β z • (T z).comp (.fst ℝ ℂ (ℂ × ℂ))
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ × ℂ →L[ℝ] ℂ) ∞ L v.interior ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ z ∈ v.interior, ‖L z‖ ≤ C ∧ ∀ u : ℂ, ‖(show ℂ →L[ℝ] ℂ × ℂ × ℂ →L[ℝ] ℂ from
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ × ℂ →L[ℝ] ℂ) L z) (u * Y z)‖ ≤ C * ‖u‖ := by
  intro L
  have h1 : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ × ℂ →L[ℝ] ℂ) ∞ L v.interior :=
    ((contMDiffOn_const.sub hβ.contMDiffOn).smul hB).sub
      (hβ.contMDiffOn.smul (hT.contMDiffOn.clm_comp contMDiffOn_const))
  refine ⟨h1, exists_forall_norm_mfderiv_le hY h1 fun p hp => ?_⟩
  have hS := hT.isSymmetricLoop p hp
  refine ⟨fun t => -(exp (-(2 * Real.pi * l p * t * I)) • S p t).comp (.fst ℝ ℂ (ℂ × ℂ)), ?_,
    fun t => ?_, ?_⟩
  · exact ((((contDiff_const.mul ofRealCLM.contDiff).mul contDiff_const).neg.cexp.smul
      hS.contDiff).clm_comp contDiff_const).neg
  · have h2 : -(2 * Real.pi * l p * ((t + 1 : ℝ) : ℂ) * I) =
        -(2 * Real.pi * l p * t * I) + (-l p : ℤ) * (2 * Real.pi * I) := by
      push_cast
      ring
    simp only [h2, exp_add, exp_int_mul_two_pi_mul_I, mul_one, hS.periodic t]
  · filter_upwards [hTS p hp, hβ1 p hp] with z h2 h3
    have h4 : T z = exp (-(2 * Real.pi * l p * (endCoordinate v p (σ p) z).im * I)) •
        S p (endCoordinate v p (σ p) z).im := by
      rw [← h2, endTurn, smul_smul, ← exp_add, neg_add_cancel, exp_zero, one_smul]
    simp only [L, h3, sub_self, one_smul, ← h4]
    exact (congrArg₂ _ (zero_smul ℝ (B z)) rfl).trans (zero_sub _)

end EmbeddedContact
