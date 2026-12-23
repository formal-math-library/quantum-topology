import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Changing the fibres of a product of planes near a point of the core

A linear map of the plane with positive determinant is joined to the identity through invertible
maps. Hence a germ at the origin of a map of `ℂ × ℂ` fixing the core `ℂ × 0`, whose differential
along the fibre has positive determinant, extends to a map of `ℂ × ℂ` which fixes the core, is a
local diffeomorphism along it and is the identity outside a small neighbourhood of the fibre at
the origin. This straightens thickenings at double points.
-/

open Set Filter Function Metric
open scoped ContDiff Topology ComplexConjugate

noncomputable section

namespace DiscEmbedding.Plumbing

/-- An injective endomorphism of a finite-dimensional space is bijective. -/
theorem bijective_of_ker {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {L : V →L[ℝ] V} (h : ∀ w, L w = 0 → w = 0) : Bijective L :=
  have hi : Injective L := (injective_iff_map_eq_zero _).2 h
  ⟨hi, (LinearMap.injective_iff_surjective (f := (L : V →ₗ[ℝ] V))).1 hi⟩

/-- The map `v ↦ p v + q conj v` of the plane is injective when `‖q‖ < ‖p‖`. -/
theorem eq_zero_of_norm_lt {p q v : ℂ} (h : ‖q‖ < ‖p‖) (hv : p * v + q * conj v = 0) : v = 0 := by
  by_contra hne
  have := congrArg (‖·‖) (eq_neg_of_add_eq_zero_left hv)
  simp only [norm_mul, norm_neg, Complex.norm_conj] at this
  nlinarith [norm_pos_iff.2 hne]

/-- A real linear map of the complex line is `v ↦ p v + q conj v`, and its determinant is
`|p| ^ 2 - |q| ^ 2`. -/
theorem exists_complex_coefficients (N : ℂ →L[ℝ] ℂ) : ∃ p q : ℂ,
    (∀ v, N v = p * v + q * conj v) ∧
      LinearMap.det (N : ℂ →ₗ[ℝ] ℂ) = Complex.normSq p - Complex.normSq q := by
  refine ⟨(N 1 - Complex.I * N Complex.I) / 2, (N 1 + Complex.I * N Complex.I) / 2,
    fun v => ?_, ?_⟩
  · have hdec : v = v.re • (1 : ℂ) + v.im • Complex.I := by simp [Complex.real_smul]
    conv_lhs => rw [hdec, map_add, map_smul, map_smul]
    have hc : conj v = (v.re : ℂ) - v.im * Complex.I := by
      apply Complex.ext <;> simp
    rw [hc]
    conv_rhs => rw [← Complex.re_add_im v]
    simp only [Complex.real_smul, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    ring_nf
    simp only [Complex.I_sq]
    ring
  · rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, Complex.normSq_apply]
    ring

/-- A linear map of the plane with positive determinant is joined to the identity through
invertible maps, smoothly in the parameter. -/
theorem exists_path_of_det_pos {N : ℂ →L[ℝ] ℂ} (hN : 0 < LinearMap.det (N : ℂ →ₗ[ℝ] ℂ)) :
    ∃ P : ℝ → ℂ →L[ℝ] ℂ, ContDiff ℝ ∞ P ∧ P 0 = .id ℝ ℂ ∧ P 1 = N ∧
      ∀ t ∈ Icc (0 : ℝ) 1, Bijective (P t) := by
  obtain ⟨p, q, hNv, hdet⟩ := exists_complex_coefficients N
  rw [hdet, sub_pos, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hN
  have hlt : ‖q‖ < ‖p‖ := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hN
  have hp : p ≠ 0 := fun h0 => absurd (h0 ▸ hlt) (by simp)
  refine ⟨fun t => Complex.exp (t * Complex.log p) •
      (ContinuousLinearMap.id ℝ ℂ + ((t : ℂ) * (q / p)) • (Complex.conjCLE : ℂ →L[ℝ] ℂ)),
    ?_, ContinuousLinearMap.ext fun v => by simp, ContinuousLinearMap.ext fun v => ?_,
    fun t ht => bijective_of_ker fun w hw => ?_⟩
  · have h1 : ContDiff ℝ ∞ fun t : ℝ => (t : ℂ) := Complex.ofRealCLM.contDiff
    exact ((Complex.contDiff_exp).comp (h1.mul contDiff_const)).smul
      (contDiff_const.add ((h1.mul contDiff_const).smul contDiff_const))
  · simp only [Complex.ofReal_one, one_mul, Complex.exp_log hp, smul_apply, add_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, hNv, ContinuousLinearEquiv.coe_coe,
      Complex.conjCLE_apply]
    field_simp
  · simp only [smul_apply, add_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      mul_eq_zero, Complex.exp_ne_zero, false_or, ContinuousLinearEquiv.coe_coe,
      Complex.conjCLE_apply] at hw
    refine eq_zero_of_norm_lt (p := 1) (q := (t : ℂ) * (q / p)) ?_ (by linear_combination hw)
    rw [norm_one, norm_mul, Complex.norm_real, norm_div, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) ht.2)
      ((div_lt_one (norm_pos_iff.2 hp)).2 hlt)

/-- **Extension of a germ of a change of fibres.** A germ at the origin fixing the core whose
differential along the fibre is the end of a path of invertible maps from the identity extends to
a change of fibres supported over a ball of any given radius. -/
theorem exists_extension {ψ : ℂ × ℂ → ℂ × ℂ} {O : Set (ℂ × ℂ)} (hO : IsOpen O)
    (h0 : (0 : ℂ × ℂ) ∈ O) (hψ : ContDiffOn ℝ ∞ ψ O)
    (hcore : ∀ x : ℂ, (x, (0 : ℂ)) ∈ O → ψ (x, 0) = (x, 0))
    (hdet : 0 < LinearMap.det (((ContinuousLinearMap.snd ℝ ℂ ℂ).comp
      ((fderiv ℝ ψ 0).comp (.inr ℝ ℂ ℂ)) : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)) {r : ℝ} (hr : 0 < r) :
    ∃ Ψ : ℂ × ℂ → ℂ × ℂ, ContDiff ℝ ∞ Ψ ∧ (∀ x : ℂ, Ψ (x, 0) = (x, 0)) ∧
      (∀ x : ℂ, Bijective (fderiv ℝ Ψ (x, 0))) ∧ (∀ p, r ≤ ‖p.1‖ → Ψ p = p) ∧
      Ψ =ᶠ[𝓝 0] ψ := by
  obtain ⟨P, hP, hP0, hP1', hPb⟩ := exists_path_of_det_pos hdet
  have hP1 : ∀ w, P 1 w = (fderiv ℝ ψ 0 (0, w)).2 := fun w => by rw [hP1']; simp
  set K : ℂ →L[ℝ] ℂ :=
    (ContinuousLinearMap.fst ℝ ℂ ℂ).comp ((fderiv ℝ ψ 0).comp (.inr ℝ ℂ ℂ))
  have hdψ : ContinuousOn (fderiv ℝ ψ) O := (hψ.continuousOn_fderiv_of_isOpen hO (by simp))
  set Nf : ℂ → ℂ →L[ℝ] ℂ := fun x =>
    (ContinuousLinearMap.snd ℝ ℂ ℂ).comp ((fderiv ℝ ψ (x, 0)).comp (.inr ℝ ℂ ℂ))
  have hN0 : Nf 0 = P 1 := ContinuousLinearMap.ext fun w => (hP1 w).symm
  set e₁ : ℂ ≃L[ℝ] ℂ := (LinearEquiv.ofBijective (P 1 : ℂ →ₗ[ℝ] ℂ)
    (hPb 1 ⟨zero_le_one, le_rfl⟩)).toContinuousLinearEquiv
  obtain ⟨δ, hδ, hδb⟩ := Metric.mem_nhds_iff.1 (ContinuousLinearEquiv.nhds e₁)
  have hNc : ContinuousAt Nf 0 := by
    have h := (hdψ.continuousAt (hO.mem_nhds h0)).comp (x := (0 : ℂ))
      (f := fun x : ℂ => (x, (0 : ℂ))) (continuous_id.prodMk continuous_const).continuousAt
    exact continuousAt_const.clm_comp (h.clm_comp continuousAt_const)
  obtain ⟨a, ha, haO, haN, har⟩ : ∃ a > 0, ball (0 : ℂ) a ×ˢ ball (0 : ℂ) a ⊆ O ∧
      (∀ x ∈ ball (0 : ℂ) a, Nf x ∈ ball (P 1) δ) ∧ a ≤ r := by
    obtain ⟨a₁, ha₁, h₁⟩ := Metric.mem_nhds_iff.1 (hO.mem_nhds h0)
    obtain ⟨a₂, ha₂, h₂⟩ := Metric.mem_nhds_iff.1
      (hNc.preimage_mem_nhds (ball_mem_nhds _ hδ))
    refine ⟨min (min a₁ a₂) r, lt_min (lt_min ha₁ ha₂) hr, fun p hp => h₁ ?_,
      fun x hx => hN0 ▸ h₂ (ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hx),
      min_le_right _ _⟩
    rw [mem_ball, Prod.dist_eq]
    exact max_lt (hp.1.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      (hp.2.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  let θ : ContDiffBump (0 : ℂ) := ⟨a / 2, a, half_pos ha, half_lt_self ha⟩
  let χ : ContDiffBump (0 : ℂ) := ⟨a / 4, a / 2, by positivity, by linarith⟩
  set Q : ℂ × ℂ → ℂ × ℂ := fun p => ψ p - (p.1 + K p.2, P 1 p.2)
  set Ψ : ℂ × ℂ → ℂ × ℂ := fun p =>
    (p.1 + θ p.1 • K p.2, P (θ p.1) p.2) + (χ p.1 * χ p.2) • Q p with hΨ
  have hQO : ∀ p ∈ O, ContDiffAt ℝ ∞ Q p := fun p hp =>
    (hψ.contDiffAt (hO.mem_nhds hp)).sub
      ((contDiff_fst.add (K.contDiff.comp contDiff_snd)).prodMk
        ((P 1).contDiff.comp contDiff_snd)).contDiffAt
  have hsupp : ∀ p : ℂ × ℂ, χ p.1 * χ p.2 ≠ 0 →
      p.1 ∈ ball (0 : ℂ) (a / 2) ∧ p.2 ∈ ball (0 : ℂ) (a / 2) := fun p hp =>
    ⟨χ.support_eq ▸ mem_support.2 (left_ne_zero_of_mul hp),
      χ.support_eq ▸ mem_support.2 (right_ne_zero_of_mul hp)⟩
  have hcut : ContDiff ℝ ∞ fun p => (χ p.1 * χ p.2) • Q p := contDiff_iff_contDiffAt.2 fun p => by
    by_cases hp : p ∈ O
    · exact (((χ.contDiff.comp contDiff_fst).mul (χ.contDiff.comp contDiff_snd)).contDiffAt).smul
        (hQO p hp)
    refine (contDiffAt_const (c := (0 : ℂ × ℂ))).congr_of_eventuallyEq ?_
    have hnot : p ∉ closedBall (0 : ℂ) (a / 2) ×ˢ closedBall (0 : ℂ) (a / 2) := fun h =>
      hp (haO ⟨closedBall_subset_ball (half_lt_self ha) h.1,
        closedBall_subset_ball (half_lt_self ha) h.2⟩)
    filter_upwards [((isClosed_closedBall.prod isClosed_closedBall).isOpen_compl).mem_nhds hnot]
      with z hz
    rw [smul_eq_zero]
    exact Or.inl (by_contra fun h => hz
      ⟨ball_subset_closedBall (hsupp z h).1, ball_subset_closedBall (hsupp z h).2⟩)
  have hΨs : ContDiff ℝ ∞ Ψ :=
    ((contDiff_fst.add ((θ.contDiff.comp contDiff_fst).smul (K.contDiff.comp contDiff_snd))).prodMk
      ((hP.comp (θ.contDiff.comp contDiff_fst)).clm_apply contDiff_snd)).add hcut
  have hΨ0 : ∀ x : ℂ, Ψ (x, 0) = (x, 0) := fun x => by
    rcases eq_or_ne (χ x * χ (0 : ℂ)) 0 with h | h
    · simp [hΨ, h]
    · simp [hΨ, Q, hcore x (haO ⟨ball_subset_ball (half_le_self ha.le) (hsupp (x, 0) h).1,
        mem_ball_self ha⟩)]
  refine ⟨Ψ, hΨs, hΨ0, fun x => ?_, fun p hp => ?_, ?_⟩
  · -- the differential along the core
    have hd := (hΨs.differentiable (by simp) (x, 0)).hasFDerivAt
    set D := fderiv ℝ Ψ (x, 0)
    have hx : ∀ b, D (b, 0) = (b, 0) := fun b => by
      have h := hd.comp x (f := fun z : ℂ => (z, (0 : ℂ))) (hasFDerivAt_prodMk_left x 0)
      have h' := h.unique (HasFDerivAt.congr_of_eventuallyEq (hasFDerivAt_prodMk_left x (0 : ℂ))
        (Eventually.of_forall hΨ0))
      exact congrArg (fun T => T b) h'
    have hv : ∀ w, (D (0, w)).2 = P (θ x) w + χ x • (Nf x w - P 1 w) := fun w => by
      have hs := (hasFDerivAt_snd (𝕜 := ℝ) (p := Ψ (x, 0))).comp (0 : ℂ)
        (hd.comp (0 : ℂ) (f := fun u : ℂ => (x, u)) (hasFDerivAt_prodMk_right x 0))
      by_cases hxO : (x, (0 : ℂ)) ∈ O
      · have hψx : HasFDerivAt (fun u : ℂ => (ψ (x, u)).2 - P 1 u) (Nf x - P 1) 0 :=
          ((hasFDerivAt_snd (𝕜 := ℝ) (p := ψ (x, 0))).comp (0 : ℂ)
            (((hψ.contDiffAt (hO.mem_nhds hxO)).differentiableAt (by simp)).hasFDerivAt.comp
              (0 : ℂ) (hasFDerivAt_prodMk_right x 0))).sub (P 1).hasFDerivAt
        have hχ : HasFDerivAt (fun u : ℂ => χ x * χ u) _ 0 :=
          ((χ.contDiff (n := ⊤)).differentiable (by simp) 0).hasFDerivAt.const_mul (χ x)
        have h := hs.unique (((P (θ x)).hasFDerivAt (x := (0 : ℂ))).add (hχ.smul hψx))
        have := congrArg (fun T => T w) h
        simpa [χ.one_of_mem_closedBall (mem_closedBall_self (by positivity)), Q, hcore x hxO]
          using this
      · have hχx : χ x = 0 := by_contra fun h => hxO (haO
          ⟨ball_subset_ball (half_le_self ha.le) (χ.support_eq ▸ mem_support.2 h), mem_ball_self ha⟩)
        have h := hs.unique ((P (θ x)).hasFDerivAt.congr_of_eventuallyEq
          (Eventually.of_forall fun u => by simp [hΨ, hχx]))
        simpa [hχx] using congrArg (fun T => T w) h
    have hS : Bijective (P (θ x) + χ x • (Nf x - P 1)) := by
      rcases eq_or_ne (χ x) 0 with h | h
      · rw [show P (θ x) + χ x • (Nf x - P 1) = P (θ x) from
          ContinuousLinearMap.ext fun w => by simp [h]]
        exact hPb _ ⟨θ.nonneg, θ.le_one⟩
      have hxb : x ∈ ball (0 : ℂ) (a / 2) := χ.support_eq ▸ mem_support.2 h
      rw [θ.one_of_mem_closedBall (ball_subset_closedBall hxb)]
      obtain ⟨e, he⟩ := hδb (show P 1 + χ x • (Nf x - P 1) ∈ ball (e₁ : ℂ →L[ℝ] ℂ) δ by
        rw [show (e₁ : ℂ →L[ℝ] ℂ) = P 1 from rfl, mem_ball, dist_eq_norm, add_sub_cancel_left,
          norm_smul, Real.norm_eq_abs, abs_of_nonneg χ.nonneg]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) χ.le_one)
          (mem_ball_iff_norm.1 (haN x (ball_subset_ball (half_le_self ha.le) hxb))))
      exact he ▸ e.bijective
    refine bijective_of_ker fun ⟨b, w⟩ hbw => ?_
    rw [show (b, w) = (b, (0 : ℂ)) + (0, w) by simp, map_add, hx] at hbw
    have h2 := congrArg Prod.snd hbw
    simp only [Prod.snd_add, hv, zero_add, Prod.snd_zero] at h2
    obtain rfl : w = 0 := (injective_iff_map_eq_zero _).1 hS.1 w (by simpa using h2)
    rw [Prod.mk_zero_zero, map_zero, add_zero] at hbw
    exact hbw
  · have hθ : θ p.1 = 0 := θ.zero_of_le_dist (by rw [dist_zero_right]; exact har.trans hp)
    have hχ : χ p.1 = 0 := χ.zero_of_le_dist (by
      rw [dist_zero_right]; show a / 2 ≤ ‖p.1‖; linarith)
    simp [hΨ, hθ, hχ, hP0]
  · filter_upwards [(isOpen_ball.prod isOpen_ball).mem_nhds
      (show (0 : ℂ × ℂ) ∈ ball (0 : ℂ) (a / 4) ×ˢ ball (0 : ℂ) (a / 4) from
        ⟨mem_ball_self (by positivity), mem_ball_self (by positivity)⟩)] with z hz
    have h1 := χ.one_of_mem_closedBall (ball_subset_closedBall hz.1)
    have h2 := χ.one_of_mem_closedBall (ball_subset_closedBall hz.2)
    have h3 : θ z.1 = 1 := θ.one_of_mem_closedBall
      (closedBall_subset_closedBall (show a / 4 ≤ a / 2 by linarith) (ball_subset_closedBall hz.1))
    simp [hΨ, h1, h2, h3, Q]

end DiscEmbedding.Plumbing
