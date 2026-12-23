/-
A map linearised near a point by a diffeomorphism with compact support.
-/
import Canon.Lemmas.Analysis.LipschitzPerturbation
import Canon.Lemmas.Manifold.ConnectedSum.Radial
import Canon.Lemmas.PlaneIsotopy.Linearize
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Linearisation with compact support

Let `f` be a map of a finite-dimensional real inner product space which is smooth near the
origin, fixes it and has the invertible differential `A` there.  For all radii `0 < r < R` there
is a diffeomorphism `G`, the identity from radius `R` on, after which `f` is a positive multiple
of `A` on the ball of radius `r`.

`G` is a radial shrinking of the ball of radius `r` into a small one followed by the inverse of
`id + χ • (A⁻¹ f - id)`, with `χ` a radial cut-off of small support.  So `G` commutes with every
linear isometry which commutes with `f` on a given neighbourhood of the origin.

## Main results

* `SupportedLinearisation.exists_supported_linearisation`: the diffeomorphism.
-/

open Set Filter Metric Function Real
open scoped Topology ContDiff NNReal Manifold

noncomputable section

namespace SupportedLinearisation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A radial shrinking: multiplication by `κ` up to radius `r`, the identity from radius `R`. -/
theorem exists_radial_shrink {κ r R : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hr : 0 ≤ r) (hR : r < R) :
    ∃ Q : E ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E, ∃ a : ℝ → ℝ, (∀ x, Q x = a ‖x‖ • x) ∧
      (∀ x : E, ‖x‖ ≤ r → Q x = κ • x) ∧ ∀ x : E, R ≤ ‖x‖ → Q x = x := by
  have hd : 0 < R ^ 2 - r ^ 2 := sub_pos.2 (pow_lt_pow_left₀ hR hr two_ne_zero)
  obtain ⟨a, ha⟩ : ∃ a : ℝ → ℝ,
      ∀ t, a t = κ + (1 - κ) * smoothTransition ((t - r ^ 2) / (R ^ 2 - r ^ 2)) :=
    ⟨_, fun _ => rfl⟩
  have hap : ∀ t, 0 < a t := fun t => by
    rw [ha]
    exact add_pos_of_pos_of_nonneg hκ
      (mul_nonneg (sub_nonneg.2 hκ1) (smoothTransition.nonneg _))
  have has : ContDiff ℝ ∞ a := by
    rw [funext ha]
    exact contDiff_const.add (contDiff_const.mul (smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const _)))
  have hak : ∀ t ≤ r ^ 2, a t = κ := fun t ht => by
    rw [ha, smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ht) hd.le), mul_zero, add_zero]
  have ha1 : ∀ t, R ^ 2 ≤ t → a t = 1 := fun t ht => by
    rw [ha, smoothTransition.one_of_one_le ((one_le_div hd).2 (sub_le_sub_right ht _))]
    ring
  have hm : Monotone a := fun s t hst => by
    simp only [ha]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (smoothTransition.monotone
      ((div_le_div_iff_of_pos_right hd).2 (sub_le_sub_right hst _))) (sub_nonneg.2 hκ1)) κ
  -- the square of the radius after the shrinking
  obtain ⟨h, hh⟩ : ∃ h : ℝ → ℝ, ∀ t, h t = a t ^ 2 * t := ⟨_, fun _ => rfl⟩
  have hhs : ContDiff ℝ ∞ h := by
    rw [funext hh]
    exact (has.pow 2).mul contDiff_id
  have hder : ∀ t, 0 < deriv h t := fun t => by
    have he : HasDerivAt h (a t ^ 2 + 2 * a t * deriv a t * t) t := by
      rw [funext hh]
      exact (((has.differentiable (by simp) t).hasDerivAt.fun_pow 2).mul
        (hasDerivAt_id t)).congr_deriv (by simp; ring)
    -- the monotone factor is the constant `κ` near every `t < 0`
    have hz : 0 ≤ deriv a t * t := by
      rcases le_or_gt 0 t with ht | ht
      · exact mul_nonneg hm.deriv_nonneg ht
      · rw [EventuallyEq.deriv_eq (f := fun _ => κ) ?_, deriv_const, zero_mul]
        filter_upwards [Iio_mem_nhds ht] with s hs
        exact hak s (hs.le.trans (sq_nonneg r))
    rw [he.deriv, mul_assoc]
    exact add_pos_of_pos_of_nonneg (pow_pos (hap t) 2)
      (mul_nonneg (mul_nonneg zero_le_two (hap t).le) hz)
  have hsurj : Surjective h := fun y => by
    refine mem_range_of_exists_le_of_exists_ge hhs.continuous ?_ ?_
    · refine ⟨min (y / κ ^ 2) 0, ?_⟩
      rw [hh, hak _ ((min_le_right _ _).trans (sq_nonneg r))]
      calc κ ^ 2 * min (y / κ ^ 2) 0 ≤ κ ^ 2 * (y / κ ^ 2) :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) (sq_nonneg κ)
        _ = y := mul_div_cancel₀ _ (by positivity)
    · refine ⟨max y (R ^ 2), ?_⟩
      rw [hh, ha1 _ (le_max_right _ _), one_pow, one_mul]
      exact le_max_left _ _
  let e : ℝ ≃ₜ ℝ :=
    ((strictMono_of_deriv_pos hder).orderIsoOfSurjective h hsurj).toHomeomorph
  have hes : ContDiff ℝ ∞ (e.symm : ℝ → ℝ) :=
    e.contDiff_symm_deriv (f' := deriv h) (fun t => (hder t).ne')
      (fun t => (hhs.differentiable (by simp) t).hasDerivAt) hhs
  have hl : ∀ t, e.symm (a t ^ 2 * t) = t := fun t => by
    rw [← hh]
    exact e.symm_apply_apply t
  have hre : ∀ t, a (e.symm t) ^ 2 * e.symm t = t := fun t => by
    rw [← hh]
    exact e.apply_symm_apply t
  let b : ℝ → ℝ := fun t => (a (e.symm t))⁻¹
  have hb : ∀ t, b t ^ 2 * t = e.symm t := fun t => by
    show (a (e.symm t))⁻¹ ^ 2 * t = e.symm t
    conv_lhs => arg 2; rw [← hre t]
    rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ (hap _).ne', one_pow, one_mul]
  refine ⟨Manifold.radialDiffeomorph a b (fun t _ => has.contDiffAt)
    (fun t _ => ((has.comp hes).inv fun s => (hap _).ne').contDiffAt)
    (fun t _ => by simp only [b, hl]; exact inv_mul_cancel₀ (hap t).ne')
    (fun t _ => by rw [hb]; exact mul_inv_cancel₀ (hap _).ne'),
    fun s => a (s ^ 2), fun x => rfl, fun x hx => ?_, fun x hx => ?_⟩
  · show a (‖x‖ ^ 2) • x = κ • x
    rw [hak _ (pow_le_pow_left₀ (norm_nonneg x) hx 2)]
  · show a (‖x‖ ^ 2) • x = x
    rw [ha1 _ (pow_le_pow_left₀ (hr.trans hR.le) hx 2), one_smul]

variable [FiniteDimensional ℝ E]

variable (E) in
/-- Radial cut-offs at all scales, with the Lipschitz constants of the rescaled cut-off. -/
theorem exists_radial_cutoff : ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ : ℝ, 0 < ρ → ∃ β : ℝ → ℝ,
    ContDiff ℝ ∞ (fun x : E => β ‖x‖) ∧ (∀ s, β s ∈ Icc (0 : ℝ) 1) ∧
      (∀ s ∈ Icc 0 ρ, β s = 1) ∧ (∀ s, 2 * ρ ≤ s → β s = 0) ∧
      ∀ x y : E, |β ‖x‖ - β ‖y‖| ≤ C / ρ * ‖x - y‖ := by
  let χ : E → ℝ := fun x => smoothTransition ((4 - ‖x‖ ^ 2) / 3)
  have hχ : ContDiff ℝ ∞ χ :=
    smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _)
  have hzero : ∀ s : ℝ, 2 ≤ s → smoothTransition ((4 - s ^ 2) / 3) = 0 := fun s hs =>
    smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by norm_num))
  have hsupp : HasCompactSupport χ :=
    HasCompactSupport.intro (isCompact_closedBall (0 : E) 2) fun x hx => by
      rw [mem_closedBall_zero_iff, not_le] at hx
      exact hzero _ hx.le
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ) hsupp
    (hχ.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)) one_ne_zero
  refine ⟨C, C.coe_nonneg, fun ρ hρ => ?_⟩
  have hnorm : ∀ x : E, ‖ρ⁻¹ • x‖ = ρ⁻¹ * ‖x‖ := fun x => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hρ)]
  refine ⟨fun s => smoothTransition ((4 - (ρ⁻¹ * s) ^ 2) / 3), ?_,
    fun s => ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩, fun s hs => ?_,
    fun s hs => hzero _ (by rwa [le_inv_mul_iff₀ hρ, mul_comm]), fun x y => ?_⟩
  · simp only [← hnorm]
    exact hχ.comp (contDiff_id.const_smul ρ⁻¹)
  · have h1 : ρ⁻¹ * s ≤ 1 := (inv_mul_le_iff₀ hρ).2 (by linarith [hs.2])
    have h0 : 0 ≤ ρ⁻¹ * s := mul_nonneg (inv_nonneg.2 hρ.le) hs.1
    exact smoothTransition.one_of_one_le ((one_le_div (by norm_num)).2 (by nlinarith))
  · have h1 := hC.dist_le_mul (ρ⁻¹ • x) (ρ⁻¹ • y)
    rw [Real.dist_eq, dist_eq_norm, ← smul_sub, hnorm] at h1
    simp only [χ, hnorm] at h1
    exact h1.trans_eq (by ring)

/-- **Linearisation with compact support.**  If `f` is smooth near the origin, fixes it and has
the differential `A` there, then for `0 < r < R` and a neighbourhood `U` of the origin there is
a diffeomorphism `G`, the identity from radius `R` on, which carries the ball of radius `r` into
`U`, to points at which `f` is smooth, such that `f ∘ G = κ A` on that ball for some `κ > 0`.
`G` commutes with every linear isometry that commutes with `f` on `U`. -/
theorem exists_supported_linearisation {f : E → E} {A : E ≃L[ℝ] E}
    (hf : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ f x) (h0 : f 0 = 0)
    (hA : HasFDerivAt f (A : E →L[ℝ] E) 0) {U : Set E} (hU : U ∈ 𝓝 0) {r R : ℝ}
    (hr : 0 < r) (hR : r < R) :
    ∃ G : E ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E, ∃ κ : ℝ, 0 < κ ∧ (∀ x, R ≤ ‖x‖ → G x = x) ∧ G 0 = 0 ∧
      (∀ x, ‖x‖ ≤ r → G x ∈ U ∧ ContDiffAt ℝ ∞ f (G x) ∧ f (G x) = κ • A x) ∧
      ∀ L : E ≃ₗᵢ[ℝ] E, (∀ x ∈ U, f (L x) = L (f x)) → ∀ x, G (L x) = L (G x) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨W, hWf, hW, h0W⟩ := _root_.eventually_nhds_iff.1 (hf.and hU)
  -- the difference `A⁻¹ f - id` is Lipschitz with any constant near the origin
  let φ : E → E := fun x => A.symm (f x) - x
  have hφ : ContDiffOn ℝ ∞ φ W := fun x hx =>
    ((A.symm.contDiff.contDiffAt.comp x (hWf x hx).1).sub contDiffAt_id).contDiffWithinAt
  have hφ0 : φ 0 = 0 := by simp [φ, h0]
  have hφ' : HasFDerivAt φ (0 : E →L[ℝ] E) 0 :=
    ((A.symm.toContinuousLinearMap.hasFDerivAt.comp 0 hA).sub (hasFDerivAt_id 0)).congr_fderiv
      (ContinuousLinearMap.ext fun v => by simp)
  obtain ⟨C, hC0, hC⟩ := exists_radial_cutoff E
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ≥0, (ε : ℝ) = 1 / (2 * (2 * C + 1)) :=
    ⟨⟨_, by positivity⟩, rfl⟩
  have hεpos : 0 < ε := by
    rw [← NNReal.coe_lt_coe, hε]
    positivity
  obtain ⟨s, hs, happ⟩ :=
    ((hφ.contDiffAt (hW.mem_nhds h0W)).hasStrictFDerivAt' hφ' (by simp)).approximates_deriv_on_nhds
      (Or.inr hεpos)
  obtain ⟨δ, hδ, hδs⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem hs (hW.mem_nhds h0W))
  obtain ⟨ρ, hρ, hρδ, hρR⟩ : ∃ ρ : ℝ, 0 < ρ ∧ 2 * ρ ≤ δ ∧ 2 * ρ ≤ R :=
    ⟨min δ R / 2, half_pos (lt_min hδ (hr.trans hR)), by linarith [min_le_left δ R],
      by linarith [min_le_right δ R]⟩
  have hB : ∀ x ∈ closedBall (0 : E) (2 * ρ), x ∈ s ∧ x ∈ W := fun x hx =>
    hδs (closedBall_subset_closedBall hρδ hx)
  have hlip : ∀ x ∈ closedBall (0 : E) (2 * ρ), ∀ y ∈ closedBall (0 : E) (2 * ρ),
      ‖φ x - φ y‖ ≤ ε * ‖x - y‖ := fun x hx y hy => by
    simpa using happ x (hB x hx).1 y (hB y hy).1
  have hbound : ∀ x ∈ closedBall (0 : E) (2 * ρ), ‖φ x‖ ≤ 2 * ρ * ε := fun x hx => by
    have h := hlip x hx 0 (mem_closedBall_self (by positivity))
    rw [hφ0, sub_zero, sub_zero] at h
    exact h.trans (by rw [mul_comm]; gcongr; exact mem_closedBall_zero_iff.1 hx)
  obtain ⟨β, hβs, hβ01, hβ1, hβ0, hβl⟩ := hC ρ hρ
  have hβout : ∀ x : E, x ∉ closedBall (0 : E) (2 * ρ) → β ‖x‖ = 0 := fun x hx =>
    hβ0 _ (not_le.1 fun h => hx (mem_closedBall_zero_iff.2 h)).le
  -- the cut-off perturbation of the identity
  let g : E → E := fun x => β ‖x‖ • φ x
  have hgs : ContDiff ℝ ∞ g := PlaneIsotopy.contDiff_cutoff_smul hW isClosed_closedBall
    (fun x hx => (hB x hx).2) hβs hφ hβout
  have hgl : LipschitzWith (1 / 2) g := LipschitzWith.of_dist_le_mul fun x y => by
    rw [dist_eq_norm, dist_eq_norm]
    have h := PlaneIsotopy.norm_cutoff_smul_sub_le (χ := fun x : E => β ‖x‖) (L := C / ρ)
      (M := 2 * ρ * ε) (ε := ε) (div_nonneg hC0 hρ.le) (by positivity) ε.coe_nonneg hβl
      (fun x => abs_le.2 ⟨by linarith [(hβ01 ‖x‖).1], (hβ01 ‖x‖).2⟩) hβout hbound hlip x y
    have he : C / ρ * (2 * ρ * ε) + ε = 1 / 2 := by
      rw [hε]
      field_simp
    rw [he] at h
    simpa [g] using h
  have hhalf : (1 / 2 : ℝ≥0) < 1 := by norm_num
  obtain ⟨P, hP⟩ : ∃ P : E ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E, ∀ x, P x = x + g x :=
    ⟨{ toEquiv := (LipschitzPerturbation.homeomorph g hgl hhalf).toEquiv
       contMDiff_toFun := (LipschitzPerturbation.contDiff_homeomorph hgl hhalf hgs).contMDiff
       contMDiff_invFun :=
        (LipschitzPerturbation.contDiff_homeomorph_symm hgl hhalf (by simp) hgs).contMDiff },
      fun _ => rfl⟩
  have hg0 : g 0 = 0 := by simp [g, hφ0]
  have hPnorm : ∀ y, ‖y‖ ≤ 2 * ‖P y‖ := fun y => by
    have h1 : ‖g y‖ ≤ 1 / 2 * ‖y‖ := by simpa [hg0] using hgl.norm_sub_le y 0
    have h2 : ‖y‖ ≤ ‖P y‖ + ‖g y‖ := by simpa [hP] using norm_sub_le (y + g y) (g y)
    linarith
  -- the shrinking
  obtain ⟨κ, hκ, hκ1, hκρ⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ 2 * (κ * r) ≤ ρ :=
    ⟨min 1 (ρ / (2 * r)), lt_min one_pos (by positivity), min_le_left _ _, by
      calc 2 * (min 1 (ρ / (2 * r)) * r) ≤ 2 * (ρ / (2 * r) * r) := by
            gcongr; exact min_le_right _ _
        _ = ρ := by field_simp⟩
  obtain ⟨Q, a, hQa, hQr, hQR⟩ := exists_radial_shrink (E := E) hκ hκ1 hr.le hR
  refine ⟨Q.trans P.symm, κ, hκ, fun x hx => ?_, ?_, fun x hx => ?_, fun L hL x => ?_⟩
  · show P.symm (Q x) = x
    rw [hQR x hx]
    refine P.symm_apply_eq.2 ?_
    simp [hP, g, hβ0 _ (hρR.trans hx)]
  · show P.symm (Q 0) = 0
    refine P.symm_apply_eq.2 ?_
    simp [hP, hg0, hQa]
  · show P.symm (Q x) ∈ U ∧ ContDiffAt ℝ ∞ f (P.symm (Q x)) ∧ f (P.symm (Q x)) = κ • A x
    set y := P.symm (Q x) with hy
    have hPy : P y = κ • x := by rw [hy, P.apply_symm_apply, hQr x hx]
    have hyρ : ‖y‖ ≤ ρ := by
      refine (hPnorm y).trans (le_trans ?_ hκρ)
      rw [hPy, norm_smul, Real.norm_eq_abs, abs_of_pos hκ]
      gcongr
    have hyW := (hB y (mem_closedBall_zero_iff.2 (by linarith))).2
    refine ⟨(hWf y hyW).2, (hWf y hyW).1, ?_⟩
    have e : A.symm (f y) = κ • x := by
      rw [← hPy, hP]
      simp [g, φ, hβ1 _ ⟨norm_nonneg y, hyρ⟩]
    rw [← A.apply_symm_apply (f y), e, map_smul]
  · show P.symm (Q (L x)) = L (P.symm (Q x))
    -- the differential commutes with `L`
    have hAL : ∀ v, A (L v) = L (A v) := fun v => by
      have h1 : HasFDerivAt (fun z => f (L z))
          ((A : E →L[ℝ] E).comp (L.toContinuousLinearEquiv : E →L[ℝ] E)) 0 := by
        have hA' : HasFDerivAt f (A : E →L[ℝ] E) (L 0) := by rwa [map_zero]
        exact hA'.comp 0 L.toContinuousLinearEquiv.hasFDerivAt
      have h2 : HasFDerivAt (fun z => L (f z))
          ((L.toContinuousLinearEquiv : E →L[ℝ] E).comp (A : E →L[ℝ] E)) 0 :=
        L.toContinuousLinearEquiv.hasFDerivAt.comp 0 hA
      exact congr($((h1.congr_of_eventuallyEq
        (eventually_of_mem hU fun z hz => (hL z hz).symm)).unique h2) v)
    have hPL : ∀ z, P (L z) = L (P z) := fun z => by
      simp only [hP, g, L.norm_map, map_add, map_smul]
      by_cases hz : z ∈ closedBall (0 : E) (2 * ρ)
      · congr 2
        simp only [φ, map_sub, hL z (hWf z (hB z hz).2).2]
        congr 1
        apply A.injective
        rw [hAL, A.apply_symm_apply, A.apply_symm_apply]
      · simp [hβout z hz]
    refine P.symm_apply_eq.2 ?_
    show Q (L x) = P (L (P.symm (Q x)))
    rw [hPL, P.apply_symm_apply, hQa, hQa, L.norm_map, map_smul]

end SupportedLinearisation

end
