/-
Growth of the function of a tube away from a tunnel.
-/
import Canon.Lemmas.Checks.Tunnels.AxisGrowth
import Canon.Lemmas.Checks.Tunnels.SpokeLevel
import Canon.Lemmas.Knot.CoreGeneralPosition.Core

/-!
# The function of a tube near a tunnel

## Main results

* `Checks.Tunnels.eventually_growth_spokeLevel`: where the axis of a chart runs on a radius of a
  tube, the function of the tube which vanishes on the radius grows away from the axis.
-/

open Set Function Filter Complex
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace Checks.Tunnels

open Manifold3.TunnelFilling

variable {J : Type*} [Fintype J] {a : J → ℝ} {v : J → ℂ}

/-- Two coordinates across a radius of the tube, at which they vanish. -/
def acrossFn (b : ℝ) (u : ℂ) (p : ℝ × ℂ) : ℂ :=
  (√2 * Real.sin ((p.1 - b) / 2) : ℝ) + ((p.2 * conj u).im : ℝ) * I

/-- The coordinates are smooth. -/
theorem contDiff_acrossFn (b : ℝ) (u : ℂ) : ContDiff ℝ ∞ (acrossFn b u) := by
  refine (ofRealCLM.contDiff.comp (contDiff_const.mul (Real.contDiff_sin.comp
    ((contDiff_fst.sub contDiff_const).div_const 2)))).add ((ofRealCLM.contDiff.comp
      (imCLM.contDiff.comp (contDiff_snd.mul contDiff_const))).mul contDiff_const)

/-- The square of the length of the coordinates. -/
theorem norm_acrossFn_sq (b : ℝ) (u : ℂ) (p : ℝ × ℂ) :
    ‖acrossFn b u p‖ ^ 2 = 1 - Real.cos (p.1 - b) + (p.2 * conj u).im ^ 2 := by
  rw [acrossFn, ← normSq_eq_norm_sq, normSq_add_mul_I, mul_pow, Real.sq_sqrt two_pos.le]
  have h1 := Real.cos_two_mul ((p.1 - b) / 2)
  rw [mul_div_cancel₀ _ two_ne_zero] at h1
  linarith [Real.sin_sq_add_cos_sq ((p.1 - b) / 2)]

/-- The coordinates are regular on the radius. -/
theorem surjective_fderiv_acrossFn {b : ℝ} {u : ℂ} (hu : ‖u‖ = 1) {p : ℝ × ℂ} (hp : p.1 = b) :
    Surjective (fderiv ℝ (acrossFn b u) p) := fun ζ => by
  have hd : HasFDerivAt (acrossFn b u) (fderiv ℝ (acrossFn b u) p) p :=
    ((contDiff_acrossFn b u).differentiable (by simp) p).hasFDerivAt
  have hl : HasDerivAt (fun r : ℝ => p + r • ((√2 * ζ.re, ζ.im * I * u) : ℝ × ℂ))
      (√2 * ζ.re, ζ.im * I * u) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((√2 * ζ.re, ζ.im * I * u) : ℝ × ℂ)).const_add p
  have h1 : HasDerivAt (fun r : ℝ => acrossFn b u (p + r • ((√2 * ζ.re, ζ.im * I * u) : ℝ × ℂ)))
      (fderiv ℝ (acrossFn b u) p (√2 * ζ.re, ζ.im * I * u)) 0 := by
    have hd' : HasFDerivAt (acrossFn b u) (fderiv ℝ (acrossFn b u) p)
        (p + (0 : ℝ) • ((√2 * ζ.re, ζ.im * I * u) : ℝ × ℂ)) := by
      rwa [zero_smul, add_zero]
    exact hd'.comp_hasDerivAt 0 hl
  refine ⟨(√2 * ζ.re, ζ.im * I * u), h1.unique ?_⟩
  have h2 : (fun r : ℝ => acrossFn b u (p + r • ((√2 * ζ.re, ζ.im * I * u) : ℝ × ℂ))) =
      fun r : ℝ => ((√2 * Real.sin (r * (√2 * ζ.re) / 2) : ℝ) : ℂ) +
        (((p.2 * conj u).im + r * ζ.im : ℝ) : ℂ) * I := by
    funext r
    have h3 : ζ.im * I * u * conj u = ζ.im * I := by
      rw [mul_assoc, mul_conj, normSq_eq_norm_sq, hu, one_pow, ofReal_one, mul_one]
    have h4 : ((p.2 + (r : ℂ) * (ζ.im * I * u)) * conj u).im = (p.2 * conj u).im + r * ζ.im := by
      rw [add_mul, mul_assoc (r : ℂ), h3, add_im, im_ofReal_mul, im_ofReal_mul, I_im, mul_one]
    simp only [acrossFn, Prod.fst_add, Prod.smul_fst, smul_eq_mul, hp, add_sub_cancel_left,
      Prod.snd_add, Prod.smul_snd, real_smul, h4]
  have h5 : HasDerivAt (fun r : ℝ => √2 * Real.sin (r * (√2 * ζ.re) / 2)) ζ.re 0 := by
    have h6 := ((((hasDerivAt_id (0 : ℝ)).mul_const (√2 * ζ.re)).div_const 2).sin).const_mul √2
    refine h6.congr_deriv ?_
    have h7 := Real.mul_self_sqrt (zero_le_two (α := ℝ))
    simp only [id_eq, zero_mul, zero_div, Real.cos_zero, one_mul]
    linear_combination ζ.re / 2 * h7
  have h8 : HasDerivAt (fun r : ℝ => (p.2 * conj u).im + r * ζ.im) ζ.im 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ζ.im).const_add (p.2 * conj u).im
  rw [h2]
  exact (h5.ofReal_comp.add (h8.ofReal_comp.mul_const I)).congr_deriv (re_add_im ζ)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {K : Knot.Link (𝓡 3) M 1} {T : Knot.Tube K}

/-- **Growth away from a tunnel.**  Let the axis of a chart lie on a radius of the tube, at a point
and at the heights of a given set nearby.  Then near the point and at those heights the function of
the tube is positive off the axis and grows as one moves away from it. -/
theorem eventually_growth_spokeLevel (hv : ∀ j, ‖v j‖ = 1)
    (ha : Pairwise fun j k => Real.cos (a j - a k) ≠ 1) {φ : E3 → M}
    (hφ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ) {j : J} {q₀ : E3} (h0 : q₀ 0 = 0) (h1 : q₀ 1 = 0)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hq₀ : φ q₀ = T 0 (a j, r₀ * v j)) {S : Set ℝ}
    (hS : UniqueDiffWithinAt ℝ S (q₀ 2)) (hS2 : q₀ 2 ∈ S)
    (hax : ∀ q : E3, q 2 ∈ S → q 0 = 0 → q 1 = 0 → ∃ r : ℝ, φ q = T 0 (a j, r * v j)) :
    ∀ᶠ q in 𝓝 q₀, q 2 ∈ S → q 0 ≠ 0 ∨ q 1 ≠ 0 → 0 < spokeLevel a v T (φ q) ∧
      ∃ d > 0, HasDerivAt (fun r : ℝ => spokeLevel a v T (φ (thin r q))) d 1 := by
  classical
  set p₀ : ℝ × ℂ := (a j, r₀ * v j)
  have hjj : v j * conj (v j) = 1 := by
    rw [mul_conj, normSq_eq_norm_sq, hv, one_pow, ofReal_one]
  obtain ⟨Φ, hp₀, hΦ⟩ := T.isLocalDiffeomorphAt_self 0 p₀
  set h : E3 → ℝ × ℂ := fun q => Φ.symm (φ q)
  have hΦT : ∀ x ∈ Φ.target, T 0 (Φ.symm x) = x := fun x hx =>
    (hΦ (Φ.toPartialEquiv.map_target hx)).trans (Φ.toPartialEquiv.right_inv hx)
  have hφ₀ : φ q₀ ∈ Φ.target := by
    rw [hq₀, hΦ hp₀]
    exact Φ.map_source hp₀
  have hh₀ : h q₀ = p₀ := by
    simp only [h]
    rw [hq₀, hΦ hp₀]
    exact Φ.toPartialEquiv.left_inv hp₀
  have hT : ∀ᶠ q in 𝓝 q₀, T 0 (h q) = φ q := by
    filter_upwards [(hφ.contMDiff.continuous.continuousAt).preimage_mem_nhds
      (Φ.open_target.mem_nhds hφ₀)] with q hq using hΦT _ hq
  have hhc : ContDiffAt ℝ ∞ h q₀ :=
    ((Φ.symm.contMDiffOn.contMDiffAt (Φ.open_target.mem_nhds hφ₀)).comp q₀
      hφ.contMDiff.contMDiffAt).contDiffAt
  have hhs : Surjective (fderiv ℝ h q₀) := fun ζ => by
    have h2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) (h q₀) :=
      (T.contMDiff_self 0).mdifferentiableAt (by simp)
    have h3 : mfderiv (𝓡 3) (𝓡 3) φ q₀ = (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) (h q₀)).comp
        (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℂ) h q₀) := by
      rw [← mfderiv_comp q₀ h2 (hhc.differentiableAt (by simp)).mdifferentiableAt]
      exact (Filter.EventuallyEq.mfderiv_eq hT).symm
    obtain ⟨x, hx⟩ := ((hφ q₀).mfderivToContinuousLinearEquiv (by simp)).surjective
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) (h q₀) ζ)
    refine ⟨x, (T.mfderiv_self_bijective 0 (h q₀)).1 ?_⟩
    rw [← mfderiv_eq_fderiv]
    exact (DFunLike.congr_fun h3 x).symm.trans hx
  -- the function of the tube is the square of a length
  set c : ℝ × ℂ → ℝ := fun p =>
    ‖p.2‖ ^ 2 * ∏ k ∈ Finset.univ.erase j, (1 - Real.cos (p.1 - a k) + rayFn (p.2 * conj (v k)))
  have hc : ContDiff ℝ ∞ c := ((contDiff_norm_sq ℝ).comp contDiff_snd).mul (contDiff_prod
    fun k _ => (contDiff_const.sub (Real.contDiff_cos.comp (contDiff_fst.sub contDiff_const))).add
      (contDiff_rayFn.comp (contDiff_snd.mul contDiff_const)))
  have hc0 : 0 < c p₀ := by
    refine mul_pos (pow_pos (norm_pos_iff.2 (mul_ne_zero (ofReal_ne_zero.2 hr₀.ne') fun h => ?_)) 2)
      (Finset.prod_pos fun k hk => add_pos_of_pos_of_nonneg (sub_pos.2
        ((Real.cos_le_one _).lt_of_ne (ha (Finset.ne_of_mem_erase hk).symm))) (rayFn_nonneg _))
    simpa [h] using hv j
  have hcn : ∀ p, 0 ≤ c p := fun p =>
    mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _ => factor_nonneg _ _ _)
  set g : E3 → ℂ := fun q => √(c (h q)) • acrossFn (a j) (v j) (h q)
  have hpj : p₀.2 * conj (v j) = r₀ := by
    change (r₀ : ℂ) * v j * conj (v j) = r₀
    rw [mul_assoc, hjj, mul_one]
  have hgT : ∀ᶠ q in 𝓝 q₀, spokeLevel a v T (φ q) = ‖g q‖ ^ 2 := by
    have h2 : ContinuousAt (fun q => ((h q).2 * conj (v j)).re) q₀ := by
      have := hhc.continuousAt
      fun_prop
    filter_upwards [hT, h2.eventually (eventually_gt_nhds (show 0 < ((h q₀).2 * conj (v j)).re by
      rw [hh₀, hpj, ofReal_re]; exact hr₀))] with q hq hq'
    rw [← hq, spokeLevel_apply, norm_smul, mul_pow, norm_acrossFn_sq, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (hcn _), spokeFn, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    have h3 : rayFn ((h q).2 * conj (v j)) = ((h q).2 * conj (v j)).im ^ 2 := by
      rw [rayFn, Real.smoothTransition.zero_of_nonpos (neg_nonpos.2 hq'.le), mul_zero, add_zero]
    rw [h3]
    ring
  have hA0 : acrossFn (a j) (v j) p₀ = 0 := by
    rw [acrossFn, hpj]
    simp [p₀]
  have hcs : ContDiffAt ℝ ∞ (fun q => √(c (h q))) q₀ :=
    (hc.contDiffAt.comp q₀ hhc).sqrt (by rw [comp_apply, hh₀]; exact hc0.ne')
  have hAs : ContDiffAt ℝ ∞ (fun q => acrossFn (a j) (v j) (h q)) q₀ :=
    (contDiff_acrossFn _ _).contDiffAt.comp q₀ hhc
  have hgs : Surjective (fderiv ℝ g q₀) := fun ζ => by
    have h2 := (hcs.differentiableAt (by simp)).hasFDerivAt.smul
      (hAs.differentiableAt (by simp)).hasFDerivAt
    have h3 : fderiv ℝ (fun q => acrossFn (a j) (v j) (h q)) q₀ =
        (fderiv ℝ (acrossFn (a j) (v j)) p₀).comp (fderiv ℝ h q₀) := by
      rw [← hh₀]
      exact fderiv_comp q₀ ((contDiff_acrossFn _ _).differentiable (by simp) _)
        (hhc.differentiableAt (by simp))
    obtain ⟨y, hy⟩ := surjective_fderiv_acrossFn (b := a j) (hv j) (p := p₀) rfl
      ((√(c p₀))⁻¹ • ζ)
    obtain ⟨x, hx⟩ := hhs y
    refine ⟨x, ?_⟩
    have h4 : fderiv ℝ g q₀ = _ := HasFDerivAt.fderiv h2
    rw [h4, h3, hh₀, hA0]
    simp only [ContinuousLinearMap.smulRight_zero, add_zero, smul_apply,
      ContinuousLinearMap.comp_apply, hx, hy]
    exact smul_inv_smul₀ (Real.sqrt_ne_zero'.2 hc0) ζ
  have hg0 : ∀ᶠ q in 𝓝 q₀, q 2 ∈ S → q 0 = 0 → q 1 = 0 → g q = 0 := by
    filter_upwards [hT] with q hq hq2 hq0 hq1
    obtain ⟨r, hr⟩ := hax q hq2 hq0 hq1
    obtain ⟨-, hw, k, hk⟩ := T.injective (s := (h q).1) (w := (h q).2) (hq.trans hr)
    have h2 : (h q).2 * conj (v j) = r := by rw [hw, mul_assoc, hjj, mul_one]
    have h3 : Real.sin (((h q).1 - a j) / 2) = 0 := by
      rw [hk, show (k : ℝ) * (2 * Real.pi) / 2 = k * Real.pi by ring, Real.sin_int_mul_pi]
    simp only [g, acrossFn, h2, h3]
    simp
  filter_upwards [eventually_growth h0 h1 (hcs.smul hAs) hgs hS hS2 hg0, hgT.eventually_nhds]
    with q hq hq' hqS hq1
  obtain ⟨h2, d, hd, h3⟩ := hq hqS hq1
  refine ⟨hq'.self_of_nhds ▸ pow_pos (norm_pos_iff.2 h2) 2, d, hd, h3.congr_of_eventuallyEq ?_⟩
  have h4 : Continuous fun r : ℝ => thin r q := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    exacts [continuous_id.mul continuous_const, continuous_id.mul continuous_const,
      continuous_const]
  exact (h4.tendsto' 1 q (thin_one q)).eventually hq'

end Checks.Tunnels
