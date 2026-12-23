/-
Exponentials near the origin in a compact Lie group.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.SmoothExponential

/-!
# Small exponentials

Let `ex` be the exponential map of a compact Lie group read in a faithful representation.  The
adjoint action of `ex v` fixes the vectors that commute with `v`; conversely, for small `v` it
fixes no other vector, since `ex` is one to one near `0`.

## Main results

* `Goldman.CompactErgodicity.eventually_bracket_eq_zero_of_chartAd_expMap_eq`: fixed vectors of
  small exponentials commute with the exponent.
* `Goldman.CompactErgodicity.contDiff_chartAd_expMap`: the adjoint action of exponentials.
-/

open Filter Function NormedSpace Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Goldman.CompactErgodicity

open LieGroup LieGroup.ChartCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [CompactSpace G] [T2Space G] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
  [FiniteDimensional ℝ A] {φ : G →* A} (hφ : Continuous φ) (hinj : Injective φ)
  {ex : E → G} (hex : ∀ v, φ (ex v) = exp (repDeriv φ v))

include hφ hinj hex in
/-- The adjoint action of an exponential fixes the vectors that commute with the exponent. -/
theorem chartAd_expMap_eq_self {v w : E} (h : structureForm 𝓘(ℝ, E) G v w = 0) :
    chartAd 𝓘(ℝ, E) (ex v) w = w := by
  have : CompleteSpace A := FiniteDimensional.complete ℝ A
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  have hc : Commute (repDeriv φ v) (repDeriv φ w) := by
    have h' := repDeriv_structureForm hφ v w
    rw [h, map_zero, eq_comm, sub_eq_zero] at h'
    exact h'.symm
  refine repDeriv_injective hφ hinj ?_
  rw [repDeriv_chartAd hφ, hex, hc.exp_left.eq, mul_assoc, ← hex, ← map_mul, mul_inv_cancel,
    map_one, mul_one]

include hex in
omit [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ, E) ∞ G] [CompactSpace G] [T2Space G] in
/-- The representation of the inverse of an exponential. -/
theorem map_inv_expMap (v : E) : φ (ex v)⁻¹ = exp (-repDeriv φ v) := by
  have : CompleteSpace A := FiniteDimensional.complete ℝ A
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  have h1 : φ (ex v)⁻¹ * φ (ex v) = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have h2 : exp (repDeriv φ v) * exp (-repDeriv φ v) = 1 := by
    rw [← exp_add_of_commute ((Commute.refl (repDeriv φ v)).neg_right), add_neg_cancel, exp_zero]
  rw [hex] at h1
  exact left_inv_eq_right_inv h1 h2

include hφ hinj hex in
/-- **Fixed vectors of small exponentials commute with the exponent.** -/
theorem eventually_bracket_eq_zero_of_chartAd_expMap_eq : ∀ᶠ v in 𝓝 (0 : E),
    ∀ x, chartAd 𝓘(ℝ, E) (ex v) x = x → structureForm 𝓘(ℝ, E) G v x = 0 := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : CompleteSpace A := FiniteDimensional.complete ℝ A
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  set R := repDeriv (E := E) φ
  obtain ⟨L, hL⟩ := R.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (repDeriv_injective hφ hinj))
  let Lc : A →L[ℝ] E := LinearMap.toContinuousLinearMap L
  have hd : HasStrictFDerivAt (fun v => Lc (exp (R v)))
      ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) 0 := by
    have h := Lc.hasStrictFDerivAt.comp (0 : E) <|
      (show HasStrictFDerivAt exp (1 : A →L[ℝ] A) (R 0) by
        rw [map_zero]; exact hasStrictFDerivAt_exp_zero).comp (0 : E) R.hasStrictFDerivAt
    exact h.congr_fderiv (ContinuousLinearMap.ext fun u => LinearMap.congr_fun hL u)
  obtain ⟨N, hN, hNo, h0N⟩ := eventually_nhds_iff.1 hd.eventually_left_inverse
  obtain ⟨ex', hex', -, -, hconj, -⟩ := exists_smooth_exponential (E := E) hφ hinj
  obtain rfl : ex = ex' := funext fun v => hinj (by rw [hex, hex'])
  filter_upwards [hNo.mem_nhds h0N] with v hv x hx
  obtain ⟨γ, -, hγc, hγ0, -, hfix, hγd⟩ := exists_oneParameter_of_injective hφ hinj x
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), chartAd 𝓘(ℝ, E) (γ s) v ∈ N := by
    refine (hγd v 0).continuousAt.preimage_mem_nhds ?_
    simpa [hγ0] using hNo.mem_nhds hv
  have heq : (fun s => chartAd 𝓘(ℝ, E) (γ s) v) =ᶠ[𝓝 0] fun _ => v := by
    filter_upwards [hev] with s hs
    have h : ex (chartAd 𝓘(ℝ, E) (γ s) v) = ex v := by
      rw [hconj, ← ((hfix (ex v)).1 hx s).eq, mul_inv_cancel_right]
    have h' := congrArg (fun k => Lc (φ k)) h
    simp only [hex] at h'
    exact (hN _ hs).symm.trans ((congrArg _ h').trans (hN v hv))
  have h0 := (hγd v 0).unique ((hasDerivAt_const (0 : ℝ) v).congr_of_eventuallyEq heq)
  rw [structureForm_swap]
  simpa [hγ0] using h0

include hφ hinj hex in
/-- The adjoint action of exponentials is continuously differentiable, and near the identity it
moves a vector by the bracket. -/
theorem contDiff_chartAd_expMap :
    ContDiff ℝ 1 (fun p : E × E => chartAd 𝓘(ℝ, E) (ex p.1) p.2) ∧
      ∀ w₀ : E, HasStrictFDerivAt (fun p : E × E => chartAd 𝓘(ℝ, E) (ex p.1) p.2)
        (ContinuousLinearMap.snd ℝ E E +
          (structureForm 𝓘(ℝ, E) G w₀).comp (ContinuousLinearMap.fst ℝ E E)) (0, w₀) := by
  have : CompleteSpace A := FiniteDimensional.complete ℝ A
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  set R := repDeriv (E := E) φ
  obtain ⟨L, hL⟩ := R.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (repDeriv_injective hφ hinj))
  let Lc : A →L[ℝ] E := LinearMap.toContinuousLinearMap L
  have hLR : ∀ u, Lc (R u) = u := fun u => LinearMap.congr_fun hL u
  have hform : (fun p : E × E => chartAd 𝓘(ℝ, E) (ex p.1) p.2) =
      fun p => Lc (exp (R p.1) * R p.2 * exp (-R p.1)) := funext fun p => by
    rw [← hLR (chartAd 𝓘(ℝ, E) (ex p.1) p.2), repDeriv_chartAd hφ, hex, map_inv_expMap hex]
  have hexp : ContDiff ℝ 1 (exp : A → A) :=
    contDiff_iff_contDiffAt.2 fun x => (exp_analytic (𝕂 := ℝ) x).contDiffAt
  rw [hform]
  refine ⟨Lc.contDiff.comp (((hexp.comp (R.contDiff.comp contDiff_fst)).mul
    (R.contDiff.comp contDiff_snd)).mul (hexp.comp (R.contDiff.comp contDiff_fst).neg)),
    fun w₀ => ?_⟩
  let fs := ContinuousLinearMap.fst ℝ E E
  have he : HasStrictFDerivAt exp (1 : A →L[ℝ] A) (0 : A) := hasStrictFDerivAt_exp_zero
  have h1 : HasStrictFDerivAt (fun p : E × E => exp (R p.1)) (R.comp fs) (0, w₀) :=
    ((show HasStrictFDerivAt exp (1 : A →L[ℝ] A) (R.comp fs ((0 : E), w₀)) by
      simpa [fs] using he).comp ((0 : E), w₀) (R.comp fs).hasStrictFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun p => rfl)
  have h2 : HasStrictFDerivAt (fun p : E × E => exp (-R p.1)) (-(R.comp fs)) (0, w₀) :=
    ((show HasStrictFDerivAt exp (1 : A →L[ℝ] A) (-R.comp fs ((0 : E), w₀)) by
      simpa [fs] using he).comp ((0 : E), w₀) (R.comp fs).hasStrictFDerivAt.neg).congr_fderiv
      (ContinuousLinearMap.ext fun p => rfl)
  refine (Lc.hasStrictFDerivAt.comp _ ((h1.mul'
    (R.comp (ContinuousLinearMap.snd ℝ E E)).hasStrictFDerivAt).mul' h2)).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun p => ?_
  refine Eq.trans ?_ (hLR _)
  simp [fs, repDeriv_structureForm hφ, R]
  abel

end Goldman.CompactErgodicity
