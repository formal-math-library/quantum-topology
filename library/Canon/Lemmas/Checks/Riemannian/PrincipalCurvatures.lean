/-
The sectional curvature of a surface in space as the product of its principal curvatures.
-/
import Canon.Lemmas.Checks.Riemannian.GaussEquation
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.LHopital

/-!
# Gauss's Theorema Egregium

Milne, in his introduction to Shimura varieties (page 9), introduces the sectional curvature of a
surface in three-dimensional space as the product of its principal curvatures: the greatest and
the least signed curvature of the curves in which the planes through the normal at a point cut the
surface, where the curvature of a plane curve is the inverse of the radius of the circle that best
approximates it.  The definition `Riemannian.sectionalCurvature` uses the metric of the surface
alone.  This file shows that both give the same number.

The surface is the image of a smooth immersion `s` of an open set of a plane.

## Main statements

* `Checks.isNormalCurvature_iff`: the curvatures of the normal sections of a hypersurface are the
  quotients of its two fundamental forms.
* `Checks.exists_principal_axes`: principal axes of a symmetric form on a plane with a metric.
* `Checks.exists_isGreatest_isLeast_sectionalCurvature_eq_mul`: Gauss's theorem.
-/

open Asymptotics Filter Module Riemannian Set
open scoped ContDiff RealInnerProductSpace Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Checks

/-- A function that vanishes together with its first derivative is of lower order than the square
exactly when its second derivative vanishes. -/
theorem isLittleO_sq_iff_secondDeriv {f f' : ℝ → ℝ} {m : ℝ}
    (hf : ∀ᶠ t in 𝓝 0, HasDerivAt f (f' t) t) (h0 : f 0 = 0) (h1 : f' 0 = 0)
    (h2 : HasDerivAt f' m 0) : f =o[𝓝 0] (fun t : ℝ => t ^ 2) ↔ m = 0 := by
  have ht : Tendsto (fun t => f t / t ^ 2) (𝓝[≠] 0) (𝓝 (m / 2)) := by
    refine HasDerivAt.lhopital_zero_nhdsNE (f' := f') (g' := fun t => 2 * t)
      (hf.filter_mono nhdsWithin_le_nhds)
      (Eventually.of_forall fun t => by simpa using hasDerivAt_pow 2 t) ?_ ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht using mul_ne_zero two_ne_zero ht
    · have := hf.self_of_nhds.continuousAt.tendsto
      rw [h0] at this
      exact this.mono_left nhdsWithin_le_nhds
    · have : Tendsto (fun t : ℝ => t ^ 2) (𝓝 0) (𝓝 (0 ^ 2)) := (continuous_pow 2).tendsto 0
      rw [zero_pow two_ne_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · have h3 := (hasDerivAt_iff_tendsto_slope.1 h2).div_const 2
      refine h3.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [slope_def_field, h1]
      field_simp
      ring
  constructor
  · intro h
    have h3 : Tendsto (fun t => f t / t ^ 2) (𝓝[≠] 0) (𝓝 0) :=
      (h.tendsto_div_nhds_zero).mono_left nhdsWithin_le_nhds
    linarith [tendsto_nhds_unique ht h3]
  · rintro rfl
    rw [zero_div] at ht
    rw [← nhdsNE_sup_pure]
    refine IsLittleO.sup ((isLittleO_iff_tendsto' ?_).2 ht) (isLittleO_pure.2 h0)
    filter_upwards [self_mem_nhdsWithin] with t ht h
    exact absurd (pow_eq_zero_iff two_ne_zero |>.1 h) ht

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {s : E → F} {U : Set E} {y : E} {N : F} {k : ℝ}

/-- The number `k` is the signed curvature at `s y` of a curve in which a plane through the
normal `N` cuts the hypersurface `s`. The circle of radius `1 / |k|` through `s y`, with centre on
the normal, on the side of `N` if `k` is positive and on the other side if `k` is negative, is the
one that best approximates the curve: the points `x` of the curve satisfy the equation
`k ‖x - s y‖² = 2 ⟪N, x - s y⟫` of this circle up to terms of order greater than two. For `k = 0`
the circle is the tangent line. -/
def IsNormalCurvature (s : E → F) (y : E) (N : F) (k : ℝ) : Prop :=
  ∃ c : ℝ → E, ContDiffAt ℝ 2 c 0 ∧ c 0 = y ∧ deriv c 0 ≠ 0 ∧
    (∃ t : F, ∀ᶠ τ in 𝓝 0, s (c τ) - s y ∈ Submodule.span ℝ {N, t}) ∧
    (fun τ => k * ‖s (c τ) - s y‖ ^ 2 - 2 * ⟪N, s (c τ) - s y⟫) =o[𝓝 0] fun τ : ℝ => τ ^ 2

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- The signed curvature of a curve on a hypersurface depends only on its tangent. -/
theorem isLittleO_sq_iff_secondForm (hs : ContDiffAt ℝ 2 s y) (hN : ∀ x, ⟪N, fderiv ℝ s y x⟫ = 0)
    {c : ℝ → E} (hc : ContDiffAt ℝ 2 c 0) (h0 : c 0 = y) :
    ((fun τ => k * ‖s (c τ) - s y‖ ^ 2 - 2 * ⟪N, s (c τ) - s y⟫) =o[𝓝 0] fun τ : ℝ => τ ^ 2) ↔
      k * ‖fderiv ℝ s y (deriv c 0)‖ ^ 2 =
        ⟪N, fderiv ℝ (fderiv ℝ s) y (deriv c 0) (deriv c 0)⟫ := by
  subst h0
  set A := fderiv ℝ s (c 0)
  set B := fderiv ℝ (fderiv ℝ s) (c 0)
  have hX : ∀ᶠ τ in 𝓝 0,
      HasDerivAt (fun τ => s (c τ) - s (c 0)) (fderiv ℝ s (c τ) (deriv c τ)) τ := by
    filter_upwards [hc.continuousAt.eventually (hs.eventually (by simp)), hc.eventually (by simp)]
      with τ h1 h2
    exact ((h1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt τ
      (h2.differentiableAt (by simp)).hasDerivAt).sub_const _
  have hc1 : HasDerivAt c (deriv c 0) 0 := (hc.differentiableAt (by simp)).hasDerivAt
  have hc2 : HasDerivAt (deriv c) (deriv (deriv c) 0) 0 := by
    refine DifferentiableAt.hasDerivAt ?_
    have h : deriv c = fun t => fderiv ℝ c t 1 := funext fun t => fderiv_apply_one_eq_deriv.symm
    rw [h]
    exact ((hc.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).clm_apply
      (differentiableAt_const 1)
  have hB : HasFDerivAt (fderiv ℝ s) B (c 0) :=
    ((hs.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have hX2 : HasDerivAt (fun τ => fderiv ℝ s (c τ) (deriv c τ))
      (B (deriv c 0) (deriv c 0) + A (deriv (deriv c) 0)) 0 :=
    (hB.comp_hasDerivAt 0 hc1).clm_apply hc2
  have hf : ∀ᶠ τ in 𝓝 0,
      HasDerivAt (fun τ => k * ‖s (c τ) - s (c 0)‖ ^ 2 - 2 * ⟪N, s (c τ) - s (c 0)⟫)
        (k * (2 * ⟪s (c τ) - s (c 0), fderiv ℝ s (c τ) (deriv c τ)⟫) -
          2 * ⟪N, fderiv ℝ s (c τ) (deriv c τ)⟫) τ := hX.mono fun τ h =>
    ((h.norm_sq.const_mul k).sub (((hasDerivAt_const τ N).inner ℝ h).const_mul 2)).congr_deriv
      (by simp)
  have hf' := (((hX.self_of_nhds.inner ℝ hX2).const_mul 2).const_mul k).sub
    (((hasDerivAt_const 0 N).inner ℝ hX2).const_mul 2)
  rw [isLittleO_sq_iff_secondDeriv hf (by simp) (by simp [A, hN]) hf']
  simp only [sub_self, inner_zero_left, zero_add, add_zero, inner_add_right, hN,
    real_inner_self_eq_norm_sq]
  constructor <;> intro h <;> linarith

/-- The tangent vectors of a hypersurface and its normal span the ambient space. -/
theorem exists_equiv_tangent_add_normal {A : E →L[ℝ] F} (hi : Function.Injective A)
    (hdim : finrank ℝ F = finrank ℝ E + 1) (hN : ∀ x, ⟪N, A x⟫ = 0) (hN0 : N ≠ 0) :
    ∃ Φ : (E × ℝ) ≃L[ℝ] F, ∀ z, Φ z = A z.1 + z.2 • N := by
  let Φ₀ : E × ℝ →ₗ[ℝ] F := A.toLinearMap.coprod (LinearMap.toSpanSingleton ℝ F N)
  have hΦ₀ : Function.Injective Φ₀ := by
    refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
    have hz' : A z.1 + z.2 • N = 0 := by simpa [Φ₀] using hz
    have h2 : z.2 = 0 := by
      have := congrArg (fun x => ⟪N, x⟫) hz'
      simp only [inner_add_right, hN, inner_smul_right, inner_zero_right, zero_add] at this
      exact (mul_eq_zero.1 this).resolve_right (inner_self_ne_zero.2 hN0)
    rw [h2, zero_smul, add_zero] at hz'
    exact Prod.ext (hi (by simpa using hz')) h2
  have hfin : finrank ℝ (E × ℝ) = finrank ℝ F := by simp [hdim]
  refine ⟨(LinearMap.linearEquivOfInjective Φ₀ hΦ₀ hfin).toContinuousLinearEquiv, fun z => ?_⟩
  refine (LinearMap.linearEquivOfInjective_apply hΦ₀ hfin z).trans ?_
  simp [Φ₀]

/-- **The normal curvatures are the quotients of the second fundamental form by the first.** -/
theorem isNormalCurvature_iff (hs : ContDiffAt ℝ 2 s y) (hi : Function.Injective (fderiv ℝ s y))
    (hdim : finrank ℝ F = finrank ℝ E + 1) (hN : ∀ x, ⟪N, fderiv ℝ s y x⟫ = 0) (hN0 : N ≠ 0) :
    IsNormalCurvature s y N k ↔
      ∃ u ≠ 0, k * ‖fderiv ℝ s y u‖ ^ 2 = ⟪N, fderiv ℝ (fderiv ℝ s) y u u⟫ := by
  constructor
  · rintro ⟨c, hc, h0, h1, -, h2⟩
    exact ⟨_, h1, (isLittleO_sq_iff_secondForm hs hN hc h0).1 h2⟩
  rintro ⟨u, hu, hk⟩
  set A := fderiv ℝ s y with hA
  obtain ⟨Φ, hΦ⟩ := exists_equiv_tangent_add_normal hi hdim hN hN0
  -- the tangential coordinate of the hypersurface
  let L : F →L[ℝ] E := (ContinuousLinearMap.fst ℝ E ℝ).comp (Φ.symm : F →L[ℝ] E × ℝ)
  have hL : ∀ x t, L (A x + t • N) = x := fun x t => by
    have : Φ.symm (A x + t • N) = (x, t) := by rw [Φ.symm_apply_eq, hΦ]
    simp [L, this]
  have hL' : ∀ x, ∃ t : ℝ, x = A (L x) + t • N := fun x =>
    ⟨(Φ.symm x).2, by simpa [L] using (hΦ (Φ.symm x)).symm.trans (Φ.apply_symm_apply x) |>.symm⟩
  let Ψ : E → E := fun z => L (s z - s y)
  have hΨ : ContDiffAt ℝ 2 Ψ y := L.contDiff.contDiffAt.comp y (hs.sub contDiffAt_const)
  have hΨ' : HasStrictFDerivAt Ψ (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) y := by
    have h := L.hasStrictFDerivAt.comp y ((hs.hasStrictFDerivAt (by simp)).sub_const (s y))
    refine h.congr_fderiv (ContinuousLinearMap.ext fun x => ?_)
    simpa using hL x 0
  have h0 : Ψ y = 0 := by simp [Ψ]
  let θ := hΨ'.localInverse
  have hθ : ContDiffAt ℝ 2 θ 0 := h0 ▸ hΨ.to_localInverse hΨ'.hasFDerivAt (by simp)
  have hθ0 : θ 0 = y := h0 ▸ hΨ'.localInverse_apply_image
  have hr : ∀ᶠ z in 𝓝 0, Ψ (θ z) = z := h0 ▸ hΨ'.eventually_right_inverse
  let c : ℝ → E := fun τ => θ (τ • u)
  have hl : HasDerivAt (fun τ : ℝ => τ • u) u 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const u
  have hl0 : Tendsto (fun τ : ℝ => τ • u) (𝓝 0) (𝓝 0) := by
    simpa using hl.continuousAt.tendsto
  have hc : ContDiffAt ℝ 2 c 0 := ContDiffAt.comp (0 : ℝ) (g := θ) (f := fun τ : ℝ => τ • u)
    (by rwa [zero_smul]) (contDiff_id.smul contDiff_const).contDiffAt
  have hc0 : c 0 = y := by simp [c, hθ0]
  have hc1 : deriv c 0 = u := by
    have h1 := (hc.differentiableAt (by simp)).hasDerivAt
    have h2 := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (hc0.symm ▸ hΨ'.hasFDerivAt) h1
    have h3 := h2.unique (hl.congr_of_eventuallyEq (hl0.eventually hr))
    simpa using h3
  refine ⟨c, hc, hc0, hc1 ▸ hu, ⟨A u, ?_⟩, (isLittleO_sq_iff_secondForm hs hN hc hc0).2 ?_⟩
  · filter_upwards [hl0.eventually hr] with τ hτ
    obtain ⟨t, ht⟩ := hL' (s (c τ) - s y)
    refine Submodule.mem_span_pair.2 ⟨t, τ, ?_⟩
    have hτ' : L (s (c τ) - s y) = τ • u := hτ
    rw [ht, hτ', map_smul, add_comm]
  · rw [hc1, hk]

omit [FiniteDimensional ℝ E] in
/-- **Principal axes on a plane.** A symmetric form `Q` on a plane with a metric `h` is diagonal
in suitable orthogonal axes, and its values there are the greatest and the least ones. -/
theorem exists_principal_axes (hE : finrank ℝ E = 2) (h Q : E →L[ℝ] E →L[ℝ] ℝ)
    (hs : ∀ u v, h u v = h v u) (hp : ∀ u ≠ 0, 0 < h u u) (Qs : ∀ u v, Q u v = Q v u) :
    ∃ e₁ ≠ 0, ∃ e₂ ≠ 0, ∃ k₁ k₂ : ℝ, h e₁ e₂ = 0 ∧ Q e₁ e₂ = 0 ∧ k₁ * h e₁ e₁ = Q e₁ e₁ ∧
      k₂ * h e₂ e₂ = Q e₂ e₂ ∧ k₂ ≤ k₁ ∧ ∀ u, ∃ a b : ℝ, u = a • e₁ + b • e₂ := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (by omega)
  have : Nontrivial E := nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨e₁, he₁, hmax⟩ := (isCompact_sphere (0 : E) 1).exists_isMaxOn
    (NormedSpace.sphere_nonempty.2 zero_le_one) (f := fun u => Q u u / h u u)
    (by
      refine ContinuousOn.div (by fun_prop) (by fun_prop) fun u hu => (hp u ?_).ne'
      rintro rfl
      simp at hu)
  have h1 : e₁ ≠ 0 := by
    rintro rfl
    simp at he₁
  have hmax' : ∀ u, Q u u ≤ Q e₁ e₁ / h e₁ e₁ * h u u := fun u => by
    rcases eq_or_ne u 0 with rfl | hu
    · simp
    have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
    have hm : Q (‖u‖⁻¹ • u) (‖u‖⁻¹ • u) / h (‖u‖⁻¹ • u) (‖u‖⁻¹ • u) ≤ Q e₁ e₁ / h e₁ e₁ :=
      hmax (show ‖u‖⁻¹ • u ∈ Metric.sphere (0 : E) 1 by simp [norm_smul, hn])
    simp only [map_smul, smul_apply, smul_eq_mul] at hm
    rw [← div_le_iff₀ (hp u hu)]
    refine le_trans (le_of_eq ?_) hm
    rw [mul_div_mul_left _ _ (inv_ne_zero hn), mul_div_mul_left _ _ (inv_ne_zero hn)]
  have hk : (h e₁).toLinearMap.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp [hE])
  obtain ⟨e₂, he₂, h2⟩ := (Submodule.ne_bot_iff _).1 hk
  have h12 : h e₁ e₂ = 0 := he₂
  have hk₁ : Q e₁ e₁ / h e₁ e₁ * h e₁ e₁ = Q e₁ e₁ := div_mul_cancel₀ _ (hp e₁ h1).ne'
  have hk₂ : Q e₂ e₂ / h e₂ e₂ * h e₂ e₂ = Q e₂ e₂ := div_mul_cancel₀ _ (hp e₂ h2).ne'
  have hC := hmax' e₂
  refine ⟨e₁, h1, e₂, h2, _, _, h12, ?_, hk₁, hk₂, (div_le_iff₀ (hp e₂ h2)).2 hC, fun u => ?_⟩
  · set C := Q e₁ e₁ / h e₁ e₁ * h e₂ e₂ - Q e₂ e₂ with hCdef
    have hC0 : 0 ≤ C := sub_nonneg.2 hC
    obtain ⟨t, ht⟩ : ∃ t, Q e₁ e₂ = t * (C + 1) := ⟨Q e₁ e₂ / (C + 1), by field_simp⟩
    have h3 := hmax' (e₁ + t • e₂)
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hs e₂ e₁, h12,
      Qs e₂ e₁, ht] at h3
    have h4 : t ^ 2 * (C + 2) ≤ 0 := by
      linear_combination h3 + hk₁ + t ^ 2 * hCdef
    have h5 : t ^ 2 = 0 := by nlinarith [sq_nonneg t]
    rw [ht, pow_eq_zero_iff two_ne_zero |>.1 h5, zero_mul]
  · have hli : LinearIndependent ℝ ![e₁, e₂] := LinearIndependent.pair_iff.2 fun a b hab => by
      have h3 := congrArg (h e₁) hab
      simp only [map_add, map_smul, smul_eq_mul, h12, mul_zero, add_zero, map_zero] at h3
      have ha := (mul_eq_zero.1 h3).resolve_right (hp e₁ h1).ne'
      rw [ha, zero_smul, zero_add] at hab
      exact ⟨ha, (smul_eq_zero.1 hab).resolve_right h2⟩
    have hu : u ∈ Submodule.span ℝ (range ![e₁, e₂]) :=
      hli.span_eq_top_of_card_eq_finrank (by simp [hE]) ▸ Submodule.mem_top
    rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, union_empty] at hu
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 hu
    exact ⟨a, b, hab.symm⟩

omit [FiniteDimensional ℝ F] in
/-- The standard metric of a Euclidean space. -/
theorem isMetricOn_innerSL : IsMetricOn (fun _ : F => innerSL ℝ) univ where
  isOpen := isOpen_univ
  contDiffOn := contDiffOn_const
  symm _ u v := real_inner_comm v u
  pos _ _ _ hu := real_inner_self_pos.2 hu

/-- **Gauss's Theorema Egregium.** The sectional curvature of a surface in three-dimensional
space, computed from the metric that the space induces on it, is the product of the principal
curvatures of the surface, the greatest and the least curvature of its normal sections. -/
theorem exists_isGreatest_isLeast_sectionalCurvature_eq_mul (hE : finrank ℝ E = 2)
    (hF : finrank ℝ F = 3) (hU : IsOpen U) (hs : ContDiffOn ℝ ∞ s U)
    (hi : ∀ z ∈ U, Function.Injective (fderiv ℝ s z)) (hy : y ∈ U) (hN1 : ‖N‖ = 1)
    (hN : ∀ x, ⟪N, fderiv ℝ s y x⟫ = 0) :
    ∃ k₁ k₂ : ℝ, IsGreatest {k | IsNormalCurvature s y N k} k₁ ∧
      IsLeast {k | IsNormalCurvature s y N k} k₂ ∧
      ∀ u v : E, LinearIndependent ℝ ![u, v] →
        sectionalCurvature (inducedMetric (fun _ => innerSL ℝ) s) y u v = k₁ * k₂ := by
  have hs2 : ContDiffAt ℝ 2 s y := (hs.contDiffAt (hU.mem_nhds hy)).of_le
    (WithTop.coe_le_coe.2 le_top)
  have hN0 : N ≠ 0 := norm_ne_zero_iff.1 (by simp [hN1])
  set g : F → F →L[ℝ] F →L[ℝ] ℝ := fun _ => innerSL ℝ with hgdef
  have hg : IsMetricOn g univ := isMetricOn_innerSL
  have hm := isMetricOn_inducedMetric hg hU hs (mapsTo_univ s U) hi
  let Q : E →L[ℝ] E →L[ℝ] ℝ := (ContinuousLinearMap.compL ℝ E F ℝ (innerSL ℝ N)).comp
    (fderiv ℝ (fderiv ℝ s) y)
  have hQ : ∀ u v, Q u v = ⟪N, fderiv ℝ (fderiv ℝ s) y u v⟫ := fun u v => rfl
  obtain ⟨e₁, h1, e₂, h2, k₁, k₂, h12, q12, hk₁, hk₂, hle, hspan⟩ := exists_principal_axes hE
    (inducedMetric g s y) Q (hm.symm y) (hm.pos y hy) fun u v => by
      rw [hQ, hQ, (hs2.isSymmSndFDerivAt (by simp)).eq u v]
  have hh : ∀ u, inducedMetric g s y u u = ‖fderiv ℝ s y u‖ ^ 2 := fun u =>
    real_inner_self_eq_norm_sq _
  have hiff : ∀ k, IsNormalCurvature s y N k ↔ ∃ u ≠ 0, k * inducedMetric g s y u u = Q u u :=
    fun k => by
      simp only [isNormalCurvature_iff hs2 (hi y hy) (hF.trans (by rw [hE])) hN hN0, hh, hQ]
  set h := inducedMetric g s y with hhdef
  have h21 : h e₂ e₁ = 0 := (hm.symm y _ _).trans h12
  have q21 : Q e₂ e₁ = 0 := by
    rw [hQ, (hs2.isSymmSndFDerivAt (by simp)).eq e₂ e₁, ← hQ, q12]
  have hH₁ : 0 < h e₁ e₁ := hm.pos y hy e₁ h1
  have hH₂ : 0 < h e₂ e₂ := hm.pos y hy e₂ h2
  have hexp : ∀ a b c d : ℝ,
      h (a • e₁ + b • e₂) (c • e₁ + d • e₂) = a * c * h e₁ e₁ + b * d * h e₂ e₂ ∧
      Q (a • e₁ + b • e₂) (c • e₁ + d • e₂) =
        a * c * (k₁ * h e₁ e₁) + b * d * (k₂ * h e₂ e₂) := fun a b c d => by
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, h12, h21, q12, q21, hk₁,
      hk₂]
    constructor <;> ring
  refine ⟨k₁, k₂, ⟨(hiff _).2 ⟨e₁, h1, hk₁⟩, fun k hk => ?_⟩, ⟨(hiff _).2 ⟨e₂, h2, hk₂⟩,
    fun k hk => ?_⟩, fun u v huv => ?_⟩
  · obtain ⟨u, hu, hku⟩ := (hiff k).1 hk
    refine le_of_mul_le_mul_right ?_ (hm.pos y hy u hu)
    rw [← hhdef, hku]
    obtain ⟨a, b, rfl⟩ := hspan u
    rw [(hexp a b a b).1, (hexp a b a b).2]
    nlinarith [mul_nonneg (mul_self_nonneg b) hH₂.le]
  · obtain ⟨u, hu, hku⟩ := (hiff k).1 hk
    refine le_of_mul_le_mul_right ?_ (hm.pos y hy u hu)
    rw [← hhdef, hku]
    obtain ⟨a, b, rfl⟩ := hspan u
    rw [(hexp a b a b).1, (hexp a b a b).2]
    nlinarith [mul_nonneg (mul_self_nonneg a) hH₁.le]
  · have hgram := gram_pos _ (hm.symm y) (hm.pos y hy) huv
    have hflat : ∀ u v, sectionalCurvature g (s y) u v = 0 := fun u v => by
      simp [hgdef, sectionalCurvature, curvature, christoffel, christoffelLower]
    have hNN : g (s y) N N = 1 := (real_inner_self_eq_norm_sq N).trans (by simp [hN1])
    have hII : ∀ u v, secondForm g s y u v = Q u v • N := fun u v => by
      obtain ⟨Φ, hΦ⟩ := exists_equiv_tangent_add_normal (hi y hy) (hF.trans (by rw [hE])) hN hN0
      have hperp := apply_secondForm_fderiv hg hm hy (mem_univ _) hs2 u v
      have hx : ⟪N, secondForm g s y u v⟫ = Q u v := by
        rw [secondForm, inner_sub_right, inner_add_right, hN, hQ]
        simp [hgdef, christoffel, christoffelLower]
      obtain ⟨⟨w, t⟩, hwt⟩ := Φ.surjective (secondForm g s y u v)
      rw [hΦ] at hwt
      have hw : ⟪fderiv ℝ s y w + t • N, fderiv ℝ s y w⟫ = 0 := hwt ▸ hperp w
      rw [inner_add_left, real_inner_smul_left, hN, mul_zero, add_zero, inner_self_eq_zero] at hw
      rw [← hwt, hw, zero_add, real_inner_smul_right, real_inner_self_eq_norm_sq, hN1, one_pow,
        mul_one] at hx
      rw [← hwt, hw, zero_add, hx]
    rw [sectionalCurvature_inducedMetric hg hm hy (mapsTo_univ s U) hs, hflat, zero_add,
      div_eq_iff hgram.ne', hII, hII, hII, ← hhdef]
    obtain ⟨a, b, rfl⟩ := hspan u
    obtain ⟨c, d, rfl⟩ := hspan v
    simp only [hexp, map_smul, smul_apply, smul_eq_mul, hNN]
    ring

end Checks
