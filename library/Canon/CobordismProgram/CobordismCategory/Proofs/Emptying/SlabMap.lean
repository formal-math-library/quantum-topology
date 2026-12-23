import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The map which makes a slab of a manifold a product

In a Euclidean space `E` let `Y` be a subspace, `τ` a unit vector in it and `y₀ ∈ Y` orthogonal
to `τ`.  With `t = ⟪τ, e⟫` the slab map sends `e` to the point whose component in `Y` orthogonal
to `τ` is moved towards `y₀` by the factor `q(t)²` and whose component along `τ` is `σ(t)`.
Pulling a manifold back along it makes it invariant under translation in `Y` where `q = 0` and
`σ` is constant, when its projection to `Y` is regular there.  The twist `v ↦ v + q'² ‖Δ‖² v_t τ`,
projected orthogonally, is then a bundle isomorphism of the tangent spaces.

## Main definitions

* `CobordismProgram.Emptying.slabMap`, `slabDeriv`, `slabTwist`.
* `CobordismProgram.Emptying.shrinkProfile`, `flatProfile`: the functions `q` and `σ`.

## Main results

* `CobordismProgram.Emptying.eq_zero_of_orthogonal_slabTwist`: injectivity of the bundle map.
* `CobordismProgram.Emptying.range_slabDeriv_sup_eq_top`: transversality.
-/

open scoped ContDiff InnerProductSpace
open Set

noncomputable section

namespace CobordismProgram.Emptying

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (Y : Submodule ℝ E) (τ y₀ : E)

/-- The part in `Y` orthogonal to `τ` of the difference of `e` and `y₀`. -/
def offset (e : E) : E := Y.starProjection e - ⟪τ, e⟫_ℝ • τ - y₀

/-- The slab map of the factor `q` and the new height `σ`, functions of the height. -/
def slabMap (q σ : ℝ → ℝ) (e : E) : E :=
  e + (q ⟪τ, e⟫_ℝ ^ 2 - 1) • offset Y τ y₀ e + (σ ⟪τ, e⟫_ℝ - ⟪τ, e⟫_ℝ) • τ

/-- The derivative of the slab map where the factor is `q` with slope `q'`, the slope of the height
is `σ'` and the offset is `Δ`. -/
def slabDeriv (q q' σ' : ℝ) (Δ : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E + (q ^ 2 - 1) • (Y.starProjection - (innerSL ℝ τ).smulRight τ) +
    (innerSL ℝ τ).smulRight ((2 * q * q') • Δ) + (innerSL ℝ τ).smulRight ((σ' - 1) • τ)

/-- The twist of the bundle map. -/
def slabTwist (q' : ℝ) (Δ : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E + (innerSL ℝ τ).smulRight ((q' ^ 2 * ‖Δ‖ ^ 2) • τ)

variable {Y τ y₀} {q q' σ' : ℝ} {Δ v : E}

/-- The derivative of the slab map, evaluated. -/
theorem slabDeriv_apply : slabDeriv Y τ q q' σ' Δ v =
    v + (q ^ 2 - 1) • (Y.starProjection v - ⟪τ, v⟫_ℝ • τ) +
      ⟪τ, v⟫_ℝ • (2 * q * q') • Δ + ⟪τ, v⟫_ℝ • (σ' - 1) • τ := by
  simp [slabDeriv]

omit [FiniteDimensional ℝ E] in
/-- The twist of the slab, evaluated. -/
theorem slabTwist_apply : slabTwist τ q' Δ v = v + ⟪τ, v⟫_ℝ • (q' ^ 2 * ‖Δ‖ ^ 2) • τ := by
  simp [slabTwist]

/-- The inner product of the derivative with the twist, a sum of squares up to the slope of the
height. -/
theorem inner_slabDeriv_slabTwist (hτ : τ ∈ Y) (hτ₁ : ‖τ‖ = 1) (hΔ : Δ ∈ Y)
    (hτΔ : ⟪τ, Δ⟫_ℝ = 0) :
    ⟪slabDeriv Y τ q q' σ' Δ v, slabTwist τ q' Δ v⟫_ℝ =
      ‖q • (Y.starProjection v - ⟪τ, v⟫_ℝ • τ) + (q' * ⟪τ, v⟫_ℝ) • Δ‖ ^ 2 +
        (σ' * (1 + q' ^ 2 * ‖Δ‖ ^ 2) - q' ^ 2 * ‖Δ‖ ^ 2) * ⟪τ, v⟫_ℝ ^ 2 +
          ‖v - Y.starProjection v‖ ^ 2 := by
  set c := ⟪τ, v⟫_ℝ with hc
  set p := Y.starProjection v with hp
  have hpY : p ∈ Y := Y.starProjection_apply_mem v
  have hw : v - p ∈ Yᗮ := Y.sub_starProjection_mem_orthogonal v
  have h₁ : ⟪τ, v - p⟫_ℝ = 0 := Submodule.inner_right_of_mem_orthogonal hτ hw
  have h₂ : ⟪Δ, v - p⟫_ℝ = 0 := Submodule.inner_right_of_mem_orthogonal hΔ hw
  have h₃ : ⟪p, v - p⟫_ℝ = 0 := Submodule.inner_right_of_mem_orthogonal hpY hw
  rw [inner_sub_right, ← hc] at h₁
  rw [inner_sub_right] at h₂ h₃
  have hττ : ⟪τ, τ⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hτ₁, one_pow]
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    slabDeriv_apply, slabTwist_apply]
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, smul_smul, ← hp, ← hc, hττ, hτΔ]
  have e₁ : ⟪τ, p⟫_ℝ = c := by linarith
  have e₂ : ⟪p, τ⟫_ℝ = c := by rw [real_inner_comm]; exact e₁
  have e₃ : ⟪v, τ⟫_ℝ = c := by rw [real_inner_comm, hc]
  have e₄ : ⟪Δ, τ⟫_ℝ = 0 := by rw [real_inner_comm, hτΔ]
  have e₅ : ⟪v, p⟫_ℝ = ⟪p, p⟫_ℝ := by rw [real_inner_comm]; linarith
  have e₆ : ⟪p, v⟫_ℝ = ⟪p, p⟫_ℝ := by linarith
  have e₈ : ⟪p, Δ⟫_ℝ = ⟪Δ, p⟫_ℝ := real_inner_comm _ _
  have e₉ : ⟪Δ, v⟫_ℝ = ⟪Δ, p⟫_ℝ := by linarith
  simp only [e₁, e₂, e₃, e₄, e₅, e₆, e₈, e₉, real_inner_self_eq_norm_sq Δ]
  ring

/-- The kernel of the bundle map: a vector whose image under the derivative is tangent and whose
twist is orthogonal to the tangent space vanishes. -/
theorem eq_zero_of_orthogonal_slabTwist (hτ : τ ∈ Y) (hτ₁ : ‖τ‖ = 1) (hΔ : Δ ∈ Y)
    (hτΔ : ⟪τ, Δ⟫_ℝ = 0) (hσ : q' = 0 ∧ 0 ≤ σ' ∨ σ' = 1) (hσq : q ≠ 0 → 0 < σ')
    {T : Submodule ℝ E} (hT : q = 0 → Y ≤ T.map Y.starProjection.toLinearMap)
    (hv : slabDeriv Y τ q q' σ' Δ v ∈ T) (hort : slabTwist τ q' Δ v ∈ Tᗮ) : v = 0 := by
  have h := inner_slabDeriv_slabTwist (v := v) (q := q) (q' := q') (σ' := σ') hτ hτ₁ hΔ hτΔ
  rw [Submodule.inner_right_of_mem_orthogonal hv hort] at h
  set c := ⟪τ, v⟫_ℝ with hc
  set a := Y.starProjection v - c • τ with ha
  have h₀ : 0 ≤ σ' * (1 + q' ^ 2 * ‖Δ‖ ^ 2) - q' ^ 2 * ‖Δ‖ ^ 2 := by
    rcases hσ with ⟨h₁, h₂⟩ | h₁
    · simp [h₁, h₂]
    · simp [h₁]
  have hs := sq_nonneg ‖q • a + (q' * c) • Δ‖
  have hw₂ := sq_nonneg ‖v - Y.starProjection v‖
  have hc₂ := mul_nonneg h₀ (sq_nonneg c)
  have hw : v - Y.starProjection v = 0 :=
    norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))
  by_cases hq : q = 0
  · have hLY : slabTwist τ q' Δ v ∈ Y := by
      rw [slabTwist_apply, sub_eq_zero.1 hw]
      exact Y.add_mem (Y.starProjection_apply_mem v) (Y.smul_mem _ (Y.smul_mem _ hτ))
    have hL : slabTwist τ q' Δ v = 0 := by
      obtain ⟨u, hu, huL⟩ := hT hq hLY
      refine (inner_self_eq_zero (𝕜 := ℝ)).1 ?_
      suffices h : ⟪Y.starProjection u, slabTwist τ q' Δ v⟫_ℝ = 0 by
        rwa [show Y.starProjection u = slabTwist τ q' Δ v from huL] at h
      rw [Submodule.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.2 hLY]
      exact Submodule.inner_right_of_mem_orthogonal hu hort
    rw [slabTwist_apply, ← hc, smul_smul] at hL
    have hct : ⟪τ, v + (c * (q' ^ 2 * ‖Δ‖ ^ 2)) • τ⟫_ℝ = 0 := by rw [hL, inner_zero_right]
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hτ₁, ← hc] at hct
    have hc₀ : c = 0 := by
      by_contra hne
      have hm : c * (1 + q' ^ 2 * ‖Δ‖ ^ 2) = 0 := by linarith
      have := (mul_eq_zero.1 hm).resolve_left hne
      nlinarith [mul_nonneg (sq_nonneg q') (sq_nonneg ‖Δ‖)]
    simpa [hc₀] using hL
  · have hcoef : 0 < σ' * (1 + q' ^ 2 * ‖Δ‖ ^ 2) - q' ^ 2 * ‖Δ‖ ^ 2 := by
      rcases hσ with ⟨h₁, -⟩ | h₁
      · simpa [h₁] using hσq hq
      · simp [h₁]
    have hc₀ : c = 0 := by
      by_contra hne
      have := mul_pos hcoef (show 0 < c ^ 2 by positivity)
      linarith
    have ha₀ : q • a + (q' * c) • Δ = 0 :=
      norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))
    simp only [hc₀, mul_zero, zero_smul, add_zero, smul_eq_zero, hq, false_or] at ha₀
    simp only [ha, hc₀, zero_smul, sub_zero] at ha₀
    rw [ha₀, sub_zero] at hw
    exact hw

/-- The slab map is transverse to tangent spaces which map onto `Y` where the factor vanishes. -/
theorem range_slabDeriv_sup_eq_top (hτ : τ ∈ Y) (hτ₁ : ‖τ‖ = 1)
    (hτΔ : ⟪τ, Δ⟫_ℝ = 0) (hσq : q ≠ 0 → 0 < σ')
    {T : Submodule ℝ E} (hT : q = 0 → Y ≤ T.map Y.starProjection.toLinearMap) :
    (slabDeriv Y τ q q' σ' Δ).range ⊔ T = ⊤ := by
  by_cases hq : q = 0
  · refine eq_top_iff.2 fun x _ ↦ ?_
    obtain ⟨u, hu, hux⟩ := hT hq (Y.starProjection_apply_mem x)
    change Y.starProjection u = Y.starProjection x at hux
    have hw : x - u ∈ Yᗮ := by
      have h := Y.sub_starProjection_mem_orthogonal (x - u)
      rwa [map_sub, hux, sub_self, sub_zero] at h
    have hwD : x - u ∈ (slabDeriv Y τ q q' σ' Δ).range := by
      refine ⟨x - u, ?_⟩
      change slabDeriv Y τ q q' σ' Δ (x - u) = x - u
      simp [slabDeriv_apply, Submodule.inner_right_of_mem_orthogonal hτ hw,
        (Submodule.starProjection_apply_eq_zero_iff _).2 hw]
    exact Submodule.mem_sup.2 ⟨_, hwD, u, hu, sub_add_cancel x u⟩
  · have hinj : Function.Injective (slabDeriv Y τ q q' σ' Δ) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
      rw [slabDeriv_apply] at hv
      have hττ : ⟪τ, τ⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hτ₁, one_pow]
      have hpτ : ⟪τ, Y.starProjection v⟫_ℝ = ⟪τ, v⟫_ℝ := by
        rw [← Submodule.inner_starProjection_left_eq_right,
          Submodule.starProjection_eq_self_iff.2 hτ]
      have hc : ⟪τ, v⟫_ℝ = 0 := by
        have h := congrArg (⟪τ, ·⟫_ℝ) hv
        simp only [inner_add_right, inner_sub_right, real_inner_smul_right, hpτ, hττ, hτΔ,
          inner_zero_right] at h
        have : ⟪τ, v⟫_ℝ * σ' = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_right (hσq hq).ne'
      simp only [hc, zero_smul, sub_zero, add_zero] at hv
      have hP := congrArg Y.starProjection hv
      rw [map_add, map_smul, Submodule.starProjection_eq_self_iff.2
        (Y.starProjection_apply_mem v), map_zero] at hP
      have hq2 : q ^ 2 • Y.starProjection v = 0 := by
        rw [← hP]; module
      have hp0 := (smul_eq_zero.1 hq2).resolve_left (pow_ne_zero 2 hq)
      simpa [hp0] using hv
    refine eq_top_iff.2 (le_sup_of_le_left fun x _ ↦ ?_)
    exact LinearMap.injective_iff_surjective (f := (slabDeriv Y τ q q' σ' Δ).toLinearMap).1 hinj x

variable (Y τ y₀)

/-- The derivative of the slab map. -/
theorem hasFDerivAt_slabMap {f g : ℝ → ℝ} {e : E} {f' g' : ℝ} (hf : HasDerivAt f f' ⟪τ, e⟫_ℝ)
    (hg : HasDerivAt g g' ⟪τ, e⟫_ℝ) :
    HasFDerivAt (slabMap Y τ y₀ f g) (slabDeriv Y τ (f ⟪τ, e⟫_ℝ) f' g' (offset Y τ y₀ e)) e := by
  have ht : HasFDerivAt (fun e ↦ ⟪τ, e⟫_ℝ) (innerSL ℝ τ) e := (innerSL ℝ τ).hasFDerivAt
  have ho : HasFDerivAt (offset Y τ y₀) (Y.starProjection - (innerSL ℝ τ).smulRight τ) e :=
    ((Y.starProjection.hasFDerivAt).sub (ht.smul_const τ)).sub_const y₀
  have hq : HasFDerivAt (fun e ↦ f ⟪τ, e⟫_ℝ ^ 2 - 1) ((2 * f ⟪τ, e⟫_ℝ * f') • innerSL ℝ τ) e := by
    have h := ((hf.fun_pow 2).sub_const 1).comp_hasFDerivAt e ht
    refine h.congr_fderiv ?_
    ext v
    simp [mul_comm, mul_left_comm]
  have hs : HasFDerivAt (fun e ↦ g ⟪τ, e⟫_ℝ - ⟪τ, e⟫_ℝ) ((g' - 1) • innerSL ℝ τ) e :=
    (hg.sub (hasDerivAt_id' _)).comp_hasFDerivAt e ht
  refine (((hasFDerivAt_id e).add (hq.smul ho)).add (hs.smul_const τ)).congr_fderiv ?_
  ext v
  simp [slabDeriv_apply]
  module

/-- The profile which is `0` within `r` of `a` and `1` beyond `R` from it. -/
def stepAround (a r R t : ℝ) : ℝ :=
  Real.smoothTransition (((t - a) ^ 2 - r ^ 2) / (R ^ 2 - r ^ 2))

/-- The factor of the slab of half-width `δ` around `a`. -/
def shrinkProfile (a δ : ℝ) : ℝ → ℝ := stepAround a (δ / 2) δ

/-- The height of the slab of half-width `δ` around `a`: constant within `δ / 8` of `a`, the
identity beyond `δ / 4`. -/
def flatProfile (a δ t : ℝ) : ℝ := a + (t - a) * stepAround a (δ / 8) (δ / 4) t

/-- The step around a level is smooth. -/
theorem contDiff_stepAround (a r R : ℝ) : ContDiff ℝ ∞ (stepAround a r R) :=
  Real.smoothTransition.contDiff.comp
    ((((contDiff_id.sub contDiff_const).pow 2).sub contDiff_const).div_const _)

/-- The flat profile is smooth. -/
theorem contDiff_flatProfile (a δ : ℝ) : ContDiff ℝ ∞ (flatProfile a δ) :=
  contDiff_const.add ((contDiff_id.sub contDiff_const).mul (contDiff_stepAround a _ _))

/-- The step vanishes near its level. -/
theorem stepAround_eq_zero {a r R t : ℝ} (hrR : r < R) (h : |t - a| ≤ r) :
    stepAround a r R t = 0 := by
  refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ ?_)
  · nlinarith [sq_abs (t - a), abs_nonneg (t - a)]
  · nlinarith [abs_nonneg (t - a)]

/-- The step is one away from its level. -/
theorem stepAround_eq_one {a r R t : ℝ} (hr : 0 ≤ r) (hrR : r < R) (h : R ≤ |t - a|) :
    stepAround a r R t = 1 := by
  refine Real.smoothTransition.one_of_one_le ((one_le_div (by nlinarith)).2 ?_)
  nlinarith [sq_abs (t - a)]

/-- The step is positive outside its inner radius. -/
theorem stepAround_pos {a r R t : ℝ} (hr : 0 ≤ r) (hrR : r < R) (h : r < |t - a|) :
    0 < stepAround a r R t := by
  refine Real.smoothTransition.pos_of_pos (div_pos ?_ ?_) <;> nlinarith [sq_abs (t - a)]

/-- The flat profile moves heights by at most a quarter of the half-width. -/
theorem abs_flatProfile_sub_le (a δ t : ℝ) (hδ : 0 < δ) :
    |flatProfile a δ t - t| ≤ δ / 4 := by
  rcases le_or_gt (δ / 4) |t - a| with h | h
  · rw [flatProfile, stepAround_eq_one (by linarith) (by linarith) h]
    simp; linarith
  · have h₁ : 0 ≤ stepAround a (δ / 8) (δ / 4) t := Real.smoothTransition.nonneg _
    have h₂ : stepAround a (δ / 8) (δ / 4) t ≤ 1 := Real.smoothTransition.le_one _
    rw [show flatProfile a δ t - t = (t - a) * (stepAround a (δ / 8) (δ / 4) t - 1) by
      rw [flatProfile]; ring, abs_mul]
    have : |stepAround a (δ / 8) (δ / 4) t - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    nlinarith [abs_nonneg (t - a)]

end CobordismProgram.Emptying
