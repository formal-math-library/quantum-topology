/-
A spectral gap lets a weight in time invert the generator of a unitary group.
-/
import Canon.Lemmas.Analysis.UnitaryGroup.Generator

/-!
# Inversion of a generator across a spectral gap

If a fixed vector `Ω` of a unitary group is orthogonal to `v` and on the orthogonal of `Ω` the
generator `A` is at least `γ`, then bounded functions of `A` supported below `γ` vanish on `v`, so
averaging the group against a weight with transform `-i / x` outside `(-γ, γ)` recovers `v` from
`i A v`.

## Main results

* `UnitaryGroup.hasDerivAt_apply_calculus`: bounded functions of the generator map into its domain.
* `UnitaryGroup.calculus_apply_generator`: they commute with the generator.
* `UnitaryGroup.calculus_eq_zero_of_gap`: functions supported below the gap vanish.
* `UnitaryGroup.integral_smul_eq_of_gap`: the weight inverts the generator.
-/

open scoped InnerProductSpace BoundedContinuousFunction Topology
open MeasureTheory Filter Complex

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {U : ℝ → H →L[ℂ] H}

namespace UnitaryGroup

/-- If `g` and `x ↦ x g x` are bounded, `g(A) v` is in the domain of `A` with value `(x g)(A) v`. -/
theorem hasDerivAt_apply_calculus (hU : UnitaryGroup U) {g xg : ℝ →ᵇ ℂ}
    (hxg : ∀ x : ℝ, xg x = (x : ℂ) * g x) (v : H) :
    HasDerivAt (fun t => U t (hU.calculus g v)) (I • hU.calculus xg v) 0 := by
  have h := hU.hasDerivAt_calculus (F := fun t => TrigPoly.char t * g) (F' := I • xg) (C := ‖xg‖)
    (fun t => ?_) (fun x => ?_) (hasDerivAt_const (0 : ℝ) v)
  · simpa [calculus_char] using h
  · refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun x => ?_
    simp only [BoundedContinuousFunction.sub_apply, BoundedContinuousFunction.mul_apply,
      TrigPoly.char_apply, zero_mul, ofReal_zero, Complex.exp_zero, one_mul, ← sub_one_mul,
      norm_mul]
    calc ‖Complex.exp (((t * x : ℝ) : ℂ) * I) - 1‖ * ‖g x‖ ≤ |t * x| * ‖g x‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          rw [mul_comm _ I]
          exact Real.norm_exp_I_mul_ofReal_sub_one_le
      _ = ‖xg x‖ * |t| := by rw [hxg, norm_mul, norm_real, Real.norm_eq_abs, abs_mul]; ring
      _ ≤ ‖xg‖ * |t| := mul_le_mul_of_nonneg_right (xg.norm_coe_le_norm x) (abs_nonneg t)
  · have hd : HasDerivAt (fun t : ℝ => ((t * x : ℝ) : ℂ) * I) ((x : ℂ) * I) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const x).ofReal_comp).mul_const I
    have he := hd.cexp.mul_const (g x)
    simp only [BoundedContinuousFunction.mul_apply, TrigPoly.char_apply,
      BoundedContinuousFunction.coe_smul, smul_eq_mul, hxg]
    refine he.congr_deriv ?_
    simp only [zero_mul, ofReal_zero, Complex.exp_zero, one_mul]
    ring

/-- Bounded functions of the generator commute with it. -/
theorem calculus_apply_generator (hU : UnitaryGroup U) {g xg : ℝ →ᵇ ℂ}
    (hxg : ∀ x : ℝ, xg x = (x : ℂ) * g x) {v w : H}
    (hv : HasDerivAt (fun t => U t v) (I • w) 0) : hU.calculus g w = hU.calculus xg v := by
  have h1 := ((hU.calculus g).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hv
  have hfun : (⇑((hU.calculus g).restrictScalars ℝ) ∘ fun t => U t v) =
      fun t => U t (hU.calculus g v) := by
    funext t
    have h : hU.calculus g * U t = U t * hU.calculus g := by
      rw [← hU.calculus_char t, ← map_mul, ← map_mul, mul_comm]
    exact DFunLike.congr_fun h v
  rw [hfun] at h1
  have h2 := h1.unique (hU.hasDerivAt_apply_calculus hxg v)
  exact smul_right_injective H I_ne_zero
    (by simpa [ContinuousLinearMap.map_smul] using h2)

/-- Functions of the generator preserve the orthogonal of a fixed vector. -/
theorem inner_calculus_eq_zero (hU : UnitaryGroup U) {Ω v : H} (hΩ : ∀ t, U t Ω = Ω)
    (hv : ⟪Ω, v⟫_ℂ = 0) (g : ℝ →ᵇ ℂ) : ⟪Ω, hU.calculus g v⟫_ℂ = 0 := by
  set P : H →L[ℂ] H := (innerSL ℂ Ω).smulRight Ω
  have hP : ∀ t, Commute P (U t) := fun t => ContinuousLinearMap.ext fun x => by
    show ⟪Ω, U t x⟫_ℂ • Ω = U t (⟪Ω, x⟫_ℂ • Ω)
    rw [map_smul, hΩ]
    congr 1
    conv_lhs => rw [← hΩ t]
    exact hU.inner_map t _ _
  have h := DFunLike.congr_fun (hU.commute_calculus hP g).eq v
  change ⟪Ω, hU.calculus g v⟫_ℂ • Ω = hU.calculus g (⟪Ω, v⟫_ℂ • Ω) at h
  rw [hv, zero_smul, ContinuousLinearMap.map_zero, smul_eq_zero] at h
  rcases h with h | h
  · exact h
  · rw [h, inner_zero_left]

/-- Inner products of two functions of the generator applied to one vector. -/
theorem inner_calculus_calculus (hU : UnitaryGroup U) (f g : ℝ →ᵇ ℂ) (v : H) :
    ⟪hU.calculus f v, hU.calculus g v⟫_ℂ = ⟪v, hU.calculus (star f * g) v⟫_ℂ := by
  rw [map_mul, map_star, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]

/-- **Below the gap.** If the generator is at least `γ` on the orthogonal of the fixed vector `Ω`,
a function that vanishes from `γ` on, bounded with its product by the variable, gives zero on a
vector orthogonal to `Ω`. -/
theorem calculus_eq_zero_of_gap (hU : UnitaryGroup U) {γ : ℝ} {Ω : H} (hΩ : ∀ t, U t Ω = Ω)
    (hgap : ∀ x y, ⟪Ω, x⟫_ℂ = 0 → HasDerivAt (fun t => U t x) (I • y) 0 →
      γ * ‖x‖ ^ 2 ≤ (⟪x, y⟫_ℂ).re)
    {v : H} (hv : ⟪Ω, v⟫_ℂ = 0) {f xf : ℝ →ᵇ ℂ} (hxf : ∀ x : ℝ, xf x = (x : ℂ) * f x)
    (hf : ∀ x, γ ≤ x → f x = 0) : hU.calculus f v = 0 := by
  set m : ℝ → ℝ := fun x => max (γ - x) 0 with hm
  have hm0 : ∀ x, 0 ≤ m x := fun x => le_max_right _ _
  have hmc : Continuous m := by fun_prop
  have hk : ∀ n : ℕ, ∃ k : ℝ →ᵇ ℂ, (∀ x, k x = f x * (m x / (m x + 1 / (n + 1)) : ℝ)) ∧
      ‖k‖ ≤ ‖f‖ ∧ hU.calculus k v = 0 := by
    intro n
    set δ : ℝ := 1 / (n + 1)
    have hδ : 0 < δ := by positivity
    have hden : ∀ x, 0 < m x + δ := fun x => by linarith [hm0 x]
    let μ : ℝ →ᵇ ℂ := .ofNormedAddCommGroup (fun x => ((m x / (m x + δ) : ℝ) : ℂ))
      (continuous_ofReal.comp (hmc.div (hmc.add continuous_const) fun x => (hden x).ne')) 1
      fun x => by
        rw [norm_real, Real.norm_of_nonneg (div_nonneg (hm0 x) (hden x).le),
          div_le_one (hden x)]
        linarith
    let φ : ℝ →ᵇ ℂ := .ofNormedAddCommGroup (fun x => ((√(m x) / (m x + δ) : ℝ) : ℂ))
      (continuous_ofReal.comp (hmc.sqrt.div (hmc.add continuous_const) fun x => (hden x).ne'))
      (1 / √δ) fun x => by
        rw [norm_real, Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (hden x).le),
          div_le_div_iff₀ (hden x) (Real.sqrt_pos.2 hδ), one_mul]
        nlinarith [sq_nonneg (√(m x) - √δ), Real.sq_sqrt (hm0 x), Real.sq_sqrt hδ.le,
          Real.sqrt_nonneg (m x), Real.sqrt_nonneg δ, mul_nonneg (Real.sqrt_nonneg (m x))
            (Real.sqrt_nonneg δ)]
    refine ⟨f * μ, fun x => rfl, (BoundedContinuousFunction.norm_le (norm_nonneg f)).2 fun x => ?_,
      ?_⟩
    · rw [BoundedContinuousFunction.mul_apply, norm_mul]
      refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (f.norm_coe_le_norm x)
      show ‖((m x / (m x + δ) : ℝ) : ℂ)‖ ≤ 1
      rw [norm_real, Real.norm_of_nonneg (div_nonneg (hm0 x) (hden x).le), div_le_one (hden x)]
      linarith
    have hmul : ∀ x : ℝ, (xf * φ) x = (x : ℂ) * (f * φ) x := fun x => by
      simp only [BoundedContinuousFunction.mul_apply, hxf, mul_assoc]
    have hker : star (f * μ) * (f * μ) =
        (γ : ℂ) • (star (f * φ) * (f * φ)) - star (f * φ) * (xf * φ) := by
      ext x
      simp only [BoundedContinuousFunction.mul_apply, BoundedContinuousFunction.sub_apply,
        BoundedContinuousFunction.star_apply, BoundedContinuousFunction.coe_smul, hxf, star_mul',
        smul_eq_mul, μ, φ, BoundedContinuousFunction.coe_ofNormedAddCommGroup, RCLike.star_def,
        conj_ofReal]
      rcases le_or_gt γ x with hx | hx
      · simp [hf x hx]
      · have hsq : ((√(m x) : ℝ) : ℂ) * ((√(m x) : ℝ) : ℂ) = (γ : ℂ) - (x : ℂ) := by
          rw [← ofReal_mul, Real.mul_self_sqrt (hm0 x), ← ofReal_sub]
          exact congrArg Complex.ofReal (max_eq_left (by linarith))
        have hmx : ((m x : ℝ) : ℂ) = (γ : ℂ) - (x : ℂ) := by
          rw [← hsq, ← ofReal_mul, Real.mul_self_sqrt (hm0 x)]
        simp only [ofReal_div]
        rw [hmx]
        linear_combination -((starRingEnd ℂ) (f x) * f x / ((m x + δ : ℝ) : ℂ) ^ 2 *
          ((γ : ℂ) - (x : ℂ))) * hsq
    have h0 := hgap _ _ (hU.inner_calculus_eq_zero hΩ hv (f * φ))
      (hU.hasDerivAt_apply_calculus hmul v)
    have h1 : ‖hU.calculus (f * μ) v‖ ^ 2 ≤ 0 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.re_to_complex, hU.inner_calculus_calculus,
        hker, map_sub, map_smul, sub_apply, smul_apply, inner_sub_right, inner_smul_right,
        ← hU.inner_calculus_calculus, ← hU.inner_calculus_calculus, Complex.sub_re,
        inner_self_eq_norm_sq_to_K]
      simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, RCLike.ofReal_eq_complex_ofReal,
        ← ofReal_pow]
      linarith
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h1 (sq_nonneg _)))
  choose k hk₁ hk₂ hk₃ using hk
  refine tendsto_nhds_unique (hU.tendsto_calculus hk₂ (fun x => ?_) v)
    (tendsto_const_nhds.congr fun n => (hk₃ n).symm)
  simp only [hk₁]
  rcases le_or_gt γ x with hx | hx
  · simp [hf x hx]
  · have hpos : 0 < m x := lt_max_of_lt_left (by linarith)
    have h : Tendsto (fun n : ℕ => m x / (m x + 1 / (n + 1))) atTop (𝓝 1) := by
      have h2 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (m x)
      rw [add_zero] at h2
      simpa [Pi.div_def, div_self hpos.ne'] using (tendsto_const_nhds (x := m x)).div h2 hpos.ne'
    simpa using ((continuous_ofReal.tendsto _).comp h).const_mul (f x)

/-- **A weight inverts the generator across the gap.** -/
theorem integral_smul_eq_of_gap (hU : UnitaryGroup U) {γ : ℝ} (hγ : 0 < γ) {Ω : H}
    (hΩ : ∀ t, U t Ω = Ω)
    (hgap : ∀ x y, ⟪Ω, x⟫_ℂ = 0 → HasDerivAt (fun t => U t x) (I • y) 0 →
      γ * ‖x‖ ^ 2 ≤ (⟪x, y⟫_ℂ).re)
    {W : ℝ → ℝ} (hW : Integrable W)
    (htr : ∀ x : ℝ, γ ≤ |x| → ∫ t, (W t : ℂ) * Complex.exp (I * x * t) = -I / x)
    {v w : H} (hv : ⟪Ω, v⟫_ℂ = 0) (hw : HasDerivAt (fun t => U t v) (I • w) 0) :
    ∫ t, (W t : ℂ) • U t (I • w) = v := by
  set L := ∫ t, |W t|
  set T : ℝ → ℂ := fun x => ∫ t, (W t : ℂ) * Complex.exp (((t * x : ℝ) : ℂ) * I) with hT
  have hnorm : ∀ x t : ℝ, ‖(W t : ℂ) * Complex.exp (((t * x : ℝ) : ℂ) * I)‖ = |W t| := fun x t => by
    rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_eq_abs]
  have hTc : Continuous T := continuous_of_dominated
    (fun x => hW.ofReal.aestronglyMeasurable.mul (by fun_prop))
    (fun x => .of_forall fun t => (hnorm x t).le) hW.abs (.of_forall fun t => by fun_prop)
  have hTle : ∀ x, ‖T x‖ ≤ L := fun x =>
    norm_integral_le_of_norm_le hW.abs (.of_forall fun t => (hnorm x t).le)
  have hTtr : ∀ x, γ ≤ |x| → T x = -I / x := fun x hx => by
    rw [← htr x hx]
    refine integral_congr_ae (.of_forall fun t => ?_)
    simp only
    congr 2
    push_cast
    ring
  have hxT : ∀ x : ℝ, ‖(x : ℂ) * T x‖ ≤ γ * L + 1 := fun x => by
    have hL : 0 ≤ L := integral_nonneg fun _ => abs_nonneg _
    rw [norm_mul, norm_real, Real.norm_eq_abs]
    rcases lt_or_ge |x| γ with hx | hx
    · nlinarith [mul_le_mul hx.le (hTle x) (norm_nonneg _) hγ.le]
    · have hx0 : x ≠ 0 := fun h => by rw [h, abs_zero] at hx; linarith
      rw [hTtr x hx, norm_div, norm_neg, norm_I, norm_real, Real.norm_eq_abs,
        mul_one_div_cancel (abs_ne_zero.2 hx0)]
      nlinarith
  let F : ℝ →ᵇ ℂ := .ofNormedAddCommGroup T hTc L hTle
  let xF : ℝ →ᵇ ℂ := .ofNormedAddCommGroup (fun x : ℝ => (x : ℂ) * T x) (by fun_prop) _ hxT
  set f : ℝ →ᵇ ℂ := I • xF - 1 with hfdef
  have hfout : ∀ x, γ ≤ |x| → f x = 0 := fun x hx => by
    have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 fun h => by rw [h, abs_zero] at hx; linarith
    simp only [hfdef, BoundedContinuousFunction.sub_apply, BoundedContinuousFunction.coe_smul,
      BoundedContinuousFunction.coe_one, Pi.one_apply, smul_eq_mul, xF,
      BoundedContinuousFunction.coe_ofNormedAddCommGroup, hTtr x hx]
    field_simp
    simp
  let xf : ℝ →ᵇ ℂ := .ofNormedAddCommGroup (fun x : ℝ => (x : ℂ) * f x) (by fun_prop)
    (γ * ‖f‖) fun x => by
      rcases lt_or_ge |x| γ with hx | hx
      · rw [norm_mul, norm_real, Real.norm_eq_abs]
        exact mul_le_mul hx.le (f.norm_coe_le_norm x) (norm_nonneg _) hγ.le
      · rw [hfout x hx, mul_zero, norm_zero]
        positivity
  have h0 := hU.calculus_eq_zero_of_gap hΩ hgap hv (xf := xf) (fun x => rfl)
    fun x hx => hfout x (hx.trans (le_abs_self x))
  rw [hfdef, map_sub, map_smul, map_one, sub_apply, smul_apply, one_apply_eq_self,
    sub_eq_zero] at h0
  calc ∫ t, (W t : ℂ) • U t (I • w) = hU.calculus F (I • w) :=
        hU.integral_smul_eq_calculus hW.ofReal (f := F) (fun x => rfl) _
    _ = I • hU.calculus xF v := by
        rw [map_smul, hU.calculus_apply_generator (xg := xF) (fun x => rfl) hw]
    _ = v := h0

end UnitaryGroup
