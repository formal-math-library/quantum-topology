/-
Weak unique continuation for first order systems of Dirac type.
-/
import Canon.Lemmas.Analysis.DiracUniqueContinuation.Carleman
import Canon.Lemmas.Analysis.DiracUniqueContinuation.Symbol
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Unique continuation from an open set

On a connected open set of a Euclidean space, a twice continuously differentiable solution of
`‖∑ γᵢ ∂ᵢ u‖ ≤ f ‖u‖`, where the coefficients `γ` are of Dirac type and `f` is continuous, which
vanishes near one point vanishes everywhere.

## Main results

* `DiracUniqueContinuation.eventually_zero_of_carleman`: a Carleman estimate spreads the zero
  set across a strictly convex hypersurface.
* `DiracUniqueContinuation.eventually_zero_of_convex`: so it does for systems of Dirac type.
* `DiracUniqueContinuation.eqOn_zero`: unique continuation from an open set.
-/

open MeasureTheory Set Filter Metric Module
open scoped RealInnerProductSpace ContDiff Topology

noncomputable section

namespace DiracUniqueContinuation

variable {ι : Type*} [Fintype ι]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

section Local

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Ω : Set E} {e : ι → E}

/-- A solution of `‖∑ Lᵢ ∂ᵢ u‖ ≤ f ‖u‖` which near `z` is supported where `t ≥ a ‖y - z‖²`, for a
function `t` vanishing at `z`, vanishes near `z`, once `∑ Lᵢ ∂ᵢ` satisfies a Carleman estimate
with the weights `exp (τ (t - δ)²)`. -/
theorem eventually_zero_of_carleman [MeasurableSpace E] [BorelSpace E] (μ₀ : Measure E)
    [μ₀.IsAddHaarMeasure] {U W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (hΩ : IsOpen Ω) {L : ι → E → U →L[ℝ] W}
    (hL : ∀ i, ContinuousOn (L i) Ω) {u : E → U} (hu : ContDiffOn ℝ 2 u Ω) {f : E → ℝ}
    (hf : ContinuousOn f Ω) (hle : ∀ x ∈ Ω, ‖∑ i, L i x (dirDeriv e u i x)‖ ≤ f x * ‖u x‖)
    {t : E → ℝ} (ht : ContDiffOn ℝ 2 t Ω) {z : E} (hz : z ∈ Ω) (htz : t z = 0) {a : ℝ}
    (ha : 0 < a) (hconv : ∀ᶠ y in 𝓝 z, u y ≠ 0 → a * ‖y - z‖ ^ 2 ≤ t y)
    (hcarl : ∀ K : Set E, IsCompact K → K ⊆ Ω → ∃ η > 0, ∃ C τ₀ : ℝ, ∀ τ ≥ τ₀, ∀ (δ : ℝ)
      (w : E → U), ContDiffOn ℝ 2 w Ω → (∀ x ∉ K, w x = 0) → (∀ x, w x ≠ 0 → |t x - δ| ≤ η) →
      τ * ∫ x, Real.exp (τ * (t x - δ) ^ 2) * ‖w x‖ ^ 2 ∂μ₀ ≤
        C * ∫ x, Real.exp (τ * (t x - δ) ^ 2) * ‖∑ i, L i x (dirDeriv e w i x)‖ ^ 2 ∂μ₀) :
    ∀ᶠ y in 𝓝 z, u y = 0 := by
  obtain ⟨r, hr, hball⟩ : ∃ r > 0, closedBall z r ⊆
      Ω ∩ {y | u y ≠ 0 → a * ‖y - z‖ ^ 2 ≤ t y} :=
    nhds_basis_closedBall.mem_iff.1 (inter_mem (hΩ.mem_nhds hz) hconv)
  set K := closedBall z r
  have hK : IsCompact K := isCompact_closedBall z r
  have hKΩ : K ⊆ Ω := fun y hy => (hball hy).1
  obtain ⟨η, hη, Cc₀, τ₀, hcarl⟩ := hcarl K hK hKΩ
  set Cc := max Cc₀ 0
  have hCc : 0 ≤ Cc := le_max_right _ _
  obtain ⟨δ, hδ, hδη, hδr⟩ : ∃ δ > 0, δ ≤ η ∧ δ < a * (r / 2) ^ 2 :=
    ⟨min η (a * (r / 2) ^ 2 / 2), lt_min hη (by positivity), min_le_left _ _,
      (min_le_right _ _).trans_lt (by linarith [show 0 < a * (r / 2) ^ 2 by positivity])⟩
  -- the cut-off solution
  let ψ : ContDiffBump z := ⟨r / 2, 3 * r / 4, by linarith, by linarith⟩
  set χ : ℝ → ℝ := fun s => Real.smoothTransition ((δ - s) / (δ / 2)) with hχdef
  have hχ1 : ∀ s ≤ δ / 2, χ s = 1 := fun s hs =>
    Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith)
  have hχ0 : ∀ s, δ ≤ s → χ s = 0 := fun s hs =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
      (by linarith))
  have hχc : ContDiff ℝ 2 χ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  set w : E → U := fun y => χ (t y) • (ψ y • u y) with hwdef
  have hw : ContDiffOn ℝ 2 w Ω :=
    (hχc.comp_contDiffOn ht).smul (ψ.contDiff.contDiffOn.smul hu)
  have hψ0 : ∀ y, 3 * r / 4 ≤ dist y z → ψ y = 0 := fun y hy => ψ.zero_of_le_dist hy
  have hw0 : ∀ y ∉ K, w y = 0 := fun y hy => by
    have : r < dist y z := by simpa [K] using hy
    simp [hwdef, hψ0 y (by linarith)]
  -- the convexity bound holds on the closure of the support
  have hconv' : ∀ y ∈ K, y ∈ closure ({x | u x ≠ 0} ∩ K) → a * ‖y - z‖ ^ 2 ≤ t y := fun y _ hy => by
    have hcl : IsClosed (K ∩ (fun x => t x - a * ‖x - z‖ ^ 2) ⁻¹' Ici 0) :=
      ((ht.continuousOn.mono hKΩ).sub (Continuous.continuousOn (by fun_prop))
        ).preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Ici
    have := closure_minimal (fun x hx => show x ∈ K ∩ _ from
      ⟨hx.2, sub_nonneg.2 ((hball hx.2).2 hx.1)⟩) hcl hy
    exact sub_nonneg.1 this.2
  set Lw : E → W := fun y => ∑ i, L i y (dirDeriv e w i y) with hLw
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hf.mono hKΩ)
  have hLwc : ContinuousOn Lw Ω :=
    continuousOn_finsetSum _ fun i _ =>
      (hL i).clm_apply (continuousOn_dirDeriv e hΩ (hw.of_le one_le_two) i)
  obtain ⟨C₁, hC₁⟩ := hK.exists_bound_of_continuousOn (hLwc.mono hKΩ)
  set g : E → ℝ := fun y => (t y - δ) ^ 2 with hg
  have hzero : ∀ y, (∀ᶠ x in 𝓝 y, w x = 0) → w y = 0 ∧ Lw y = 0 := fun y hy => by
    have hd : ∀ i, dirDeriv e w i y = 0 := fun i => by
      rw [dirDeriv, Filter.EventuallyEq.fderiv_eq (f := fun _ : E => (0 : U)) hy,
        fderiv_const_apply, zero_apply]
    exact ⟨hy.self_of_nhds, by simp [hLw, hd]⟩
  -- pointwise bound of the weighted equation for the cut-off solution
  have hpoint : ∀ y ∈ K, ∀ τ : ℝ, 0 ≤ τ →
      Real.exp (τ * g y) * ‖Lw y‖ ^ 2 ≤
        C ^ 2 * (Real.exp (τ * g y) * ‖w y‖ ^ 2) + C₁ ^ 2 * Real.exp (τ * (δ ^ 2 / 4)) := by
    intro y hy τ hτ
    have hz0 : ∀ (_ : w y = 0 ∧ Lw y = 0), Real.exp (τ * g y) * ‖Lw y‖ ^ 2 ≤
        C ^ 2 * (Real.exp (τ * g y) * ‖w y‖ ^ 2) + C₁ ^ 2 * Real.exp (τ * (δ ^ 2 / 4)) :=
      fun h0 => by
        rw [h0.1, h0.2, norm_zero]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
        positivity
    rcases lt_or_ge (r * (3 / 4)) (dist y z) with hfar | hnear
    · refine hz0 (hzero y ?_)
      filter_upwards [(isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds
        hfar] with x hx
      simp [hwdef, hψ0 x (by
        simp only [id_eq] at hx
        exact le_of_lt (by simpa [mul_comm, mul_div_assoc] using hx))]
    by_cases hcl : y ∈ closure ({x | u x ≠ 0} ∩ K)
    swap
    · refine hz0 (hzero y ?_)
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hcl] with x hx
      by_contra hne
      refine hx (subset_closure ⟨fun h0 => hne ?_, by_contra fun hxK => hne (hw0 x hxK)⟩)
      simp [hwdef, h0]
    have hb := hconv' y hy hcl
    have htc : ContinuousAt t y := ht.continuousOn.continuousAt (hΩ.mem_nhds (hKΩ hy))
    rcases lt_or_ge (t y) (δ / 2) with hlow | hmid
    · have hd : dist y z < r / 2 := by
        rw [dist_eq_norm]
        refine lt_of_pow_lt_pow_left₀ 2 (by linarith) (lt_of_mul_lt_mul_left ?_ ha.le)
        linarith
      have heq : w =ᶠ[𝓝 y] u := by
        filter_upwards [htc.eventually (gt_mem_nhds hlow),
          (isOpen_lt (continuous_id.dist continuous_const) continuous_const).mem_nhds hd]
          with x hx hx'
        have h1 : ψ x = 1 := ψ.one_of_mem_closedBall (mem_closedBall.2 (le_of_lt hx'))
        simp [hwdef, hχ1 _ hx.le, h1]
      have hd' : ∀ i, dirDeriv e w i y = dirDeriv e u i y := fun i => by
        rw [dirDeriv, dirDeriv, heq.fderiv_eq]
      have hLy : ‖Lw y‖ ≤ |C| * ‖w y‖ := by
        have : Lw y = ∑ i, L i y (dirDeriv e u i y) := by simp [hLw, hd']
        rw [this, heq.self_of_nhds]
        exact (hle y (hKΩ hy)).trans (mul_le_mul_of_nonneg_right
          ((le_abs_self _).trans ((hC y hy).trans (le_abs_self C))) (norm_nonneg _))
      have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hLy 2)
        (Real.exp_pos (τ * g y)).le
      rw [mul_pow, sq_abs] at this
      have h2 : 0 ≤ C₁ ^ 2 * Real.exp (τ * (δ ^ 2 / 4)) := by positivity
      linarith
    rcases lt_or_ge δ (t y) with hhigh | hmid'
    · refine hz0 (hzero y ?_)
      filter_upwards [htc.eventually (lt_mem_nhds hhigh)] with x hx
      simp [hwdef, hχ0 _ hx.le]
    have hgy : g y ≤ δ ^ 2 / 4 := by
      have h0 : (δ - t y) ^ 2 ≤ (δ / 2) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      simp only [hg]
      linarith
    have h1 : ‖Lw y‖ ^ 2 ≤ C₁ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hC₁ y hy) 2
    have h2 : Real.exp (τ * g y) ≤ Real.exp (τ * (δ ^ 2 / 4)) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hgy hτ)
    have h3 : 0 ≤ C ^ 2 * (Real.exp (τ * g y) * ‖w y‖ ^ 2) := by positivity
    linarith [mul_le_mul h2 h1 (sq_nonneg _) (Real.exp_pos _).le]
  -- if the solution does not vanish near `z`, the estimate fails for large `τ`
  by_contra hne
  have hev : ∀ᶠ y in 𝓝 z, t y < δ / 4 ∧ dist y z < r / 2 :=
    ((ht.continuousOn.continuousAt (hΩ.mem_nhds hz)).eventually
      (gt_mem_nhds (by rw [htz]; linarith))).and (ball_mem_nhds z (by linarith))
  obtain ⟨y₀, hu0, ht0, hd0⟩ : ∃ y₀, u y₀ ≠ 0 ∧ t y₀ < δ / 4 ∧ dist y₀ z < r / 2 :=
    ((not_eventually.1 hne).and_eventually hev).exists
  obtain ⟨s, hs, hsball⟩ : ∃ s > 0, ball y₀ s ⊆
      {y | t y < δ / 4 ∧ dist y z < r / 2 ∧ ‖u y₀‖ / 2 < ‖u y‖} := by
    refine nhds_basis_ball.mem_iff.1 ?_
    have hy0 : Ω ∈ 𝓝 y₀ := hΩ.mem_nhds (hKΩ (mem_closedBall.2 (by linarith)))
    exact ((ht.continuousOn.continuousAt hy0).eventually (gt_mem_nhds ht0)).and
      (((continuous_id.dist continuous_const).continuousAt.eventually (gt_mem_nhds hd0)).and
        ((hu.continuousOn.continuousAt hy0).norm.eventually
          (lt_mem_nhds (half_lt_self (norm_pos_iff.2 hu0)))))
  set m := ‖u y₀‖ / 2
  have hm : 0 < m := by positivity
  set vol := μ₀.real (ball y₀ s)
  have hvol : 0 < vol :=
    ENNReal.toReal_pos (measure_ball_pos μ₀ y₀ hs).ne' measure_ball_lt_top.ne
  set volK := μ₀.real K
  obtain ⟨τ, hτ⟩ : ∃ τ, max (max τ₀ 0) (max (2 * Cc * C ^ 2)
      (2 * Cc * C₁ ^ 2 * volK / (m ^ 2 * vol))) < τ := exists_gt _
  simp only [max_lt_iff] at hτ
  obtain ⟨⟨hτ₀, hτpos⟩, hτC, hτbig⟩ := hτ
  have hest := hcarl τ hτ₀.le δ w hw hw0 fun y hy => by
    have hyu : u y ≠ 0 := fun h0 => hy (by simp [hwdef, h0])
    have hyK : y ∈ K := by_contra fun hyK => hy (hw0 y hyK)
    have hlt : t y < δ := lt_of_not_ge fun hge => hy (by simp [hwdef, hχ0 _ hge])
    have hnn : a * ‖y - z‖ ^ 2 ≤ t y := (hball hyK).2 hyu
    have : 0 ≤ a * ‖y - z‖ ^ 2 := by positivity
    change |t y - δ| ≤ η
    rw [abs_le]
    constructor <;> linarith
  change τ * ∫ y, Real.exp (τ * g y) * ‖w y‖ ^ 2 ∂μ₀ ≤
    Cc₀ * ∫ y, Real.exp (τ * g y) * ‖Lw y‖ ^ 2 ∂μ₀ at hest
  replace hest := hest.trans (mul_le_mul_of_nonneg_right (le_max_left Cc₀ 0)
    (integral_nonneg fun y => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)))
  have hexpc : ContinuousOn (fun y => Real.exp (τ * g y)) Ω :=
    (continuousOn_const.mul (((ht.continuousOn).sub continuousOn_const).pow 2)).rexp
  have hi1 : Integrable (fun y => Real.exp (τ * g y) * ‖w y‖ ^ 2) μ₀ :=
    integrable_of_eq_zero_off μ₀ hΩ hK hKΩ
      (hexpc.mul ((hw.continuousOn).norm.pow 2)) fun y hy => by simp [hw0 y hy]
  have hLw0 : ∀ y ∉ K, Lw y = 0 := fun y hy => (hzero y (by
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hy] with x hx using hw0 x hx)).2
  have hi2 : Integrable (fun y => Real.exp (τ * g y) * ‖Lw y‖ ^ 2) μ₀ :=
    integrable_of_eq_zero_off μ₀ hΩ hK hKΩ (hexpc.mul (hLwc.norm.pow 2))
      fun y hy => by simp [hLw0 y hy]
  set I := ∫ y, Real.exp (τ * g y) * ‖w y‖ ^ 2 ∂μ₀ with hIdef
  set F : E → ℝ := fun y => K.indicator (fun _ => C₁ ^ 2 * Real.exp (τ * (δ ^ 2 / 4))) y
  have hiF : Integrable F μ₀ :=
    (integrableOn_const hK.measure_lt_top.ne).integrable_indicator hK.measurableSet
  have hup : ∫ y, Real.exp (τ * g y) * ‖Lw y‖ ^ 2 ∂μ₀ ≤
      C ^ 2 * I + volK * (C₁ ^ 2 * Real.exp (τ * (δ ^ 2 / 4))) := by
    refine (integral_mono hi2 ((hi1.const_mul (C ^ 2)).add hiF) fun y => ?_).trans_eq ?_
    · by_cases hy : y ∈ K
      · simpa [F, indicator_of_mem hy] using hpoint y hy τ hτpos.le
      · simp [F, indicator_of_notMem hy, hLw0 y hy, hw0 y hy]
    · rw [integral_add' (hi1.const_mul _) hiF, integral_const_mul, ← hIdef]
      congr 1
      change ∫ y, K.indicator (fun _ => C₁ ^ 2 * Real.exp (τ * (δ ^ 2 / 4))) y ∂μ₀ = _
      rw [integral_indicator_const _ hK.measurableSet, smul_eq_mul]
  have hlow : vol * (Real.exp (τ * (δ ^ 2 / 4)) * m ^ 2) ≤ I := by
    have hle' : ∀ y, (ball y₀ s).indicator (fun _ => Real.exp (τ * (δ ^ 2 / 4)) * m ^ 2) y ≤
        Real.exp (τ * g y) * ‖w y‖ ^ 2 := fun y => by
      by_cases hy : y ∈ ball y₀ s
      · obtain ⟨h1, h2, h3⟩ := hsball hy
        have hwy : w y = u y := by
          simp [hwdef, hχ1 _ (show t y ≤ δ / 2 by linarith),
            ψ.one_of_mem_closedBall (mem_closedBall.2 (le_of_lt h2))]
        rw [indicator_of_mem hy, hwy]
        refine mul_le_mul (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hτpos.le))
          (pow_le_pow_left₀ hm.le h3.le 2) (sq_nonneg _) (Real.exp_pos _).le
        have h0 : (δ / 2) ^ 2 ≤ (δ - t y) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
        simp only [hg]
        linarith
      · rw [indicator_of_notMem hy]
        positivity
    calc vol * (Real.exp (τ * (δ ^ 2 / 4)) * m ^ 2)
        = ∫ y, (ball y₀ s).indicator (fun _ => Real.exp (τ * (δ ^ 2 / 4)) * m ^ 2) y ∂μ₀ := by
          rw [integral_indicator_const _ measurableSet_ball, smul_eq_mul]
      _ ≤ I := integral_mono
          ((integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball)
          hi1 hle'
  have hI0 : 0 ≤ I := integral_nonneg fun y => by positivity
  have h5 : τ * I ≤ 2 * Cc * (volK * (C₁ ^ 2 * Real.exp (τ * (δ ^ 2 / 4)))) := by
    linarith [mul_le_mul_of_nonneg_right hτC.le hI0, mul_le_mul_of_nonneg_left hup hCc]
  rw [div_lt_iff₀ (by positivity)] at hτbig
  have h6 := mul_lt_mul_of_pos_right hτbig (Real.exp_pos (τ * (δ ^ 2 / 4)))
  linarith [mul_le_mul_of_nonneg_left hlow hτpos.le]

variable {γ : ι → E → V →L[ℝ] V}

/-- If near `z` the solution is supported where `t ≥ a ‖y - z‖²`, for a function `t` vanishing
at `z` with nonzero differential there, then it vanishes near `z`. -/
theorem eventually_zero_of_convex (h : IsDiracType γ Ω) (hΩ : IsOpen Ω) {u : E → V}
    (hu : ContDiffOn ℝ 2 u Ω) {f : E → ℝ} (hf : ContinuousOn f Ω)
    (hle : ∀ x ∈ Ω, ‖∑ i, γ i x (dirDeriv e u i x)‖ ≤ f x * ‖u x‖) {t : E → ℝ}
    (ht : ContDiffOn ℝ 2 t Ω) {z : E} (hz : z ∈ Ω) (htz : t z = 0)
    (hdt : differential e t z ≠ 0) {a : ℝ} (ha : 0 < a)
    (hconv : ∀ᶠ y in 𝓝 z, u y ≠ 0 → a * ‖y - z‖ ^ 2 ≤ t y) : ∀ᶠ y in 𝓝 z, u y = 0 := by
  classical
  by_cases hV : ∀ v : V, v = 0
  · exact Eventually.of_forall fun y => hV _
  push Not at hV
  obtain ⟨v₁, hv₁⟩ := hV
  set v₀ : V := ‖v₁‖⁻¹ • v₁
  have hv₀ : ‖v₀‖ = 1 := by simp [v₀, norm_smul, hv₁]
  -- shrink to a set where `dt` does not vanish
  have hdtc : ContinuousOn (differential e t) Ω :=
    continuousOn_pi.2 fun i => continuousOn_dirDeriv e hΩ (ht.of_le one_le_two) i
  set Ω' := Ω ∩ differential e t ⁻¹' {ξ | ξ ≠ 0}
  have hΩ' : IsOpen Ω' := hdtc.isOpen_inter_preimage hΩ isOpen_ne
  have hsub : Ω' ⊆ Ω := inter_subset_left
  have h' := h.mono hsub
  have ht' := ht.mono hsub
  have hdt' : ∀ x ∈ Ω', differential e t x ≠ 0 := fun x hx => hx.2
  set N := normalizer γ v₀ e t
  have hN : ContinuousOn N Ω' := (h'.contDiffOn_normalizer hv₀ hΩ' ht' hdt').continuousOn
  have heq : ∀ (w : E → V) (x : E), ∑ i, (N x).comp (γ i x) (dirDeriv e w i x) =
      N x (∑ i, γ i x (dirDeriv e w i x)) := fun w x => by
    simp [map_sum]
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  set μ₀ : Measure E := Measure.addHaarMeasure (Classical.arbitrary _)
  refine eventually_zero_of_carleman (e := e) μ₀ hΩ' (L := fun i x => (N x).comp (γ i x))
    (fun i => hN.clm_comp (h'.contDiffOn i).continuousOn) (hu.mono hsub)
    (f := fun x => ‖N x‖ * f x) (hN.norm.mul (hf.mono hsub)) (fun x hx => ?_) ht' ⟨hz, hdt⟩ htz ha
    hconv fun K hK hKΩ' => ?_
  · rw [heq, mul_assoc]
    exact ((N x).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hle x hx.1) (norm_nonneg _))
  · obtain ⟨c, hc, hell⟩ := h'.exists_elliptic (v₀ := v₀) (e := e) hv₀ hΩ' ht' hdt' hK hKΩ'
    obtain ⟨η, hη, τ₀, hcarl⟩ := (h'.splitting hv₀ hΩ' ht' hdt').exists_carleman μ₀ hΩ' hK hKΩ' hc
      hell
    refine ⟨η, hη, 8, τ₀, fun τ hτ δ w hw hw0 hsupp => (hcarl τ hτ δ w hw hw0 hsupp).trans_eq ?_⟩
    refine congrArg (8 * ·) (integral_congr_ae (ae_of_all _ fun x => ?_))
    simp only [heq, h'.along_add_tang hv₀ hΩ' ht' hdt']
    rfl

end Local

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {γ : ι → E → V →L[ℝ] V} {Ω : Set E} {e : ι → E}

/-- The function which spreads zeros across the sphere about `q` through `z`: it vanishes at `z`
and, outside that sphere, is at least a multiple of the squared distance from `z`. -/
def touching (q z y : E) : ℝ :=
  ⟪y - z, ‖z - q‖⁻¹ • (z - q)⟫ + (2 / ‖z - q‖) * ‖y - z‖ ^ 2

omit [FiniteDimensional ℝ E] in
/-- It is smooth. -/
theorem contDiff_touching (q z : E) : ContDiff ℝ 2 (touching q z) :=
  ((contDiff_id.sub contDiff_const).inner ℝ contDiff_const).add
    (contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ))

omit [FiniteDimensional ℝ E] in
/-- Its differential at `z` is the outer unit normal. -/
theorem hasFDerivAt_touching (q z : E) :
    HasFDerivAt (touching q z) (innerSL ℝ (‖z - q‖⁻¹ • (z - q))) z := by
  have h1 := (((hasFDerivAt_id z).sub_const z).inner ℝ
    (hasFDerivAt_const (‖z - q‖⁻¹ • (z - q)) z)).add
      ((((hasFDerivAt_id z).sub_const z).norm_sq).const_mul (2 / ‖z - q‖))
  refine h1.congr_fderiv ?_
  ext y
  simp [fderivInnerCLM_apply, real_inner_smul_right, inner_sub_right]
  left
  rw [real_inner_comm z y, real_inner_comm q y]

omit [FiniteDimensional ℝ E] in
/-- Outside the sphere it is at least a multiple of the squared distance from `z`. -/
theorem le_touching {q z y : E} (hz : z ≠ q) (hy : dist q z ≤ dist q y) :
    3 / (2 * ‖z - q‖) * ‖y - z‖ ^ 2 ≤ touching q z y := by
  have hr : 0 < ‖z - q‖ := norm_pos_iff.2 (sub_ne_zero.2 hz)
  have h1 : ‖z - q‖ ^ 2 ≤ ‖(y - z) + (z - q)‖ ^ 2 := by
    rw [sub_add_sub_cancel, ← dist_eq_norm, ← dist_eq_norm, dist_comm z, dist_comm y]
    exact pow_le_pow_left₀ dist_nonneg hy 2
  rw [norm_add_sq_real] at h1
  simp only [touching, real_inner_smul_right]
  refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < 2 * ‖z - q‖ by positivity)
  field_simp
  linarith

/-- Unique continuation from an open set for systems of Dirac type on a connected open set of a
Euclidean space; the vectors `e` must span. -/
theorem eqOn_zero (h : IsDiracType γ Ω) (he : Submodule.span ℝ (Set.range e) = ⊤)
    (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω) {u : E → V} (hu : ContDiffOn ℝ 2 u Ω)
    {f : E → ℝ} (hf : ContinuousOn f Ω)
    (hle : ∀ x ∈ Ω, ‖∑ i, γ i x (dirDeriv e u i x)‖ ≤ f x * ‖u x‖) {x₀ : E} (hx₀ : x₀ ∈ Ω)
    (h0 : ∀ᶠ y in 𝓝 x₀, u y = 0) : EqOn u 0 Ω := by
  set U : Set E := {y | ∀ᶠ x in 𝓝 y, u x = 0}
  have hU : IsOpen U := isOpen_setOfPred_eventually_nhds
  suffices Ω ⊆ U from fun y hy => (this hy : ∀ᶠ x in 𝓝 y, u x = 0).self_of_nhds
  refine hconn.subset_of_closure_inter_subset hU ⟨x₀, hx₀, h0⟩ ?_
  rintro p ⟨hpU, hpΩ⟩
  by_contra hp
  obtain ⟨R, hR, hRΩ⟩ := nhds_basis_closedBall.mem_iff.1 (hΩ.mem_nhds hpΩ)
  obtain ⟨q, hqU, hqp⟩ := Metric.mem_closure_iff.1 hpU (R / 2) (by linarith)
  -- a nearest point to `q` outside `U`
  have hne : (closedBall q (dist q p) ∩ Uᶜ).Nonempty :=
    ⟨p, by simp [dist_comm], hp⟩
  obtain ⟨z, ⟨hzball, hzU⟩, hzmin⟩ :=
    ((isCompact_closedBall q (dist q p)).inter_right hU.isClosed_compl).exists_isMinOn hne
      (continuous_const.dist continuous_id).continuousOn (f := fun y => dist q y)
  have hzp : dist z q ≤ dist q p := by simpa using hzball
  set r := dist q z with hrdef
  have hr : 0 < r := dist_pos.2 fun hqz => hzU (hqz ▸ hqU)
  have hout : ∀ y, u y ≠ 0 → r ≤ dist q y := fun y hy => le_of_not_gt fun hlt => by
    have hyU : y ∈ U := by_contra fun hyU => not_le.2 hlt (hzmin ⟨by
      rw [mem_closedBall, dist_comm]; linarith [dist_comm z q], hyU⟩)
    exact hy (hyU : ∀ᶠ x in 𝓝 y, u x = 0).self_of_nhds
  have hzΩ : z ∈ Ω := hRΩ (mem_closedBall.2 (by
    rw [dist_comm p q] at hqp
    linarith [dist_triangle z q p]))
  set t : E → ℝ := touching q z
  have hrn : ‖z - q‖ = r := by rw [hrdef, dist_comm, dist_eq_norm]
  have ht : ContDiff ℝ 2 t := contDiff_touching q z
  have hdz : HasFDerivAt t (innerSL ℝ (r⁻¹ • (z - q))) z := hrn ▸ hasFDerivAt_touching q z
  have hdt : differential e t z ≠ 0 := fun h0' => by
    have hz0 : ∀ i, ⟪r⁻¹ • (z - q), e i⟫ = 0 := fun i => by
      have := congrFun h0' i
      rwa [differential, dirDeriv_eq e hdz, innerSL_apply_apply, Pi.zero_apply] at this
    have hall : ∀ y, ⟪r⁻¹ • (z - q), y⟫ = 0 := fun y => by
      have hy : y ∈ Submodule.span ℝ (Set.range e) := he ▸ Submodule.mem_top
      refine Submodule.span_induction (p := fun y _ => ⟪r⁻¹ • (z - q), y⟫ = 0) ?_ (by simp)
        (fun _ _ _ _ h1 h2 => by rw [inner_add_right, h1, h2, add_zero])
        (fun c _ _ h1 => by rw [real_inner_smul_right, h1, mul_zero]) hy
      rintro _ ⟨i, rfl⟩
      exact hz0 i
    have := hall (z - q)
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, ← dist_eq_norm, dist_comm,
      ← hrdef] at this
    field_simp at this
    linarith
  exact hzU (eventually_zero_of_convex h hΩ hu hf hle ht.contDiffOn hzΩ (by simp [t, touching]) hdt
    (a := 3 / (2 * ‖z - q‖)) (by rw [hrn]; positivity) (Eventually.of_forall fun y hy =>
      le_touching (fun h => hr.ne' (by rw [hrdef, h, dist_self])) (hout y hy)))

end DiracUniqueContinuation
