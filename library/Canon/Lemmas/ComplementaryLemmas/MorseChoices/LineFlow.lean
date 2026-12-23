/-
Gradient flows on the line with one critical point.
-/
import Canon.Geometry.Manifold.Analytic.DefiningFunction
import Canon.Geometry.Manifold.MorseTheory.Fiberwise
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Gradient flows on the line with one critical point

A function on the line whose only critical point is a nondegenerate one at `0` is Morse–Smale for a
suitable metric: we choose the metric such that the gradient is linear near `0`.

## Main results

* `ComplementaryLemmas.Line.metric`: the Riemannian metric `ρ dx²`.
* `ComplementaryLemmas.Line.exists_pos_eventuallyEq`: a positive smooth function near `0` agrees near `0`
  with a positive smooth function on the line.
* `ComplementaryLemmas.Line.morseIndex_eq`: the Morse index of a function on the line.
* `ComplementaryLemmas.Line.isMorseSmaleOn`: the criterion.
* `ComplementaryLemmas.Line.exists_gradient`: a metric and the gradient field for a function on `(-1, 1)`.
-/

open Set Filter Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComplementaryLemmas.Line

/-- The Riemannian metric `ρ dx²` on the line, for a positive smooth function `ρ`. -/
def metric (ρ : ℝ → ℝ) (hρ : ContDiff ℝ ∞ ρ) (hpos : ∀ x, 0 < ρ x) :
    Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℝ) ∞ ℝ (fun x : ℝ => TangentSpace 𝓘(ℝ, ℝ) x) where
  inner x := ρ x • (riemannianMetricVectorSpace ℝ).inner x
  symm x v w := congrArg (ρ x * ·) ((riemannianMetricVectorSpace ℝ).symm x v w)
  pos x v hv := mul_pos (hpos x) ((riemannianMetricVectorSpace ℝ).pos x v hv)
  isVonNBounded x := by
    refine (NormedSpace.isVonNBounded_iff ℝ).2
      ((Metric.isBounded_Icc (-(1 + (ρ x)⁻¹)) (1 + (ρ x)⁻¹)).subset fun (v : ℝ) hv => ?_)
    have h : ρ x * (v * v) < 1 := hv
    have hi := inv_pos.2 (hpos x)
    have h2 : v * v < (ρ x)⁻¹ := by rwa [← one_div, lt_div_iff₀' (hpos x)]
    constructor <;> nlinarith
  contMDiff := ContMDiff.smul_section hρ.contMDiff
    ((riemannianMetricVectorSpace ℝ).contMDiff.of_le le_top)

theorem metric_inner (ρ : ℝ → ℝ) (hρ : ContDiff ℝ ∞ ρ) (hpos : ∀ x, 0 < ρ x) (x a b : ℝ) :
    (metric ρ hρ hpos).inner x a b = ρ x * (a * b) :=
  congrArg (ρ x * ·) (mul_comm b a)

/-- A function that is positive and smooth near `0` agrees near `0` with a positive smooth function
on the line. -/
theorem exists_pos_eventuallyEq {k : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hk : ContDiffOn ℝ ∞ k (Ioo (-r) r)) (hpos : ∀ x ∈ Ioo (-r) r, 0 < k x) :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ x, 0 < ρ x) ∧ ∀ x ∈ Ioo (-(r / 3)) (r / 3), ρ x = k x := by
  let b : ContDiffBump (0 : ℝ) := ⟨r / 3, r / 2, by linarith, by linarith⟩
  have hb : ∀ x ∉ Ioo (-r) r, x ∉ Metric.closedBall (0 : ℝ) b.rOut := fun x hx hx' => hx <| by
    rw [Real.closedBall_eq_Icc] at hx'
    have h : b.rOut = r / 2 := rfl
    constructor <;> linarith [hx'.1, hx'.2]
  have h0 : ∀ x ∉ Metric.closedBall (0 : ℝ) b.rOut, b x = 0 := fun x hx =>
    b.zero_of_le_dist (le_of_lt (by simpa using hx))
  refine ⟨fun x => b x * k x + (1 - b x), contDiff_iff_contDiffAt.2 fun x => ?_, fun x => ?_,
    fun x hx => ?_⟩
  · by_cases hx : x ∈ Ioo (-r) r
    · exact (b.contDiffAt.mul (hk.contDiffAt (isOpen_Ioo.mem_nhds hx))).add
        (contDiffAt_const.sub b.contDiffAt)
    · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds (hb x hx)] with y hy
      rw [h0 y hy]
      ring
  · by_cases hx : x ∈ Ioo (-r) r
    · have h1 := b.le_one (x := x)
      have h2 := b.nonneg (x := x)
      rcases h2.eq_or_lt with h | h
      · simp [← h]
      · exact add_pos_of_pos_of_nonneg (mul_pos h (hpos x hx)) (sub_nonneg.2 h1)
    · simp [h0 x (hb x hx)]
  · have h1 : b x = 1 := b.one_of_mem_closedBall (by
      rw [Real.closedBall_eq_Icc]
      exact ⟨by linarith [hx.1, show b.rIn = r / 3 from rfl],
        by linarith [hx.2, show b.rIn = r / 3 from rfl]⟩)
    simp [h1]

/-! ### Linear flows -/

/-- The derivative of a curve on the line is determined by its value at `1`. -/
theorem smulRight_one (a : ℝ) :
    (1 : ℝ →L[ℝ] ℝ).smulRight a = ContinuousLinearMap.toSpanSingleton ℝ a :=
  ContinuousLinearMap.ext_ring (by simp)

/-- A curve with `γ' = w(γ)` is an integral curve of `w`. -/
theorem isMIntegralCurveOn_of_hasDerivAt {γ w : ℝ → ℝ} {s : Set ℝ}
    (h : ∀ t ∈ s, HasDerivAt γ (w (γ t)) t) :
    IsMIntegralCurveOn (I := 𝓘(ℝ, ℝ)) γ (fun x : ℝ => (w x : ℝ)) s := fun t ht =>
  (hasMFDerivAt_iff_hasFDerivAt.2
    (smulRight_one (w (γ t)) ▸ (h t ht).hasFDerivAt)).hasMFDerivWithinAt

/-- An integral curve of `w` has the derivative `w(γ)`. -/
theorem hasDerivWithinAt_of_isMIntegralCurveOn {γ w : ℝ → ℝ} {s : Set ℝ}
    (h : IsMIntegralCurveOn (I := 𝓘(ℝ, ℝ)) γ (fun x : ℝ => (w x : ℝ)) s) {t : ℝ} (ht : t ∈ s) :
    HasDerivWithinAt γ (w (γ t)) s t := by
  have h1 : HasFDerivWithinAt γ ((1 : ℝ →L[ℝ] ℝ).smulRight (w (γ t))) s t :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 (h t ht)
  rw [smulRight_one] at h1
  exact h1.hasDerivWithinAt.congr_deriv (one_smul ℝ _)

/-- If `w` points away from `0`, no other point flows into `0`. -/
theorem eq_zero_of_mem_stable {w : ℝ → ℝ} (hw : ∀ x, 0 ≤ w x * x) {y : ℝ}
    (h : y ∈ flowLimitSet 𝓘(ℝ, ℝ) (fun x : ℝ => (w x : ℝ)) (0 : ℝ) atTop (Ici 0)) : y = 0 := by
  obtain ⟨γ, hγ, h0, hlim⟩ := h
  have hd := fun t (ht : t ∈ Ici (0 : ℝ)) => hasDerivWithinAt_of_isMIntegralCurveOn hγ ht
  have hm : MonotoneOn (fun t => γ t ^ 2) (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun t ht => ((hd t ht).pow 2).continuousWithinAt)
      (fun t ht => ((hd t (interior_subset ht)).pow 2).mono interior_subset) fun t ht => ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    linarith [hw (γ t)]
  have hle : y ^ 2 ≤ 0 ^ 2 := ge_of_tendsto (hlim.pow 2) ((eventually_ge_atTop 0).mono fun t ht =>
    h0 ▸ hm self_mem_Ici ht ht)
  exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by simpa using hle) (sq_nonneg y))

/-- If `w` points towards `0`, no other point flows out of `0`. -/
theorem eq_zero_of_mem_unstable {w : ℝ → ℝ} (hw : ∀ x, w x * x ≤ 0) {y : ℝ}
    (h : y ∈ flowLimitSet 𝓘(ℝ, ℝ) (fun x : ℝ => (w x : ℝ)) (0 : ℝ) atBot (Iic 0)) : y = 0 := by
  obtain ⟨γ, hγ, h0, hlim⟩ := h
  have hd := fun t (ht : t ∈ Iic (0 : ℝ)) => hasDerivWithinAt_of_isMIntegralCurveOn hγ ht
  have hm : AntitoneOn (fun t => γ t ^ 2) (Iic 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic 0)
      (fun t ht => ((hd t ht).pow 2).continuousWithinAt)
      (fun t ht => ((hd t (interior_subset ht)).pow 2).mono interior_subset) fun t ht => ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    linarith [hw (γ t)]
  have hle : y ^ 2 ≤ 0 ^ 2 := ge_of_tendsto (hlim.pow 2) ((eventually_le_atBot 0).mono fun t ht =>
    h0 ▸ hm ht self_mem_Iic ht)
  exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by simpa using hle) (sq_nonneg y))

/-- If `w x = x` near `0`, all points near `0` flow out of `0`. -/
theorem subset_unstable {w : ℝ → ℝ} {r : ℝ} (hw : ∀ x ∈ Ioo (-r) r, w x = x) :
    Ioo (-r) r ⊆ flowLimitSet 𝓘(ℝ, ℝ) (fun x : ℝ => (w x : ℝ)) (0 : ℝ) atBot (Iic 0) := by
  intro y hy
  refine ⟨fun t => y * Real.exp t, isMIntegralCurveOn_of_hasDerivAt fun t ht => ?_, by simp, ?_⟩
  · have h1 : Real.exp t ≤ 1 := Real.exp_le_one_iff.2 ht
    have h0 := Real.exp_pos t
    rw [hw _ ⟨by nlinarith [hy.1, hy.2], by nlinarith [hy.1, hy.2]⟩]
    exact (Real.hasDerivAt_exp t).const_mul y
  · simpa using Real.tendsto_exp_atBot.const_mul y

/-- If `w x = -x` near `0`, all points near `0` flow into `0`. -/
theorem subset_stable {w : ℝ → ℝ} {r : ℝ} (hw : ∀ x ∈ Ioo (-r) r, w x = -x) :
    Ioo (-r) r ⊆ flowLimitSet 𝓘(ℝ, ℝ) (fun x : ℝ => (w x : ℝ)) (0 : ℝ) atTop (Ici 0) := by
  intro y hy
  refine ⟨fun t => y * Real.exp (-t), isMIntegralCurveOn_of_hasDerivAt fun t ht => ?_, by simp, ?_⟩
  · have h1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 ht)
    have h0 := Real.exp_pos (-t)
    rw [hw _ ⟨by nlinarith [hy.1, hy.2], by nlinarith [hy.1, hy.2]⟩]
    exact ((hasDerivAt_neg t).exp.const_mul y).congr_deriv (by ring)
  · simpa using (Real.tendsto_exp_neg_atTop_nhds_zero).const_mul y

/-- The second derivative of a function on the line. -/
theorem secondDerivInChart_apply {F : ℝ → ℝ} {x : ℝ} (hF : DifferentiableAt ℝ (fderiv ℝ F) x)
    (v w : ℝ) : secondDerivInChart 𝓘(ℝ, ℝ) F x v w = deriv (deriv F) x * (v * w) := by
  have h1 : HasDerivAt (deriv F) (fderiv ℝ (fderiv ℝ F) x 1 1) x :=
    (hF.hasFDerivAt.clm_apply (hasFDerivAt_const (1 : ℝ) x)).hasDerivAt.congr_deriv (by simp)
  have h2 (L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) : L v w = L 1 1 * (v * w) := by
    have h4 : L v = v • L 1 := by rw [← map_smul, smul_eq_mul, mul_one]
    have h5 : L 1 w = w • L 1 1 := by rw [← map_smul, smul_eq_mul, mul_one]
    rw [h4, smul_apply, h5, smul_eq_mul, smul_eq_mul]
    ring
  simp only [secondDerivInChart, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, Function.comp_id, id]
  rw [h1.deriv]
  exact h2 _

/-- The Morse index of a function on the line is `1` where its second derivative is negative, and
`0` elsewhere. -/
theorem morseIndex_eq {F : ℝ → ℝ} {x : ℝ} (hF : DifferentiableAt ℝ (fderiv ℝ F) x) :
    morseIndex 𝓘(ℝ, ℝ) F x = if deriv (deriv F) x < 0 then 1 else 0 := by
  split_ifs with h
  · refine IsGreatest.csSup_eq ⟨⟨⊤, by rw [finrank_top, Module.finrank_self], fun v _ hv => ?_⟩, ?_⟩
    · rw [secondDerivInChart_apply hF]
      exact mul_neg_of_neg_of_pos h (mul_self_pos.2 hv)
    · rintro n ⟨V, rfl, -⟩
      exact (Submodule.finrank_le V).trans (Module.finrank_self ℝ).le
  · refine IsGreatest.csSup_eq ⟨⟨⊥, finrank_bot ℝ ℝ, fun v hv h => (h hv).elim⟩, ?_⟩
    rintro n ⟨V, rfl, hV⟩
    have : V = ⊥ := (Submodule.eq_bot_iff V).2 fun v hv => by
      by_contra hne
      have h1 := hV v hv hne
      rw [secondDerivInChart_apply hF] at h1
      exact h1.not_ge (mul_nonneg (not_lt.1 h) (mul_self_nonneg v))
    exact (this ▸ finrank_bot ℝ ℝ).le

/-- A local minimum of a smooth function on the line has Morse index `0`. -/
theorem morseIndex_eq_zero_of_isLocalMin {F : ℝ → ℝ} {x : ℝ} (hF : ContDiffAt ℝ ∞ F x)
    (h : IsLocalMin F x) : morseIndex 𝓘(ℝ, ℝ) F x = 0 := by
  refine (morseIndex_eq ((hF.fderiv_right (m := 1) (by norm_cast)).differentiableAt
    one_ne_zero)).trans (if_neg fun h1 => ?_)
  have h2 : F =ᶠ[𝓝 x] fun _ => F x := by
    filter_upwards [h, isLocalMax_of_deriv_deriv_neg h1 h.deriv_eq_zero hF.continuousAt] with y hy
      hy'
    exact le_antisymm hy' hy
  rw [h2.deriv.deriv_eq] at h1
  simp at h1

/-- The second derivative at `0` of a function with `F' = σ x k(x)` near `0` is `σ k(0)`. -/
theorem deriv_deriv_eq {F k : ℝ → ℝ} {r σ : ℝ} (hr : 0 < r) (hk : DifferentiableAt ℝ k 0)
    (hF : ∀ x ∈ Ioo (-r) r, HasDerivAt F (σ * (x * k x)) x) :
    DifferentiableAt ℝ (fderiv ℝ F) 0 ∧ deriv (deriv F) 0 = σ * k 0 := by
  have hd : HasDerivAt (fun y => σ * (y * k y)) (σ * k 0) 0 :=
    (((hasDerivAt_id (0 : ℝ)).mul hk.hasDerivAt).const_mul σ).congr_deriv (by simp)
  have hI := Ioo_mem_nhds (neg_lt_zero.2 hr) hr
  refine ⟨(hd.smul_const (1 : ℝ →L[ℝ] ℝ)).differentiableAt.congr_of_eventuallyEq ?_,
    (hd.congr_of_eventuallyEq ?_).deriv⟩
  · filter_upwards [hI] with y hy
    rw [(hF y hy).hasFDerivAt.fderiv]
    exact ContinuousLinearMap.ext_ring (by simp)
  · filter_upwards [hI] with y hy
    exact (hF y hy).deriv

/-- A function whose only critical point in `K` is `0` is Morse–Smale on `K` for a field `w` that is
linear near `0` and points away from `0`, or towards `0`, everywhere. -/
theorem isMorseSmaleOn {F k w : ℝ → ℝ} {r σ : ℝ} (hr : 0 < r) (hσ : σ = 1 ∨ σ = -1)
    (hk : DifferentiableAt ℝ k 0) (hk0 : k 0 ≠ 0)
    (hF : ∀ x ∈ Ioo (-r) r, HasDerivAt F (σ * (x * k x)) x) (hw : ∀ x ∈ Ioo (-r) r, w x = σ * x)
    (hw' : ∀ x, 0 ≤ σ * (w x * x)) {K : Set ℝ}
    (hK : ∀ p ∈ K, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) F p = 0 → p = 0) :
    IsMorseSmaleOn 𝓘(ℝ, ℝ) K F fun x : ℝ => (w x : ℝ) := by
  have h0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  refine ⟨fun p hp hc => ?_, fun p hp q hq hpc hqc y _ hyp hyq => ?_⟩
  · obtain rfl := hK p hp hc
    intro a b hab
    obtain ⟨hd, hd0⟩ := deriv_deriv_eq hr hk hF
    have h : deriv (deriv F) 0 * (a * 1) = deriv (deriv F) 0 * (b * 1) :=
      (secondDerivInChart_apply hd a 1).symm.trans
        ((congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) hab).trans (secondDerivInChart_apply hd b 1))
    simpa [hd0, h0, hk0] using h
  · obtain rfl := hK p hp hpc
    obtain rfl := hK q hq hqc
    have hspan : ∀ {A : Set ℝ}, A ∈ 𝓝 (0 : ℝ) →
        Submodule.span ℝ (chartTangentCone 𝓘(ℝ, ℝ) A 0) = ⊤ := fun {A} hA => by
      simp only [chartTangentCone, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
        PartialEquiv.refl_coe, PartialEquiv.refl_target, preimage_id, inter_univ, id]
      rw [tangentConeAt_of_mem_nhds hA]
      exact Submodule.span_univ
    have hI : Ioo (-r) r ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (neg_lt_zero.2 hr) hr
    rcases hσ with rfl | rfl
    · obtain rfl := eq_zero_of_mem_stable (fun x => by simpa using hw' x) hyq
      rw [hspan (mem_of_superset hI (subset_unstable fun x hx => by simpa using hw x hx)),
        top_sup_eq]
    · obtain rfl := eq_zero_of_mem_unstable (fun x => by simpa using hw' x) hyp
      rw [hspan (mem_of_superset hI (subset_stable fun x hx => by simpa using hw x hx)),
        sup_top_eq]

/-- The differential of a function on the line. -/
theorem mfderiv_apply {F : ℝ → ℝ} {F' x : ℝ} (h : HasDerivAt F F' x) (a : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) F x a = F' * a := by
  have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) F x = fderiv ℝ F x := mfderiv_eq_fderiv
  rw [h1, h.hasFDerivAt.fderiv]
  exact mul_comm a _

/-- A function on `(-1, 1)` with `F' = σ x k(x)`, where `σ = ±1` and `k` is positive, has no
critical point other than `0`. -/
theorem eq_zero_of_mfderiv_eq_zero {F k : ℝ → ℝ} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hpos : ∀ x ∈ Ioo (-1 : ℝ) 1, 0 < k x)
    (hF : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt F (σ * (x * k x)) x) {x : ℝ} (hx : x ∈ Ioo (-1) 1)
    (h : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) F x = 0) : x = 0 := by
  have h1 := mfderiv_apply (hF x hx) 1
  rw [h] at h1
  have h2 : σ * (x * k x) * 1 = 0 := h1.symm
  have h0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  simpa [h0, (hpos x hx).ne'] using h2

/-- A function on `(-1, 1)` with `F' = σ x k(x)` is smooth if `k` is. -/
theorem contDiffOn_of_hasDerivAt {F k : ℝ → ℝ} {σ : ℝ} (hk : ContDiffOn ℝ ∞ k (Ioo (-1) 1))
    (hF : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt F (σ * (x * k x)) x) : ContDiffOn ℝ ∞ F (Ioo (-1) 1) :=
  (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo).2
    ⟨fun x hx => (hF x hx).differentiableAt.differentiableWithinAt,
      (contDiffOn_const.mul (contDiffOn_id.mul hk)).congr fun x hx => (hF x hx).deriv⟩

/-- A function on `(-1, 1)` with `F' = σ x k(x)`, where `σ = ±1` and `k` is positive, is Morse–Smale
for some Riemannian metric. Its gradient `w` points away from `0` if `σ = 1`, and towards `0` if
`σ = -1`. -/
theorem exists_gradient {F k : ℝ → ℝ} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hk : ContDiffOn ℝ ∞ k (Ioo (-1) 1)) (hpos : ∀ x ∈ Ioo (-1 : ℝ) 1, 0 < k x)
    (hF : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt F (σ * (x * k x)) x) :
    ∃ (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℝ) ∞ ℝ fun x : ℝ => TangentSpace 𝓘(ℝ, ℝ) x)
      (w : ℝ → ℝ),
      (∀ x ∈ Ioo (-1 : ℝ) 1, ∀ a, g.inner x (w x) a = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) F x a) ∧
      (∀ K ⊆ Ioo (-1 : ℝ) 1, IsMorseSmaleOn 𝓘(ℝ, ℝ) K F fun x : ℝ => (w x : ℝ)) ∧
      ∀ x ∈ Ioo (-1 : ℝ) 1, x ≠ 0 → 0 < σ * (w x * x) := by
  obtain ⟨ρ, hρ, hρ0, hρk⟩ := exists_pos_eventuallyEq one_pos hk hpos
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  let q : ℝ → ℝ := fun x => by
    classical exact if x ∈ Ioo (-1 : ℝ) 1 then k x / ρ x else 1
  have hq : ∀ x ∈ Ioo (-1 : ℝ) 1, q x = k x / ρ x := fun x hx => if_pos hx
  have hq0 : ∀ x, 0 < q x := fun x => by
    by_cases hx : x ∈ Ioo (-1 : ℝ) 1
    · exact hq x hx ▸ div_pos (hpos x hx) (hρ0 x)
    · exact one_pos.trans_eq (if_neg hx).symm
  refine ⟨metric ρ hρ hρ0, fun x => σ * (x * q x), fun x hx a => ?_, fun K hK => ?_,
    fun x _ hx0 => ?_⟩
  · have key : ∀ b : ℝ, ρ x * (σ * (x * q x) * b) = σ * (x * k x) * b := fun b => by
      have := (hρ0 x).ne'
      rw [hq x hx]
      field_simp
    exact (metric_inner ρ hρ hρ0 x _ a).trans ((key a).trans (mfderiv_apply (hF x hx) a).symm)
  · refine isMorseSmaleOn (r := 1 / 3) (k := k) (by norm_num) hσ
      ((hk.contDiffAt (Ioo_mem_nhds (by norm_num) one_pos)).differentiableAt (by simp))
      (hpos 0 ⟨by norm_num, one_pos⟩).ne'
      (fun x hx => hF x ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      (fun x hx => ?_) (fun x => ?_) fun p hp hc =>
        eq_zero_of_mfderiv_eq_zero hσ hpos hF (hK hp) hc
    · have hx1 : x ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      rw [hq x hx1, hρk x hx, div_self (hpos x hx1).ne', mul_one]
    · calc (0 : ℝ) ≤ σ * σ * (q x * (x * x)) := by
            rw [hσ2, one_mul]
            exact mul_nonneg (hq0 x).le (mul_self_nonneg x)
        _ = _ := by ring
  · calc (0 : ℝ) < σ * σ * (q x * (x * x)) := by
          rw [hσ2, one_mul]
          exact mul_pos (hq0 x) (mul_self_pos.2 hx0)
      _ = _ := by ring

end ComplementaryLemmas.Line
