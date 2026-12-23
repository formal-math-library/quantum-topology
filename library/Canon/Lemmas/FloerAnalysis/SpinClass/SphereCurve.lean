/-
Integral curves and round caps of the three-sphere in ambient coordinates.
-/
import Canon.HeegaardFloer.SpinClass
import Canon.Lemmas.FloerAnalysis.SpinClass.SphereVectorField
import Canon.Lemmas.Manifold.SphereBall
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Geometry.Manifold.IntegralCurve.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Curves and caps on the three-sphere

A curve of the sphere whose velocity in `ℝ⁴` is `V` is an integral curve of the field of `V`, and
conversely.  A cap `⟪v, q⟫ ≤ c < 1` is a closed ball of a stereographic chart.  A solution of
`x' = k x` vanishes everywhere as soon as it vanishes once.

## Main results

* `FloerAnalysis.SphereVectorField.isMIntegralCurve_iff`: velocities in `ℝ⁴`.
* `FloerAnalysis.SphereVectorField.isChartBall_cap`: caps are chart balls.
* `FloerAnalysis.LinearEquation.eq_zero`, `FloerAnalysis.LinearEquation.neg_of_neg`,
  `FloerAnalysis.LinearEquation.eq_zero_of_tendsto_atTop`: the equation `x' = k x`.
-/

open scoped Manifold ContDiff Topology InnerProductSpace
open Set Metric Manifold Module Filter

noncomputable section

namespace FloerAnalysis

namespace SphereVectorField

/-- Euclidean four-space. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere of `ℝ⁴`. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {V : E4 → E4}
  (hV : ∀ q : S3,
    (q : E4) 0 * V q 0 + (q : E4) 1 * V q 1 + (q : E4) 2 * V q 2 + (q : E4) 3 * V q 3 = 0)

include hV in
/-- An integral curve of the field has, in `ℝ⁴`, the velocity `V`. -/
theorem hasDerivAt_coe {γ : ℝ → S3} (hγ : IsMIntegralCurve γ (field V)) (t : ℝ) :
    HasDerivAt (fun t => (γ t : E4)) (V (γ t)) t := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  have h := ((contMDiff_coe_sphere (n := 3) (m := ∞) (γ t)).mdifferentiableAt
    (by simp)).hasMFDerivAt.comp t (hγ t)
  let L : ℝ →L[ℝ] E4 :=
    (mfderiv (𝓡 3) 𝓘(ℝ, E4) (Subtype.val : S3 → E4) (γ t)).comp
      ((1 : ℝ →L[ℝ] ℝ).smulRight (field V (γ t)))
  have h' : HasFDerivAt (fun t => (γ t : E4)) L t := hasMFDerivAt_iff_hasFDerivAt.1 h
  refine h'.hasDerivAt.congr_deriv ?_
  rw [← mvfderiv_coe_field hV (γ t)]
  show mvfderiv (𝓡 3) (Subtype.val : S3 → E4) (γ t) ((1 : ℝ) • field V (γ t)) = _
  rw [one_smul]

include hV in
/-- A curve with velocity `V` in `ℝ⁴` is an integral curve of the field. -/
theorem isMIntegralCurve_of_hasDerivAt (hc : Continuous V) {γ : ℝ → S3}
    (hd : ∀ t, HasDerivAt (fun t => (γ t : E4)) (V (γ t)) t) :
    IsMIntegralCurve γ (field V) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  have hcd : ContDiff ℝ 1 fun t => (γ t : E4) :=
    contDiff_one_iff_deriv.2 ⟨fun t => (hd t).differentiableAt, by
      rw [funext fun t => (hd t).deriv]
      exact hc.comp (continuous_iff_continuousAt.2 fun t => (hd t).continuousAt)⟩
  have hcm : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) 1 γ :=
    hcd.contMDiff.codRestrict_sphere fun t => (γ t).2
  intro t
  have hh := (hcm t).mdifferentiableAt (by simp)
  refine hh.hasMFDerivAt.congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
  refine injective_mvfderiv_coe_sphere_three (γ t) ?_
  refine Eq.trans ?_ ((mvfderiv_coe_field hV (γ t)).symm.trans
    (congrArg (mvfderiv (𝓡 3) (Subtype.val : S3 → E4) (γ t)) (one_smul ℝ (field V (γ t))).symm))
  have hcomp := mfderiv_comp t ((contMDiff_coe_sphere (γ t)).mdifferentiableAt one_ne_zero) hh
  rw [← (hd t).deriv]
  have h2 := congrArg (fun L => L (1 : ℝ)) hcomp
  rw [mfderiv_eq_fderiv] at h2
  exact h2.symm

/-- A closed cap that misses the point `v` is a closed ball of a chart. -/
theorem isChartBall_cap (v : S3) {c : ℝ} (hc₀ : -1 < c) (hc : c < 1) :
    HeegaardFloer.IsGeneratorSpinClass.IsChartBall {q : S3 | ⟪(v : E4), (q : E4)⟫_ℝ ≤ c} := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  set e := stereographic' 3 v
  set U := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 3
    (ne_zero_of_mem_unit_sphere v)).repr
  have hne : ∀ q : S3, q ≠ v → ⟪(v : E4), (q : E4)⟫_ℝ ≠ 1 := fun q hq h => by
    rw [inner_eq_one_iff_of_norm_eq_one (norm_eq_of_mem_sphere _) (norm_eq_of_mem_sphere _)] at h
    exact hq (Subtype.ext h).symm
  have hle : ∀ q : S3, ⟪(v : E4), (q : E4)⟫_ℝ ≤ 1 := fun q => by
    simpa [norm_eq_of_mem_sphere v, norm_eq_of_mem_sphere q] using
      real_inner_le_norm (v : E4) (q : E4)
  have hnorm : ∀ q : S3, q ≠ v →
      ‖e q‖ ^ 2 * (1 - ⟪(v : E4), (q : E4)⟫_ℝ) = 4 * (1 + ⟪(v : E4), (q : E4)⟫_ℝ) := by
    intro q hq
    have he : e q = U (stereoToFun (v : E4) q) := rfl
    rw [he, LinearIsometryEquiv.norm_map, stereoToFun_apply, norm_smul, mul_pow]
    have hP : ‖(ℝ ∙ (v : E4))ᗮ.orthogonalProjectionOnto (q : E4)‖ ^ 2 =
        1 - ⟪(v : E4), (q : E4)⟫_ℝ ^ 2 := by
      have h1 := Submodule.norm_sq_eq_add_norm_sq_projection (q : E4) (ℝ ∙ (v : E4))
      have h2 : ‖(ℝ ∙ (v : E4)).orthogonalProjectionOnto (q : E4)‖ =
          |⟪(v : E4), (q : E4)⟫_ℝ| := by
        rw [← Submodule.norm_coe, Submodule.coe_orthogonalProjectionOnto_apply,
          Submodule.starProjection_singleton, norm_smul, norm_eq_of_mem_sphere v]
        simp
      rw [h2, sq_abs, norm_eq_of_mem_sphere q] at h1
      linarith
    have h0 : (1 : ℝ) - ⟪(v : E4), (q : E4)⟫_ℝ ≠ 0 := sub_ne_zero.2 (hne q hq).symm
    rw [hP, innerSL_apply_apply, Real.norm_eq_abs, sq_abs]
    field_simp
    ring
  refine ⟨e, IsManifold.subset_maximalAtlas ⟨v, rfl⟩, 0, √(4 * (1 + c) / (1 - c)),
    Real.sqrt_pos.2 (by have := sub_pos.2 hc; have : (0 : ℝ) < 1 + c := by linarith
                        positivity), ?_, ?_⟩
  · show _ ⊆ (stereographic' 3 v).target
    rw [stereographic'_target]
    exact subset_univ _
  · have hR : (√(4 * (1 + c) / (1 - c))) ^ 2 = 4 * (1 + c) / (1 - c) :=
      Real.sq_sqrt (div_nonneg (by linarith) (by linarith))
    ext q
    constructor
    · intro hq
      have hq' : q ≠ v := by
        rintro rfl
        have h1 : ⟪(q : E4), (q : E4)⟫_ℝ = 1 := by
          rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere q, one_pow]
        have h2 : ⟪(q : E4), (q : E4)⟫_ℝ ≤ c := hq
        linarith
      have hsrc : q ∈ e.source := by
        show q ∈ (stereographic' 3 v).source
        rw [stereographic'_source]
        exact hq'
      refine ⟨e q, mem_closedBall_zero_iff.2 (Real.le_sqrt_of_sq_le ?_), e.left_inv hsrc⟩
      have h := hnorm q hq'
      have hq2 : ⟪(v : E4), (q : E4)⟫_ℝ ≤ c := hq
      rw [le_div_iff₀ (by linarith)]
      nlinarith [sq_nonneg ‖e q‖]
    · rintro ⟨y, hy, rfl⟩
      have hy' : y ∈ e.target := by
        show y ∈ (stereographic' 3 v).target
        rw [stereographic'_target]; exact mem_univ y
      have hsrc : e.symm y ∈ (stereographic' 3 v).source := e.map_target hy'
      rw [stereographic'_source] at hsrc
      have h := hnorm _ hsrc
      rw [e.right_inv hy'] at h
      have hb : ‖y‖ ^ 2 ≤ 4 * (1 + c) / (1 - c) :=
        hR ▸ pow_le_pow_left₀ (norm_nonneg y) (mem_closedBall_zero_iff.1 hy) 2
      rw [le_div_iff₀ (by linarith)] at hb
      show ⟪(v : E4), (e.symm y : E4)⟫_ℝ ≤ c
      have := hle (e.symm y)
      nlinarith [mul_le_mul_of_nonneg_right hb (sub_nonneg.2 this)]

end SphereVectorField

namespace LinearEquation

variable {x k : ℝ → ℝ}

/-- The product of a solution of `x' = k x` with the inverse exponential of a primitive of `k`
is constant. -/
theorem exists_eq_mul_exp (hk : Continuous k) (hx : ∀ t, HasDerivAt x (k t * x t) t) :
    ∃ g : ℝ → ℝ, ∀ t, x t = x 0 * Real.exp (g t) := by
  refine ⟨fun t => ∫ s in (0 : ℝ)..t, k s, fun t => ?_⟩
  have h : ∀ t, HasDerivAt (fun t => x t * Real.exp (-∫ s in (0 : ℝ)..t, k s)) 0 t := fun t => by
    have := (hx t).mul ((hk.integral_hasStrictDerivAt 0 t).hasDerivAt.neg.exp)
    exact this.congr_deriv (by ring)
  have h0 := is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) t 0
  simp only [intervalIntegral.integral_same, neg_zero, Real.exp_zero, mul_one] at h0
  rw [← h0, mul_assoc, ← Real.exp_add]
  simp

/-- A solution that vanishes once vanishes always. -/
theorem eq_zero (hk : Continuous k) (hx : ∀ t, HasDerivAt x (k t * x t) t) {t₀ : ℝ}
    (h : x t₀ = 0) (t : ℝ) : x t = 0 := by
  obtain ⟨g, hg⟩ := exists_eq_mul_exp hk hx
  have := (hg t₀).symm.trans h
  rcases mul_eq_zero.1 this with h0 | h0
  · rw [hg, h0, zero_mul]
  · exact absurd h0 (Real.exp_pos _).ne'

/-- A solution that is negative once is negative always. -/
theorem neg_of_neg (hk : Continuous k) (hx : ∀ t, HasDerivAt x (k t * x t) t) {t₀ : ℝ}
    (h : x t₀ < 0) (t : ℝ) : x t < 0 := by
  obtain ⟨g, hg⟩ := exists_eq_mul_exp hk hx
  have h0 : x 0 < 0 := by
    rw [hg] at h
    rcases lt_or_ge (x 0) 0 with h' | h'
    · exact h'
    · nlinarith [Real.exp_pos (g t₀), mul_nonneg h' (Real.exp_pos (g t₀)).le]
  rw [hg]
  exact mul_neg_of_neg_of_pos h0 (Real.exp_pos _)

/-- A solution that tends to zero while the coefficient is not negative is zero. -/
theorem eq_zero_of_tendsto_atTop (hk : Continuous k) (hx : ∀ t, HasDerivAt x (k t * x t) t)
    (h : Tendsto x atTop (𝓝 0)) (hpos : ∀ᶠ t in atTop, 0 ≤ k t) (t : ℝ) : x t = 0 := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 hpos
  have hmono : MonotoneOn (fun t => x t ^ 2) (Ici T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici T)
      (f' := fun t => 2 * k t * x t ^ 2)
      (fun t _ => ((hx t).pow 2).continuousAt.continuousWithinAt)
      (fun t _ => (((hx t).pow 2).congr_deriv (by simp; ring)).hasDerivWithinAt) fun t ht => ?_
    rw [interior_Ici] at ht
    exact mul_nonneg (mul_nonneg zero_le_two (hT t ht.le)) (sq_nonneg _)
  have hlim : Tendsto (fun t => x t ^ 2) atTop (𝓝 0) := by simpa using h.pow 2
  have hle : x T ^ 2 ≤ 0 :=
    ge_of_tendsto hlim ((eventually_ge_atTop T).mono fun s hs => hmono self_mem_Ici hs hs)
  exact eq_zero hk hx (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm hle (sq_nonneg _))) t

/-- A solution that tends to zero backwards while the coefficient is not positive is zero. -/
theorem eq_zero_of_tendsto_atBot (hk : Continuous k) (hx : ∀ t, HasDerivAt x (k t * x t) t)
    (h : Tendsto x atBot (𝓝 0)) (hneg : ∀ᶠ t in atBot, k t ≤ 0) (t : ℝ) : x t = 0 := by
  have h' := eq_zero_of_tendsto_atTop (x := fun s => x (-s)) (k := fun s => -k (-s))
    (hk.comp continuous_neg).neg
    (fun s => ((hx (-s)).comp s (hasDerivAt_neg s)).congr_deriv (by ring))
    (h.comp tendsto_neg_atTop_atBot)
    ((tendsto_neg_atTop_atBot.eventually hneg).mono fun s hs => neg_nonneg.2 hs) (-t)
  simpa using h'

end LinearEquation

end FloerAnalysis
