/-
Graphs over the two-sphere that are not smooth.
-/
import Canon.Lemmas.Analysis.MulAbs
import Canon.SymplecticKhovanov.Invariant.SpherePower
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Graphs over the two-sphere that are not smooth

The projection from the graph of `x₀ |x₀|` over the unit sphere of `ℝ³` to the sphere, and its
inverse, are restrictions of once continuously differentiable maps.  The graph is not diffeomorphic
to the two-sphere nevertheless: the smooth curves on it do not cross the equator.

## Main results

* `ComplementaryLemmas.SphereGraph.not_isSpherePower_graph`: the graph of a function of the height is no
  smooth sphere if smooth curves on the graph of the function pass through the origin with velocity
  zero.
* `ComplementaryLemmas.SphereGraph.not_isSpherePower_mul_abs`: the case of `t |t|`.
-/

open Set Metric SymplecticKhovanov
open scoped ContDiff RealInnerProductSpace

namespace ComplementaryLemmas.SphereGraph

/-- A smooth curve on the graph of `t |t|` passes through the origin with velocity zero. -/
theorem deriv_eq_zero_of_mul_abs {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (h0 : a 0 = 0)
    (h : ContDiff ℝ ∞ fun t => a t * |a t|) :
    deriv a 0 = 0 ∧ deriv (fun t => a t * |a t|) 0 = 0 := by
  have hd : ∀ t, HasDerivAt a (deriv a t) t := fun t =>
    (ha.differentiable (by simp) t).hasDerivAt
  have h1 : deriv (fun t => a t * |a t|) = fun t => 2 * |a t| * deriv a t := funext fun t =>
    ((Real.hasDerivAt_mul_abs (a t)).comp t (hd t)).deriv
  refine ⟨by_contra fun hne => hne ?_, by simp [h1, h0]⟩
  have h2 : DifferentiableAt ℝ (fun t => 2 * |a t| * deriv a t) 0 := by
    rw [← h1]
    exact (contDiff_infty_iff_deriv.1 h).2.differentiable (by simp) 0
  have h3 : DifferentiableAt ℝ (deriv a) 0 :=
    (contDiff_infty_iff_deriv.1 ha).2.differentiable (by simp) 0
  have h4 : DifferentiableAt ℝ (fun t => |a t|) 0 := by
    refine ((h2.div h3 hne).const_mul (1 / 2)).congr_of_eventuallyEq ?_
    filter_upwards [h3.continuousAt.eventually_ne hne] with t ht
    simp only [Pi.div_apply]
    field_simp
  have h5 : IsLocalMin (fun t => |a t|) 0 := .of_forall fun t => by simp [h0]
  have h6 := h4.hasDerivAt
  rw [h5.deriv_eq_zero, hasDerivAt_iff_isLittleO] at h6
  refine (hd 0).unique (hasDerivAt_iff_isLittleO.2 ?_)
  refine Asymptotics.isLittleO_norm_left.1 ((Asymptotics.isLittleO_norm_left.2 h6).congr_left
    fun t => ?_)
  simp [h0]

/-- The graph over the sphere of a function `s` of the height is no smooth sphere if smooth curves
on the graph of `s` pass through the origin with velocity zero. -/
theorem not_isSpherePower_graph {s : ℝ → ℝ} (h0 : s 0 = 0)
    (hs : ∀ a : ℝ → ℝ, ContDiff ℝ ∞ a → a 0 = 0 → ContDiff ℝ ∞ (fun t => s (a t)) →
      deriv a 0 = 0 ∧ deriv (fun t => s (a t)) 0 = 0) :
    ¬ IsSpherePower 1 ((fun x : EuclideanSpace ℝ (Fin 3) => (x, s (x 0))) '' sphere 0 1) := by
  rintro ⟨f, g, hf, hg, hb, hgf, -⟩
  -- a point of the sphere that goes to the equator
  obtain ⟨w, hw, hwz⟩ := hb.surjOn
    (show (EuclideanSpace.single (1 : Fin 3) (1 : ℝ), (0 : ℝ)) ∈ _ from
      ⟨EuclideanSpace.single 1 1, by simp, by simp [h0]⟩)
  have hw1 : ‖w 0‖ = 1 := mem_sphere_zero_iff_norm.1 (hw 0 trivial)
  -- the differential of the map from the sphere
  let F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) × ℝ := fun x => f fun _ => x
  have hF : ContDiff ℝ ∞ F := hf.comp (contDiff_pi.2 fun _ => contDiff_id)
  have hFw : F (w 0) = (EuclideanSpace.single 1 1, 0) :=
    (congrArg f (funext fun i => congrArg w (Subsingleton.elim 0 i))).trans hwz
  have hG : Differentiable ℝ fun q => g q 0 :=
    ((contDiff_apply ℝ _ (0 : Fin 1)).comp hg).differentiable (by simp)
  have key : ∀ u : EuclideanSpace ℝ (Fin 3), ⟪w 0, u⟫ = 0 → (fderiv ℝ F (w 0) u).1 2 = 0 →
      u = 0 := by
    refine fun u hu h2 => by_contra fun hne => hne ?_
    have hr : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hne
    -- a curve on the sphere with the velocity `u`
    let c : ℝ → EuclideanSpace ℝ (Fin 3) := fun t =>
      Real.cos (‖u‖ * t) • w 0 + (Real.sin (‖u‖ * t) / ‖u‖) • u
    have hc : ContDiff ℝ ∞ c := by fun_prop
    have hc0 : c 0 = w 0 := by simp [c]
    have hcd : HasDerivAt c u 0 := by
      have h := (hasDerivAt_id (0 : ℝ)).const_mul ‖u‖
      have h3 := ((Real.hasDerivAt_cos _).comp (0 : ℝ) h).smul_const (w 0)
      have h4 := (((Real.hasDerivAt_sin _).comp (0 : ℝ) h).div_const ‖u‖).smul_const u
      simpa [hr] using h3.fun_add h4
    have hcs : ∀ t, c t ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun t => by
      have h : ‖c t‖ ^ 2 = 1 := by
        rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, hu, norm_smul,
          norm_smul, hw1, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_pow, sq_abs, sq_abs,
          div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hr)]
        linarith [Real.sin_sq_add_cos_sq (‖u‖ * t)]
      rw [mem_sphere_zero_iff_norm]
      nlinarith [norm_nonneg (c t)]
    have hq : HasDerivAt (fun t => F (c t)) (fderiv ℝ F (w 0) u) 0 :=
      ((hF.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt_of_eq 0 hcd hc0.symm
    have hq1 : ∀ i, HasDerivAt (fun t => (F (c t)).1 i) ((fderiv ℝ F (w 0) u).1 i) 0 := fun i =>
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).comp
        (ContinuousLinearMap.fst ℝ _ ℝ)).hasFDerivAt.comp_hasDerivAt 0 hq
    have hq2 : HasDerivAt (fun t => (F (c t)).2) (fderiv ℝ F (w 0) u).2 0 :=
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).hasFDerivAt.comp_hasDerivAt 0 hq
    have hm : ∀ t, ‖(F (c t)).1‖ = 1 ∧ (F (c t)).2 = s ((F (c t)).1 0) := fun t => by
      obtain ⟨x, hx, hxe⟩ := hb.mapsTo (show (fun _ => c t) ∈ _ from fun _ _ => hcs t)
      change _ = F (c t) at hxe
      rw [← hxe]
      exact ⟨mem_sphere_zero_iff_norm.1 hx, rfl⟩
    -- the image of `u` vanishes
    have he : (fun t => s ((F (c t)).1 0)) = fun t => (F (c t)).2 := funext fun t => (hm t).2.symm
    have h3 := hs (fun t => (F (c t)).1 0)
      ((EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp
        (contDiff_fst.comp (hF.comp hc))) (by simp [hc0, hFw])
      (he ▸ contDiff_snd.comp (hF.comp hc))
    have h4 : (fderiv ℝ F (w 0) u).1 1 = 0 := by
      refine IsLocalMax.hasDerivAt_eq_zero (.of_forall fun t => ?_) (hq1 1)
      change (F (c t)).1 1 ≤ (F (c 0)).1 1
      refine ((le_abs_self _).trans (PiLp.norm_apply_le (F (c t)).1 1)).trans ?_
      simp [(hm t).1, hc0, hFw]
    have h5 : fderiv ℝ F (w 0) u = 0 := by
      refine Prod.ext (PiLp.ext fun i => ?_) ?_
      · fin_cases i
        · exact (hq1 0).deriv.symm.trans h3.1
        · exact h4
        · exact h2
      · exact hq2.deriv.symm.trans (he ▸ h3.2)
    have h6 := (hG (F (c 0))).hasFDerivAt.comp_hasDerivAt 0 hq
    rw [h5, map_zero] at h6
    exact hcd.unique (h6.congr_of_eventuallyEq (.of_forall fun t =>
      (congrFun (hgf (show (fun _ => c t) ∈ _ from fun _ _ => hcs t)) 0).symm))
  -- it is injective on a plane and has its values in a line
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := (ℝ ∙ w 0)ᗮ
  let Φ : K →ₗ[ℝ] ℝ := ((EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).comp
    ((ContinuousLinearMap.fst ℝ _ ℝ).comp (fderiv ℝ F (w 0)))).toLinearMap.comp K.subtype
  have h1 := LinearMap.finrank_le_finrank_of_injective (f := Φ)
    ((injective_iff_map_eq_zero Φ).2 fun u hu => Subtype.ext (key u
      (Submodule.mem_orthogonal_singleton_iff_inner_right.1 u.2) hu))
  have h2 := (ℝ ∙ w 0).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton (norm_ne_zero_iff.1 (hw1 ▸ one_ne_zero)),
    finrank_euclideanSpace_fin] at h2
  rw [Module.finrank_self] at h1
  change 1 + Module.finrank ℝ K = 3 at h2
  omega

/-- The graph of `x₀ |x₀|` over the sphere is no smooth sphere. -/
theorem not_isSpherePower_mul_abs :
    ¬ IsSpherePower 1 ((fun x : EuclideanSpace ℝ (Fin 3) => (x, x 0 * |x 0|)) '' sphere 0 1) :=
  not_isSpherePower_graph (s := fun t => t * |t|) (by simp) fun _ => deriv_eq_zero_of_mul_abs

end ComplementaryLemmas.SphereGraph
