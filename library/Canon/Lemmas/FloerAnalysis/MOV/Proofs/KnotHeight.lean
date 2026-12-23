/-
Functions on a three-manifold that rise along the two arcs of a closed curve.
-/
import Canon.Bridge.Proofs.Heegaard.Stable.Joined
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Functions adapted to a closed curve

A closed curve `K` in a three-manifold is fixed.  The smooth functions which have a minimum with
positive second derivative at `K 1`, a maximum with negative second derivative at `K (-1)`, and
whose derivative along `K` has the sign of `sin θ` at `K (exp θ)`, form a convex set.  None of
them has a degenerate critical point on `K`, and membership depends only on the germ along `K`.

## Main definitions

* `FloerAnalysis.IsKnotHeight K f`: the function `f` is adapted to the curve `K` in this sense.

## Main results

* `FloerAnalysis.IsKnotHeight.convexComb`: the adapted functions form a convex set;
* `FloerAnalysis.IsKnotHeight.nondegenerate`: their critical points on the curve are
  non-degenerate.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology Real

namespace FloerAnalysis

open Canon

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The function `f` rises along both arcs of the curve `K` from a minimum at `K 1` to a maximum
at `K (-1)`, at both of which its second derivative is definite. -/
structure IsKnotHeight (K : Circle → M) (f : M → ℝ) : Prop where
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f
  deriv_sign : ∀ θ : ℝ, Real.sin θ ≠ 0 →
    0 < Real.sin θ * deriv (fun s => f (K (Circle.exp s))) θ
  source_critical : IsCriticalPoint (𝓡 3) f (K 1)
  sink_critical : IsCriticalPoint (𝓡 3) f (K (-1))
  source_pos : ∀ v, v ≠ 0 → 0 < chartHessian (𝓡 3) f (K 1) v v
  sink_neg : ∀ v, v ≠ 0 → chartHessian (𝓡 3) f (K (-1)) v v < 0

variable {K : Circle → M} {f g : M → ℝ}

/-- The second derivative at a point is linear in the function. -/
theorem chartHessian_linComb (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) (a b : ℝ) (x : M) (v : EuclideanSpace ℝ (Fin 3)) :
    chartHessian (𝓡 3) (fun y => a * f y + b * g y) x v v =
      a * chartHessian (𝓡 3) f x v v + b * chartHessian (𝓡 3) g x v v := by
  set p := extChartAt (𝓡 3) x x
  have hu : ∀ {u : M → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u →
      ContDiffAt ℝ 2 (u ∘ (extChartAt (𝓡 3) x).symm) p := fun {u} hu => by
    refine contMDiffAt_iff_contDiffAt.1 ?_
    exact ((hu.of_le (WithTop.coe_le_coe.2 le_top)).contMDiffAt).comp p
      ((contMDiffOn_extChartAt_symm (I := 𝓡 3) (n := 2) x).contMDiffAt
        (extChartAt_target_mem_nhds x))
  have hp := hu hf
  have hq := hu hg
  set u := f ∘ (extChartAt (𝓡 3) x).symm
  set w := g ∘ (extChartAt (𝓡 3) x).symm
  have h1 : fderiv ℝ (fun y => a * u y + b * w y) =ᶠ[𝓝 p]
      fun y => a • fderiv ℝ u y + b • fderiv ℝ w y := by
    filter_upwards [hp.eventually (by simp), hq.eventually (by simp)] with y hy hy'
    exact (((hy.differentiableAt (by simp)).hasFDerivAt.const_mul a).add
      ((hy'.differentiableAt (by simp)).hasFDerivAt.const_mul b)).fderiv
  have h2 : HasFDerivAt (fun y => a • fderiv ℝ u y + b • fderiv ℝ w y)
      (a • fderiv ℝ (fderiv ℝ u) p + b • fderiv ℝ (fderiv ℝ w) p) p := (((hp.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)).hasFDerivAt.const_smul
    a).add (((hq.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)).hasFDerivAt.const_smul b)
  show fderiv ℝ (fderiv ℝ fun y => a * u y + b * w y) p v v = _
  rw [h1.fderiv_eq, h2.fderiv]
  simp [chartHessian, u, w, p]

omit [IsManifold (𝓡 3) ∞ M] in
/-- A linear combination of functions critical at a point is critical there. -/
theorem isCriticalPoint_linComb {x : M} (hf : IsCriticalPoint (𝓡 3) f x)
    (hg : IsCriticalPoint (𝓡 3) g x) (a b : ℝ) :
    IsCriticalPoint (𝓡 3) (fun y => a * f y + b * g y) x := by
  have h1 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) f x 0 := hf.2 ▸ hf.1.hasMFDerivAt
  have h2 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) g x 0 := hg.2 ▸ hg.1.hasMFDerivAt
  have h : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => a * f y + b * g y) x 0 := by
    have h' := (h1.const_smul a).add (h2.const_smul b)
    have e : (a • f + b • g) = fun y => a * f y + b * g y := funext fun y => by simp
    rw [e] at h'
    refine h'.congr_mfderiv (ContinuousLinearMap.ext fun v => ?_)
    show a * (0 : ℝ) + b * (0 : ℝ) = 0
    simp
  exact ⟨h.mdifferentiableAt, h.mfderiv⟩

namespace IsKnotHeight

/-- A convex combination of two adapted functions is adapted. -/
theorem convexComb (hK : ContMDiff (𝓡 1) (𝓡 3) ∞ K) (hf : IsKnotHeight K f)
    (hg : IsKnotHeight K g) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsKnotHeight K (fun x => (1 - t) * f x + t * g x) := by
  have hd : ∀ {u : M → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u →
      Differentiable ℝ fun s => u (K (Circle.exp s)) := fun hu =>
    (contMDiff_iff_contDiff.1 (hu.comp (hK.comp contMDiff_circleExp))).differentiable (by simp)
  have key : ∀ {a b : ℝ}, 0 < a → 0 < b → 0 < (1 - t) * a + t * b := fun {a b} ha hb => by
    rcases ht.1.eq_or_lt with rfl | h
    · simpa using ha
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 ht.2) ha.le) (mul_pos h hb)
  refine ⟨(contMDiff_const.mul hf.contMDiff).add (contMDiff_const.mul hg.contMDiff),
    fun θ hθ => ?_, isCriticalPoint_linComb hf.source_critical hg.source_critical _ _,
    isCriticalPoint_linComb hf.sink_critical hg.sink_critical _ _, fun v hv => ?_,
    fun v hv => ?_⟩
  · have h : deriv (fun s => (1 - t) * f (K (Circle.exp s)) + t * g (K (Circle.exp s))) θ =
        (1 - t) * deriv (fun s => f (K (Circle.exp s))) θ +
          t * deriv (fun s => g (K (Circle.exp s))) θ :=
      (((hd hf.contMDiff θ).hasDerivAt.const_mul (1 - t)).add
        ((hd hg.contMDiff θ).hasDerivAt.const_mul t)).deriv
    rw [h, mul_add, mul_left_comm, mul_left_comm (Real.sin θ) t]
    exact key (hf.deriv_sign θ hθ) (hg.deriv_sign θ hθ)
  · rw [chartHessian_linComb hf.contMDiff hg.contMDiff]
    exact key (hf.source_pos v hv) (hg.source_pos v hv)
  · rw [chartHessian_linComb hf.contMDiff hg.contMDiff]
    have := key (neg_pos.2 (hf.sink_neg v hv)) (neg_pos.2 (hg.sink_neg v hv))
    rw [mul_neg, mul_neg, ← neg_add, neg_pos] at this
    exact this

omit [IsManifold (𝓡 3) ∞ M] in
/-- A function with the germ of an adapted one along the curve is adapted. -/
theorem congr_germ (hK : Continuous K) (hf : IsKnotHeight K f)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) (h : ∀ z, g =ᶠ[𝓝 (K z)] f) : IsKnotHeight K g := by
  refine ⟨hg, fun θ hθ => ?_, (isCriticalPoint_iff_of_eventuallyEq (h 1)).2 hf.source_critical,
    (isCriticalPoint_iff_of_eventuallyEq (h (-1))).2 hf.sink_critical, fun v hv => ?_,
    fun v hv => ?_⟩
  · have hev : (fun s => g (K (Circle.exp s))) =ᶠ[𝓝 θ] fun s => f (K (Circle.exp s)) :=
      ((hK.comp Circle.exp.continuous).tendsto θ).eventually (h (Circle.exp θ))
    rw [hev.deriv_eq]
    exact hf.deriv_sign θ hθ
  · rw [chartHessian_congr_of_eventuallyEq (h 1)]
    exact hf.source_pos v hv
  · rw [chartHessian_congr_of_eventuallyEq (h (-1))]
    exact hf.sink_neg v hv

omit [IsManifold (𝓡 3) ∞ M] in
/-- The only critical points of an adapted function on the curve are its two ends. -/
theorem eq_or_eq_of_isCriticalPoint (hK : ContMDiff (𝓡 1) (𝓡 3) ∞ K) (hf : IsKnotHeight K f)
    {z : Circle} (hz : IsCriticalPoint (𝓡 3) f (K z)) : z = 1 ∨ z = -1 := by
  set θ := Complex.arg (z : ℂ)
  have hθ : Circle.exp θ = z := Circle.exp_arg z
  have hd : HasDerivAt (fun s => f (K (Circle.exp s))) 0 θ := by
    have hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (fun s => K (Circle.exp s)) θ :=
      (hK.comp contMDiff_circleExp).mdifferentiableAt (by simp)
    have h1 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) f (K (Circle.exp θ)) 0 := by
      rw [hθ]; exact hz.2 ▸ hz.1.hasMFDerivAt
    have h2 := h1.comp θ hc.hasMFDerivAt
    rw [ContinuousLinearMap.zero_comp] at h2
    have h3 : HasFDerivAt (fun s => f (K (Circle.exp s))) (0 : ℝ →L[ℝ] ℝ) θ := h2.hasFDerivAt
    exact (hasFDerivAt_iff_hasDerivAt.1 h3).congr_deriv (by simp)
  have hsin : Real.sin θ = 0 := by
    by_contra hne
    have := hf.deriv_sign θ hne
    rw [hd.deriv, mul_zero] at this
    exact lt_irrefl _ this
  have him : (z : ℂ).im = 0 := by
    rw [← hθ, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, hsin]
  have hsq : (z : ℂ).re * (z : ℂ).re = 1 := by
    have := Circle.normSq_coe z
    rw [Complex.normSq_apply, him, mul_zero, add_zero] at this
    exact this
  rcases mul_self_eq_one_iff.1 hsq with e | e
  · exact .inl (Circle.ext (Complex.ext (by simp [e]) (by simp [him])))
  · exact .inr (Circle.ext (Complex.ext (by simp [e]) (by simp [him])))

omit [IsManifold (𝓡 3) ∞ M] in
/-- A critical point of an adapted function on the curve is non-degenerate. -/
theorem nondegenerate (hK : ContMDiff (𝓡 1) (𝓡 3) ∞ K) (hf : IsKnotHeight K f) {z : Circle}
    (hz : IsCriticalPoint (𝓡 3) f (K z)) : IsNondegenerateCriticalPoint (𝓡 3) f (K z) := by
  refine ⟨BoundarylessManifold.isInteriorPoint,
    hf.contMDiff.contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top), hz, fun u hu => ?_⟩
  by_contra hne
  rcases hf.eq_or_eq_of_isCriticalPoint hK hz with rfl | rfl
  · exact (hf.source_pos u hne).ne' (hu u)
  · exact (hf.sink_neg u hne).ne (hu u)

end IsKnotHeight

end FloerAnalysis

end
