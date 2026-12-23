/-
Primitives of closed one-forms on a ball, smooth in parameters.
-/
import Canon.Lemmas.Analysis.StarConvexPrimitive
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

/-!
# Primitives of closed one-forms depending on parameters

A family of closed one-forms on a ball, smooth in the parameter and the point together, has the
primitives `∫ t in 0..1, β (v, c + t • (u - c)) (u - c)`, which vanish at the centre `c` and are
smooth in the parameter and the point together.

## Main result

* `PrimitiveFamily.exists_of_ball`: these primitives.
-/

open Set Metric
open scoped ContDiff

namespace PrimitiveFamily

variable {V X F : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- A smooth family of closed one-forms on a ball has a smooth family of primitives that vanish
at the centre. -/
theorem exists_of_ball {c : X} {r : ℝ} (hr : 0 < r) {β : V × X → X →L[ℝ] F}
    (hβ : ContDiffOn ℝ ∞ β (univ ×ˢ ball c r))
    (hsym : ∀ v, ∀ u ∈ ball c r, ∀ x y,
      fderiv ℝ (fun u' => β (v, u')) u x y = fderiv ℝ (fun u' => β (v, u')) u y x) :
    ∃ f : V × X → F, ContDiffOn ℝ ∞ f (univ ×ˢ ball c r) ∧ (∀ v, f (v, c) = 0) ∧
      ∀ v, ∀ u ∈ ball c r, HasFDerivAt (fun u' => f (v, u')) (β (v, u)) u := by
  have hd : ∀ v, DifferentiableOn ℝ (fun u => β (v, u)) (ball c r) := fun v =>
    (hβ.comp (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ fun u : X => (v, u)).contDiffOn
      (fun u hu => ⟨mem_univ _, hu⟩)).differentiableOn (by simp)
  have hseg : ∀ u ∈ ball c r, ∀ t ∈ Icc (0 : ℝ) 1, c + t • (u - c) ∈ ball c r :=
    fun u hu t ht => (convex_ball c r).add_smul_sub_mem (mem_ball_self hr) hu ht
  refine ⟨fun z => ∫ t in (0 : ℝ)..1, β (z.1, c + t • (z.2 - c)) (z.2 - c), ?_,
    fun v => by simp, fun v u hu => ?_⟩
  · have hlin : ContDiff ℝ ∞ (fun q : (V × X) × ℝ => c + q.2 • (q.1.2 - c)) :=
      contDiff_const.add
        (contDiff_snd.smul ((contDiff_snd.comp contDiff_fst).sub contDiff_const))
    exact StarConvexPrimitive.contDiffOn_parametric_intervalIntegral
      (U := univ ×ˢ ball c r) (isOpen_univ.prod isOpen_ball)
      (isOpen_ball.preimage hlin.continuous)
      (fun z hz t ht => hseg z.2 hz.2 t ht)
      (f := fun q : (V × X) × ℝ => β (q.1.1, c + q.2 • (q.1.2 - c)) (q.1.2 - c))
      ((hβ.comp ((contDiff_fst.comp contDiff_fst).prodMk hlin).contDiffOn
        fun q hq => ⟨mem_univ _, hq⟩).clm_apply
          ((contDiff_snd.comp contDiff_fst).sub contDiff_const).contDiffOn)
  · obtain ⟨G, hG⟩ := (convex_ball c r).exists_forall_hasFDerivAt_of_fderiv_symmetric
      isOpen_ball (hd v) (hsym v)
    have heq : ∀ u' ∈ ball c r,
        (∫ t in (0 : ℝ)..1, β (v, c + t • (u' - c)) (u' - c)) = G u' - G c := by
      intro u' hu'
      have hder : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t => G (c + t • (u' - c)))
          (β (v, c + t • (u' - c)) (u' - c)) t := by
        intro t ht
        rw [uIcc_of_le zero_le_one] at ht
        have h1 : HasDerivAt (fun t : ℝ => c + t • (u' - c)) (u' - c) t := by
          simpa using ((hasDerivAt_id t).smul_const (u' - c)).const_add c
        exact (hG _ (hseg u' hu' t ht)).comp_hasDerivAt t h1
      have hint : IntervalIntegrable (fun t => β (v, c + t • (u' - c)) (u' - c))
          MeasureTheory.volume 0 1 := by
        refine ContinuousOn.intervalIntegrable (ContinuousOn.clm_apply ?_ continuousOn_const)
        refine ((hd v).continuousOn).comp (by fun_prop) fun t ht => ?_
        rw [uIcc_of_le zero_le_one] at ht
        exact hseg u' hu' t ht
      simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint
    exact ((hG u hu).sub_const (G c)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hu) heq)

end PrimitiveFamily
