import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# Convergence of isometries

Isometries converge in the compact-open topology exactly when they converge at each point.
Rotations of the plane by small angles converge so, but not uniformly on the whole plane.

The file uses no definition of the agreements, so that tests and refutations can both use it.

## Main results

* `RefAgreement.Mostow.tendsto_continuousMap_isometry_iff_pointwise`: the criterion.
* `RefAgreement.Mostow.tendsto_rotation_apply`, `exists_one_le_dist_rotation`: small rotations.
-/

noncomputable section

namespace RefAgreement.Mostow

open Filter Topology

/-- **Convergence at each point suffices.** Isometries tend to an isometry in the compact-open
topology of continuous maps exactly when their values tend to its values at each point. -/
theorem tendsto_continuousMap_isometry_iff_pointwise {X : Type*} [MetricSpace X] {ι : Type*}
    {l : Filter ι} {F : ι → X ≃ᵢ X} {f : X ≃ᵢ X} :
    Tendsto (fun i => (⟨F i, (F i).continuous⟩ : C(X, X))) l
        (𝓝 (⟨f, f.continuous⟩ : C(X, X))) ↔
      ∀ x, Tendsto (fun i => F i x) l (𝓝 (f x)) := by
  refine ⟨fun h x => ((continuous_eval_const x : Continuous fun φ : C(X, X) => φ x).tendsto
    ⟨f, f.continuous⟩).comp h, fun h => ?_⟩
  rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
  intro K hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨t, -, htf, hKt⟩ := hK.finite_cover_balls (show 0 < ε / 3 by positivity)
  filter_upwards [htf.eventually_all.2 fun c _ =>
    (Metric.tendsto_nhds.1 (h c)) (ε / 3) (by positivity)] with i hi x hx
  obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.1 (hKt hx)
  rw [Metric.mem_ball] at hxc
  calc dist (f x) (F i x) ≤ dist (f x) (f c) + dist (f c) (F i c) + dist (F i c) (F i x) :=
        dist_triangle4 _ _ _ _
    _ < ε := by
      rw [f.dist_eq, (F i).dist_eq, dist_comm (f c), dist_comm c x]
      linarith [hi c hc]

/-- The rotations of the plane by `1 / (n + 1)` tend to the identity at each point. -/
theorem tendsto_rotation_apply (z : ℂ) :
    Tendsto (fun n : ℕ => (rotation (Circle.exp (1 / ((n : ℝ) + 1)))).toIsometryEquiv z)
      atTop (𝓝 z) := by
  have h : Tendsto (fun t : ℝ => (Circle.exp t : ℂ) * z) (𝓝 0) (𝓝 z) := by
    refine Continuous.tendsto' (by fun_prop) 0 z ?_
    simp
  exact (h.comp tendsto_one_div_add_atTop_nhds_zero_nat).congr fun n => rfl

/-- No rotation by an angle `1 / (n + 1)` moves all points of the plane by less than one. -/
theorem exists_one_le_dist_rotation (n : ℕ) :
    ∃ z : ℂ, 1 ≤ dist ((rotation (Circle.exp (1 / ((n : ℝ) + 1)))).toIsometryEquiv z) z := by
  set a : ℂ := (Circle.exp (1 / ((n : ℝ) + 1)) : ℂ) with ha
  have hsin : 0 < Real.sin (1 / ((n : ℝ) + 1)) := by
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) (lt_of_le_of_lt ?_ (by
      linarith [Real.two_le_pi] : (1 : ℝ) < Real.pi))
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hne : a - 1 ≠ 0 := fun h => by
    have := congrArg Complex.im h
    rw [ha, Circle.coe_exp, Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.one_im,
      Complex.zero_im, sub_zero] at this
    exact hsin.ne' this
  refine ⟨(a - 1)⁻¹, le_of_eq ?_⟩
  show (1 : ℝ) = dist (a * (a - 1)⁻¹) (a - 1)⁻¹
  rw [dist_eq_norm, show a * (a - 1)⁻¹ - (a - 1)⁻¹ = (a - 1) * (a - 1)⁻¹ by ring,
    mul_inv_cancel₀ hne, norm_one]

end RefAgreement.Mostow

end
