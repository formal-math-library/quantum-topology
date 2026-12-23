/-
The first tori of a deformation of a conormal in the resolved conifold.
-/
import Canon.Lemmas.BareCurves.Path.TorusFamily

/-!
# The first tori of a deformation

A deformation of the shifted conormal of a knot is carried to the resolved conifold.  There its
first members are near the shifted conormal everywhere, at the scale of the distance.

## Main result

* `BareCurves.exists_pos_forall_norm_sub_lt`
-/

open ConifoldTransition Filter Function Set SkeinCount Topology
open Supplements (IsTorusDeformation)
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- Near the unit covectors the transition changes little. -/
theorem exists_pos_forall_norm_conifoldMap_sub_le {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0,
    ∀ a ∈ cotangentSphere, ‖a.2‖ = 1 → ∀ b, ‖b - a‖ ≤ δ →
      ‖(conifoldMap b).2 - (conifoldMap a).2‖ ≤ ε := by
  have h0 : IsClosed {a : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) |
      ‖a.1‖ = 1 ∧ inner ℝ a.1 a.2 = 0 ∧ ‖a.2‖ = 1} :=
    (isClosed_eq continuous_fst.norm continuous_const).inter
      ((isClosed_eq (continuous_fst.inner continuous_snd) continuous_const).inter
        (isClosed_eq continuous_snd.norm continuous_const))
  have hS := (ProperSpace.isCompact_closedBall
    (0 : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) 1).of_isClosed_subset h0
      fun a ha => mem_closedBall_zero_iff.2 (by rw [Prod.norm_def, ha.1, ha.2.2, max_self])
  have h1 := hS.uniformContinuousAt_of_continuousAt (fun b => (conifoldMap b).2) (fun a ha =>
    (contDiffAt_conifoldMap ⟨ha.1, ha.2.1⟩
      (norm_ne_zero_iff.1 (by simp [ha.2.2]))).continuousAt.snd)
      (Metric.dist_mem_uniformity hε)
  obtain ⟨δ, hδ, h2⟩ := Metric.mem_uniformity_dist.1 h1
  refine ⟨δ / 2, by positivity, fun a ha ha' b hb => ?_⟩
  have h3 : dist a b < δ := by
    rw [dist_comm, dist_eq_norm]
    linarith
  rw [← dist_eq_norm, dist_comm]
  exact (h2 h3 ⟨ha.1, ha.2, ha'⟩).le

/-- The matrix of a unit covector is not small. -/
theorem one_le_norm_conifoldMap {a : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (ha : a ∈ cotangentSphere) (ha' : ‖a.2‖ = 1) : 1 ≤ ‖(conifoldMap a).2‖ := by
  have h1 := sum_normSq_conifoldMap ha (norm_ne_zero_iff.1 (by simp [ha']))
  have h2 : ∀ i j, Complex.normSq ((conifoldMap a).2 i j) ≤ ‖(conifoldMap a).2‖ ^ 2 := fun i j => by
    rw [← Complex.sq_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm _ j).trans (norm_le_pi_norm _ i)) 2
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, ha'] at h1
  have h3 : 1 ≤ ‖(conifoldMap a).2‖ ^ 2 := by linarith [h2 0 0, h2 0 1, h2 1 0, h2 1 1]
  nlinarith [norm_nonneg (conifoldMap a).2]

variable {β : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
    ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ}
  {γ : ℝ → EuclideanSpace ℝ (Fin 4)} {δ : ℝ} {C : ℕ → ℝ}
  {F : ℝ → ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}

/-- **The first tori of a deformation** are near the shifted conormal everywhere, at the scale of
the distance. -/
theorem exists_pos_forall_norm_sub_lt (h : IsTorusDeformation β γ δ C F) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ u ∈ Icc (0 : ℝ) 1, u ≤ r → ∀ x,
      ‖(conifoldMap (F u x)).2 - (conifoldMap (F 0 x)).2‖ < ε * ‖(conifoldMap (F 0 x)).2‖ := by
  -- far out all tori are close to the first one
  obtain ⟨η, hη, hη1, hηε⟩ : ∃ η > 0, η ≤ 1 / 2 ∧ 8 * η ≤ ε :=
    ⟨min (1 / 2) (ε / 8), by positivity, min_le_left _ _, by
      linarith [min_le_right (1 / 2) (ε / 8)]⟩
  obtain ⟨ρ, hρ, h1⟩ := exists_pos_forall_norm_conifoldMap_sub_le hη
  obtain ⟨s₁, hs₁, h2⟩ := exists_forall_near_unit h hρ
  have h3 : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x : ℝ × ℂ, Real.exp s₁ ≤ ‖x.2‖ →
      ‖(conifoldMap (F u x)).2 - (conifoldMap (F 0 x)).2‖ < ε * ‖(conifoldMap (F 0 x)).2‖ := by
    intro u hu x hx
    obtain ⟨a, ha, ha', h3⟩ := h2 x hx
    set σ := Real.log ‖x.2‖
    have h4 : ∀ u, (conifoldMap (F u x)).2 =
        Real.exp (σ / 2) • (conifoldMap (liouvilleFlow (-σ) (F u x))).2 := fun u => by
      have h5 : F u x = liouvilleFlow σ (liouvilleFlow (-σ) (F u x)) := by
        rw [← liouvilleFlow_add, add_neg_cancel]
        simp [liouvilleFlow]
      conv_lhs => rw [h5, conifoldMap_liouvilleFlow]
      rfl
    have h5 := h1 a ha ha' _ (h3 u hu)
    have h6 := h1 a ha ha' _ (h3 0 (by simp))
    have h7 := one_le_norm_conifoldMap ha ha'
    rw [h4 u, h4 0, ← smul_sub, norm_smul, norm_smul, ← mul_assoc, mul_comm ε, mul_assoc]
    refine mul_lt_mul_of_pos_left ?_ (norm_pos_iff.2 (Real.exp_ne_zero _))
    have h8 := norm_sub_norm_le (conifoldMap a).2 (conifoldMap (liouvilleFlow (-σ) (F 0 x))).2
    rw [norm_sub_rev] at h8
    have h9 := norm_sub_le_norm_sub_add_norm_sub (conifoldMap (liouvilleFlow (-σ) (F u x))).2
      (conifoldMap a).2 (conifoldMap (liouvilleFlow (-σ) (F 0 x))).2
    rw [norm_sub_rev (conifoldMap a).2] at h9
    nlinarith
  -- near the core
  have hD : IsCompact (Icc (-Real.pi) Real.pi ×ˢ Metric.closedBall (0 : ℂ) (Real.exp s₁)) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  have h4 : ∀ᶠ u in 𝓝 (0 : ℝ),
      ∀ x ∈ Icc (-Real.pi) Real.pi ×ˢ Metric.closedBall (0 : ℂ) (Real.exp s₁),
        ‖(conifoldMap (F u x)).2 - (conifoldMap (F 0 x)).2‖ < ε * ‖(conifoldMap (F 0 x)).2‖ := by
    refine hD.eventually_forall_of_forall_eventually fun x _ => ?_
    have h5 := h.mem_cotangentSphere 0 (by simp) x
    have h6 : ContinuousAt (conifoldMap ∘ fun q : ℝ × ℝ × ℂ => F q.1 q.2) (0, x) :=
      ContinuousAt.comp (f := fun q : ℝ × ℝ × ℂ => F q.1 q.2) (x := (0, x))
        (contDiffAt_conifoldMap h5.1 h5.2).continuousAt h.contDiff.continuous.continuousAt
    replace h6 : ContinuousAt (fun q : ℝ × ℝ × ℂ => (conifoldMap (F q.1 q.2)).2) (0, x) := h6.snd
    have h7 : Tendsto (fun q : ℝ × ℝ × ℂ => ((0 : ℝ), q.2)) (𝓝 (0, x)) (𝓝 (0, x)) :=
      (continuous_const.prodMk continuous_snd).tendsto (0, x)
    refine (h6.tendsto.sub (h6.tendsto.comp h7)).norm.eventually_lt
      ((h6.tendsto.comp h7).norm.const_mul ε) ?_
    rw [sub_self, norm_zero]
    exact mul_pos hε (norm_pos_iff.2 fun h8 => (conifoldMap_mem h5.1 h5.2).2
      ⟨(conifoldMap_mem h5.1 h5.2).1, h8⟩)
  obtain ⟨r, hr, h5⟩ := Metric.eventually_nhds_iff.1 h4
  refine ⟨r / 2, by positivity, fun u hu hur x => ?_⟩
  rcases le_total (Real.exp s₁) ‖x.2‖ with hx | hx
  · exact h3 u hu x hx
  · obtain ⟨k, hk⟩ := exists_abs_add_sub_le x.1 0
    rw [sub_zero] at hk
    have h6 := h5 (y := u) (by rw [dist_zero_right, Real.norm_of_nonneg hu.1]; linarith)
      (x.1 + k * (2 * Real.pi), x.2) ⟨abs_le.1 hk, mem_closedBall_zero_iff.2 hx⟩
    rwa [apply_add_period h hu, apply_add_period h (by simp)] at h6

end BareCurves

end
