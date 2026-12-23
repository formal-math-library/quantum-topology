/-
Paths of perturbations which rest outside an interval.
-/
import Canon.InstantonFloer.Closed.Proofs.Trajectory.ContinuationForcing
import Canon.InstantonFloer.Closed.Proofs.Trajectory.GradientPath
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.HomotopyUniqueness
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.GradientFamily
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.HomotopyLimit

/-!
# Paths of perturbations at rest outside an interval

A smooth path `π + ρ` of perturbations of one frame, `ρ` vanishing outside an interval, has all
derivatives bounded.  So its gradients are bounded and Lipschitz, a moving gradient and a gradient
family.

## Main results

* `FarTopology.InstantonClosed.exists_isElementPath_coefficient`: a path of elements.
* `FarTopology.InstantonClosed.exists_isMovingGradient_coefficient`: a moving gradient.
* `FarTopology.InstantonClosed.exists_isBoundedGradient_coefficient`: bounded and Lipschitz.
* `FarTopology.InstantonClosed.isGradientFamily_coefficient`: a gradient family.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o} {P : PerturbationFamily e}
  (π : P.Element) {ρ : ℝ → P.Element} (hρ : ContDiff ℝ ∞ ρ) {R : ℝ}
  (hρ0 : ∀ t, R ≤ |t| → ρ t = 0)

include hρ hρ0

omit [CompactSpace M] in
/-- All derivatives of a smooth path vanishing outside an interval are bounded. -/
theorem exists_bound_iteratedDeriv_coefficient (k : ℕ) :
    ∃ C : ℝ, ∀ t, ‖iteratedDeriv k ρ t‖ ≤ C := by
  have hcs : HasCompactSupport ρ :=
    HasCompactSupport.intro (isCompact_Icc (a := -|R|) (b := |R|)) fun t ht =>
      hρ0 t ((le_abs_self R).trans (le_of_lt (not_le.1 fun h => ht (abs_le.1 h))))
  obtain ⟨C, hC⟩ := (hcs.iteratedFDeriv k).exists_bound_of_continuous
    (hρ.continuous_iteratedFDeriv (m := k) (by exact_mod_cast le_top))
  exact ⟨C, fun t => by rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]; exact hC t⟩

omit [CompactSpace M] in
/-- **The path is one of elements**, bounded and Lipschitz in time. -/
theorem exists_isElementPath_coefficient :
    ∃ N : ℝ, IsElementPath P (fun t => π + ρ t) (fun t => P.gradient (π + ρ t)) N := by
  obtain ⟨C, hC⟩ := exists_bound_iteratedDeriv_coefficient hρ hρ0 0
  obtain ⟨D, hD⟩ := exists_bound_iteratedDeriv_coefficient hρ hρ0 1
  simp only [iteratedDeriv_zero] at hC
  simp only [iteratedDeriv_one] at hD
  refine ⟨max (‖π‖ + C) D, fun t => ((norm_add_le π (ρ t)).trans (add_le_add le_rfl (hC t))).trans
    (le_max_left _ _), fun s t => ?_, fun _ _ _ => rfl⟩
  show ‖π + ρ s - (π + ρ t)‖ ≤ _
  rw [add_sub_add_left_eq_sub]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (fun r _ =>
    (hρ.differentiable (by simp)).differentiableAt) (fun r _ => hD r) convex_univ
    (mem_univ t) (mem_univ s)
  rwa [Real.norm_eq_abs] at h

omit [CompactSpace M] in
/-- **The gradients of the path are a moving gradient.** -/
theorem exists_isMovingGradient_coefficient (P' : PerturbationFamily e') :
    ∃ N : ℕ → ℝ, IsMovingGradient P P' N fun t => P.gradient (π + ρ t) := by
  choose C hC using exists_bound_iteratedDeriv_coefficient hρ hρ0
  refine ⟨fun k => ‖π‖ + C k, fun t => π + ρ t, fun _ => 0, contDiff_const.add hρ, contDiff_const,
    fun k t => ⟨?_, ?_⟩, fun t A hA => ?_⟩
  · rw [iteratedDeriv_fun_add contDiffAt_const (hρ.contDiffAt.of_le (by exact_mod_cast le_top)),
      iteratedDeriv_const]
    refine (norm_add_le _ _).trans (add_le_add ?_ (hC k t))
    split_ifs <;> simp
  · rw [iteratedDeriv_const, ite_self, norm_zero]
    exact add_nonneg (norm_nonneg _) ((norm_nonneg _).trans (hC k t))
  · rw [show P'.gradient 0 (matForm (e.transition e') A) = 0 from gradient_zero_element _ _]
    funext i x
    simp [matForm]

variable [T2Space M]

/-- **The gradients of the path are bounded and Lipschitz.** -/
theorem exists_isBoundedGradient_coefficient :
    ∃ L : ℝ, 0 ≤ L ∧ IsBoundedGradient e (fun t => P.gradient (π + ρ t)) L := by
  obtain ⟨N, hN⟩ := exists_isElementPath_coefficient π hρ hρ0
  obtain ⟨L, hL0, hL⟩ := IsElementPath.exists_isBoundedGradient P N
  exact ⟨L, hL0, hL _ _ hN⟩

omit [T2Space M] in
/-- **The constant family of the gradients of the path is a gradient family.** -/
theorem isGradientFamily_coefficient :
    IsGradientFamily P π R fun (_ : ℝ) t => P.gradient (π + ρ t) where
  outside _ t ht := by rw [hρ0 t ht.le, add_zero]
  covariant _ g hg t B hB := P.gradient_gaugeTransform (π + ρ t) hg hB
  continuous _ t B hB a := ((P.isConnection_gradient (π + ρ t) hB) a).1.continuous
  lipschitz _ := by
    obtain ⟨K, hK0, hK⟩ := exists_l2_lipschitz P
    obtain ⟨N, hN⟩ := exists_isElementPath_coefficient π hρ hρ0
    refine ⟨(K * N) ^ 2, fun t B B' hB hB' => ?_⟩
    simp only [l2Inner, real_inner_self_eq_norm_sq]
    exact (hK (π + ρ t) B B' hB hB').trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg hK0
        (norm_nonneg (π + ρ t) : (0 : ℝ) ≤ P.norm (π + ρ t)))
        (mul_le_mul_of_nonneg_left (hN.bound t) hK0) 2)
      (MeasureTheory.integral_nonneg fun x => Finset.sum_nonneg fun i _ => sq_nonneg _))
  tendsto _ _ _ t B L hB hL h a y := tendsto_gradient P (π + ρ t) hB hL h a y

end FarTopology.InstantonClosed

end
