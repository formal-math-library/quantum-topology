/-
Solutions persist up to rotations which depend on the time.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.NearbyFlowLines

/-!
# Solutions persist up to rotations

The circle acts on the solutions of semilinear equations.  The solutions near a given path `y` can
be turned, by an angle which depends on the time, such that the difference from `y` gives the
velocity of the angle.  If there is exactly one turned solution, then up to rotations there is
exactly one solution near `y`.

## Main results

* `SemilinearFlow.IsCircleAction.isSolution_rotate_sub`: equations after a rotation.
* `SemilinearFlow.IsCircleAction.exists_persistent`: solutions persist up to rotations.
-/

open Filter Metric Set Topology
open FarTopology.InstantonClosed.Cylinder (IsSolution)
open scoped BoundedContinuousFunction RealInnerProductSpace

noncomputable section

namespace SemilinearFlow

variable {ι ι' H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : HilbertBasis ι ℝ H}
  {lam : ι → ℝ} {J : H →L[ℝ] H} {l : Filter ι'}

/-- **Equations after a rotation** by an angle which depends on the time. -/
theorem IsCircleAction.isSolution_rotate_sub (hJ : IsCircleAction b lam J)
    (hfin : ∀ r : ℝ, ∃ F : Finset ι, ∀ k ∉ F, r ≤ |lam k|) {U : Set H} {N : H → H}
    (hNJ : ∀ θ, ∀ x ∈ U, N (rotate J θ x) = rotate J θ (N x)) {f v w : ℝ → H}
    (hf : ∀ t, J (f t) = 0) {α β g : ℝ → ℝ} (hv : ∀ t, v t ∈ U)
    (h : ∀ t, w t = rotate J (α t) (v t)) (hα : ∀ t, HasDerivAt α (β t) t)
    (hvg : IsSolution b lam (fun t => f t - (N (v t) + g t • J (v t))) v) :
    IsSolution b lam (fun t => f t - (N (w t) + (g t - β t) • J (w t))) w := by
  convert hJ.isSolution_rotate hfin hvg hα using 1
  · funext t
    have h1 : rotate J (α t) (f t) = f t := by simp [rotate_apply, hf]
    rw [h, hNJ _ _ (hv t), map_sub, map_add, map_smul, hJ.rotate_comm, h1]
    module
  · exact funext h

/-- **Solutions persist up to rotations.**  The paths with the property `S i`, turned such that the
difference from `y` gives the velocity of the angle, are those with the property `P i`.  If there is
exactly one of these near `y`, then up to rotations there is exactly one of the former. -/
theorem IsCircleAction.exists_persistent (hJ : IsCircleAction b lam J) {y : ℝ →ᵇ H} {c : ℝ}
    (hc : 0 < c) (hyc : ∀ t, c ≤ ‖J (y t)‖) {S P : ι' → (ℝ →ᵇ H) → Prop} {r : ℝ} (hr : 0 < r)
    (hP : ∀ s > 0, s ≤ r → ∀ᶠ i in l, ∃! z, z ∈ closedBall y s ∧ P i z)
    (hSP : ∀ᶠ i in l, ∀ z ∈ closedBall y r, ∀ (w : ℝ →ᵇ H) (θ : ℝ → ℝ),
      (∀ t, rotate J (θ t) (w t) = z t) → (∀ t, HasDerivAt θ (-⟪J (y t), z t - y t⟫) t) →
        (S i w ↔ P i z))
    (hS : ∀ η > 0, ∃ δ > 0, ∀ᶠ i in l, ∀ z, S i z → (∀ t, ∃ α, ‖rotate J α (z t) - y t‖ ≤ δ) →
      ∃ α β : ℝ → ℝ, Continuous β ∧ ∀ t, HasDerivAt α (β t) t ∧
        ‖rotate J (α t) (z t) - y t‖ ≤ η ∧ |β t| ≤ η) :
    (∃ δ > 0, ∀ᶠ i in l, ∀ y₁ y₂ : ℝ →ᵇ H, (∀ t, ∃ α, ‖rotate J α (y₁ t) - y t‖ ≤ δ) →
        (∀ t, ∃ α, ‖rotate J α (y₂ t) - y t‖ ≤ δ) → S i y₁ → S i y₂ →
          ∃ θ, ∀ t, y₂ t = rotate J θ (y₁ t)) ∧
      ∀ s > 0, ∀ᶠ i in l, ∃ z ∈ closedBall y s, ∃ (y₁ : ℝ →ᵇ H) (θ : ℝ → ℝ), P i z ∧ S i y₁ ∧
        ∀ t, rotate J (θ t) (y₁ t) = z t ∧ HasDerivAt θ (-⟪J (y t), z t - y t⟫) t := by
  constructor
  · obtain ⟨δ', hδ', hδy⟩ := hJ.exists_forall_exists_angle hc hyc (ball_mem_nhds 0 hr)
    obtain ⟨δ, hδ, hslow⟩ := hS δ' hδ'
    refine ⟨δ, hδ, ?_⟩
    filter_upwards [hP r hr le_rfl, hSP, hslow] with i hi hi₁ hi₂ y₁ y₂ hy₁ hy₂ h1 h2
    have hturned (w : ℝ →ᵇ H) (hw : ∀ t, ∃ α, ‖rotate J α (w t) - y t‖ ≤ δ) (h3 : S i w) :
        ∃ z, (z ∈ closedBall y r ∧ P i z) ∧ ∃ θ : ℝ → ℝ, ∀ t, rotate J (θ t) (w t) = z t ∧
          HasDerivAt θ (-⟪J (y t), z t - y t⟫) t := by
      obtain ⟨α, β, hβ, h4⟩ := hi₂ w h3 hw
      obtain ⟨w', hw'⟩ := hJ.exists_rotatePath (continuous_iff_continuousAt.2 fun t =>
        (h4 t).1.continuousAt) w
      obtain ⟨v, hv, θ, hθ, hθ'⟩ := hδy w' (fun t => -β t) hβ.neg fun t =>
        ⟨(hw' t).symm ▸ (h4 t).2.1, (abs_neg (β t)).trans_le (h4 t).2.2⟩
      have h5 : y + v ∈ closedBall y r := by
        rw [mem_closedBall_iff_norm, add_sub_cancel_left]
        exact (mem_ball_zero_iff.1 hv).le
      have h6 (t : ℝ) : rotate J (θ t + α t) (w t) = (y + v) t := by
        rw [← hJ.rotate_rotate, ← hw', hθ]
        rfl
      have h7 (t : ℝ) : HasDerivAt (fun t => θ t + α t) (-⟪J (y t), (y + v) t - y t⟫) t :=
        ((hθ' t).add (h4 t).1).congr_deriv (by
          rw [BoundedContinuousFunction.add_apply, add_sub_cancel_left]
          ring)
      exact ⟨y + v, ⟨h5, (hi₁ _ h5 w _ h6 h7).1 h3⟩, _, fun t => ⟨h6 t, h7 t⟩⟩
    obtain ⟨z, hz, θ₁, hθ₁⟩ := hturned y₁ hy₁ h1
    obtain ⟨z₂, hz₂, θ₂, hθ₂⟩ := hturned y₂ hy₂ h2
    obtain rfl : z = z₂ := hi.unique hz hz₂
    have h3 (t : ℝ) : HasDerivAt (fun t => θ₁ t - θ₂ t) 0 t :=
      ((hθ₁ t).2.sub (hθ₂ t).2).congr_deriv (sub_self _)
    refine ⟨θ₁ 0 - θ₂ 0, fun t => ?_⟩
    rw [← is_const_of_deriv_eq_zero (fun t => (h3 t).differentiableAt) (fun t => (h3 t).deriv) t 0,
      sub_eq_neg_add, ← hJ.rotate_rotate, (hθ₁ t).1, ← (hθ₂ t).1, hJ.rotate_neg_rotate]
  · intro s hs
    filter_upwards [hP (min s r) (lt_min hs hr) (min_le_right _ _), hSP] with i hi hi₁
    obtain ⟨z, hz, hz'⟩ := hi.exists
    have h1 : Continuous fun t => -⟪J (y t), z t - y t⟫ := by fun_prop
    have hθ (t : ℝ) := (h1.integral_hasStrictDerivAt 0 t).hasDerivAt
    obtain ⟨y₁, hy₁⟩ := hJ.exists_rotatePath (continuous_iff_continuousAt.2 fun t =>
      (hθ t).continuousAt).neg z
    have h2 (t : ℝ) := (congrArg _ (hy₁ t)).trans (hJ.rotate_rotate_neg _ (z t))
    exact ⟨z, closedBall_subset_closedBall (min_le_left _ _) hz, y₁, _, hz',
      (hi₁ z (closedBall_subset_closedBall (min_le_right _ _) hz) y₁ _ h2 hθ).2 hz',
      fun t => ⟨h2 t, hθ t⟩⟩

end SemilinearFlow
