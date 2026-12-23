/-
A convex body without one of its points retracts to its frontier.
-/
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.InnerProductSpace.EuclideanDist

/-!
# Retracting a convex body without a point to its frontier

Let `N` be a compact convex set with interior points in a finite-dimensional normed space, and let
`b` be a point of `N`, in the interior or on the frontier.  Then `N` without `b` retracts to the
frontier of `N`.  For a ball the retraction sends `y` to the point in which the ray from `b`
through `y` leaves the ball.

## Main result

* `ComparisonTheorems.EulerStructure.exists_retraction_frontier`
-/

open Metric Set
open scoped RealInnerProductSpace

namespace ComparisonTheorems.EulerStructure

/-- The rays from a point `b` of the closed unit ball retract the ball without `b` to the unit
sphere. -/
theorem exists_retraction_sphere {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {b : F}
    (hb : ‖b‖ ≤ 1) : ∃ ρ : F → F, ContinuousOn ρ {b}ᶜ ∧ (∀ y, y ≠ b → ‖ρ y‖ = 1) ∧
      ∀ y, ‖y‖ = 1 → y ≠ b → ρ y = y := by
  have hb' : ‖b‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg b) hb
  let S : F → ℝ := fun y => √(⟪b, y - b⟫ ^ 2 + ‖y - b‖ ^ 2 * (1 - ‖b‖ ^ 2))
  have hpos : ∀ y, y ≠ b → 0 < ‖y - b‖ ^ 2 := fun y hy =>
    pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hy)) 2
  have hS : ∀ y, S y ^ 2 = ⟪b, y - b⟫ ^ 2 + ‖y - b‖ ^ 2 * (1 - ‖b‖ ^ 2) := fun y =>
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sub_nonneg.2 hb')))
  have key : ∀ A B C T : ℝ, 0 < A → T ^ 2 = B ^ 2 + A * (1 - C) →
      C + 2 * ((-B + T) / A * B) + ((-B + T) / A) ^ 2 * A = 1 := fun A B C T hA hT => by
    field_simp
    linear_combination hT
  refine ⟨fun y => b + ((-⟪b, y - b⟫ + S y) / ‖y - b‖ ^ 2) • (y - b), ?_, fun y hy => ?_,
    fun y hy hyb => ?_⟩
  · refine continuousOn_const.add (ContinuousOn.smul (ContinuousOn.div ?_ ?_ fun y hy =>
      (hpos y hy).ne') (by fun_prop))
    · exact Continuous.continuousOn (by fun_prop)
    · exact Continuous.continuousOn (by fun_prop)
  · refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
    rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, one_pow]
    exact key _ _ _ _ (hpos y hy) (hS y)
  · have h := hpos y hyb
    have h1 : ‖y‖ ^ 2 = ‖y - b‖ ^ 2 + 2 * ⟪b, y - b⟫ + ‖b‖ ^ 2 := by
      have := norm_add_sq_real b (y - b)
      rw [add_sub_cancel] at this
      linarith
    have h2 : 0 ≤ ‖y - b‖ ^ 2 + ⟪b, y - b⟫ := by
      have h3 : ⟪b, y⟫ ≤ 1 := (real_inner_le_norm b y).trans (by rw [hy, mul_one]; exact hb)
      have h4 : ⟪b, y - b⟫ = ⟪b, y⟫ - ‖b‖ ^ 2 := by
        rw [inner_sub_right, real_inner_self_eq_norm_sq]
      rw [hy] at h1
      linarith
    have h5 : S y = ‖y - b‖ ^ 2 + ⟪b, y - b⟫ := by
      refine (sq_eq_sq₀ (Real.sqrt_nonneg _) h2).1 ((hS y).trans ?_)
      rw [hy] at h1
      linear_combination ‖y - b‖ ^ 2 * h1
    simp only [h5, add_comm (‖y - b‖ ^ 2), neg_add_cancel_left,
      div_self h.ne', one_smul, add_sub_cancel]

/-- A compact convex set with interior points, without one of its points, retracts to its
frontier. -/
theorem exists_retraction_frontier {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {N : Set E} (hN : Convex ℝ N) (hc : IsCompact N)
    (hi : (interior N).Nonempty) {b : E} (hb : b ∈ N) :
    ∃ ρ : E → E, ContinuousOn ρ {b}ᶜ ∧ (∀ y, y ≠ b → ρ y ∈ frontier N) ∧
      ∀ y ∈ frontier N, y ≠ b → ρ y = y := by
  let L : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := toEuclidean
  have hLi : L '' interior N = interior (L '' N) := L.toHomeomorph.image_interior N
  have hLf : L '' frontier N = frontier (L '' N) := L.toHomeomorph.image_frontier N
  have hLN : Convex ℝ (L '' N) := hN.linear_image L.toLinearMap
  obtain ⟨h, -, h2, h3⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    hLN (hLi ▸ hi.image L) (hc.image L.continuous).isBounded
  let Ψ : E ≃ₜ EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := L.toHomeomorph.trans h
  have hΨf : ∀ y, y ∈ frontier N ↔ ‖Ψ y‖ = 1 := fun y => by
    rw [← mem_sphere_zero_iff_norm, ← h3]
    exact ⟨fun hy => ⟨L y, hLf ▸ ⟨y, hy, rfl⟩, rfl⟩, fun ⟨z, hz, hzy⟩ => by
      rw [← hLf] at hz
      obtain ⟨y', hy', rfl⟩ := hz
      rwa [← L.injective (h.injective hzy)]⟩
  have hΨb : ‖Ψ b‖ ≤ 1 := by
    rw [← mem_closedBall_zero_iff, ← h2]
    exact ⟨L b, subset_closure ⟨b, hb, rfl⟩, rfl⟩
  obtain ⟨ρ, h4, h5, h6⟩ := exists_retraction_sphere hΨb
  refine ⟨fun y => Ψ.symm (ρ (Ψ y)), Ψ.symm.continuous.comp_continuousOn
    (h4.comp Ψ.continuous.continuousOn fun y hy => fun e => hy (Ψ.injective e)), fun y hy => ?_,
    fun y hy hyb => ?_⟩
  · rw [hΨf, Ψ.apply_symm_apply]
    exact h5 _ fun e => hy (Ψ.injective e)
  · dsimp only
    rw [h6 _ ((hΨf y).1 hy) fun e => hyb (Ψ.injective e), Ψ.symm_apply_apply]

end ComparisonTheorems.EulerStructure
