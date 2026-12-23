/-
Bases of the normal spaces of moving curves.
-/
import Canon.Lemmas.FieldTheoryResults.FramedCurves.Swing
import Canon.Lemmas.FieldTheoryResults.FramedCurves.FramedMotion

/-!
# Curves carry their normal bases along

When the velocities of moving curves never become opposite to those at the time `0`, the shortest
rotations carry bases of the normal spaces along.

## Main results

* `FieldTheoryResults.FramedCurves.exists_isFramedMotion`
-/

open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace FieldTheoryResults.FramedCurves

variable {k : ℕ} {ι : Type*} {p : ι → ℝ} {X : ι → ℝ × ℝ → EuclideanSpace ℝ (Fin (k + 2))}

/-- The velocities of moving curves. -/
def velocity (X : ι → ℝ × ℝ → EuclideanSpace ℝ (Fin (k + 2))) (i : ι) (x : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin (k + 2)) :=
  deriv (fun t => X i (x.1, t)) x.2

theorem continuous_velocity {i : ι} (h : ContDiff ℝ ∞ (X i)) : Continuous (velocity X i) := by
  have h1 : velocity X i = fun x => fderiv ℝ (X i) x (0, 1) := funext fun x =>
    ((h.differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt x.2
      ((hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id x.2))).deriv
  rw [h1]
  exact (h.continuous_fderiv (by simp)).clm_apply continuous_const

/-- Moving curves have periodic velocities. -/
theorem IsMovingSystem.velocity_periodic (h : IsMovingSystem p X) (i : ι) (s t : ℝ) :
    velocity X i (s, t + p i) = velocity X i (s, t) := by
  show deriv _ (t + p i) = deriv _ t
  rw [← deriv_comp_add_const]
  exact congrArg (deriv · t) (funext fun t => h.periodic i s t)

/-- **Normal bases are carried along.** -/
theorem exists_isFramedMotion (h : IsMovingSystem p X)
    {V : ι → ℝ → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))}
    (hV : IsFramedMotion p (fun i x => X i (0, x.2)) fun i x => V i x.2)
    (hd : ∀ i s t, ∀ r : ℝ, r ≤ 0 → velocity X i (s, t) ≠ r • velocity X i (0, t)) :
    ∃ W, IsFramedMotion p X W ∧ (∀ i t, W i (0, t) = V i t) ∧ ∀ i s t,
      (∃ c : ℝ, 0 < c ∧ velocity X i (s, t) = c • velocity X i (0, t)) → W i (s, t) = V i t := by
  let u : ι → ℝ × ℝ → EuclideanSpace ℝ (Fin (k + 2)) := fun i x =>
    ‖velocity X i x‖⁻¹ • velocity X i x
  have hne : ∀ i x, velocity X i x ≠ 0 := fun i x => h.deriv_ne i x.1 x.2
  have hu : ∀ i x, ‖u i x‖ = 1 := fun i x => by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hne i x))]
  have huv : ∀ i x, velocity X i x = ‖velocity X i x‖ • u i x := fun i x => by
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 (hne i x)), one_smul]
  have hopp : ∀ i s t, 1 + ⟪u i (0, t), u i (s, t)⟫ ≠ 0 := fun i s t h0 => by
    have h1 := (inner_eq_neg_one_iff_of_norm_eq_one (𝕜 := ℝ) (hu i (0, t)) (hu i (s, t))).1
      (by linarith)
    refine hd i s t (-(‖velocity X i (s, t)‖ * ‖velocity X i (0, t)‖⁻¹))
      (neg_nonpos.2 (by positivity)) ?_
    rw [huv i (s, t), ← neg_neg (u i (s, t)), ← h1, neg_smul, smul_neg, ← smul_smul]
    simp [u, norm_smul, hne]
  have huc : ∀ i, Continuous (u i) := fun i =>
    ((continuous_velocity (h.contDiff i)).norm.inv₀ fun x => norm_ne_zero_iff.2 (hne i x)).smul
      (continuous_velocity (h.contDiff i))
  refine ⟨fun i x j => swing (u i (0, x.2)) (u i x) (V i x.2 j), { h with
    continuous_frame := fun i => continuous_pi fun j => ?_
    frame_periodic := fun i s t => ?_
    linearIndependent_frame := fun i x => ?_
    inner_frame := fun i s t j => ?_ }, fun i t => ?_, fun i s t ⟨c, hc, h1⟩ => ?_⟩
  · exact continuous_swing ((huc i).comp (by fun_prop)) (huc i)
      ((continuous_apply j).comp (hV.continuous_frame i)) fun x => hopp i x.1 x.2
  · have h1 : V i (t + p i) = V i t := hV.frame_periodic i 0 t
    simp only [u, h.velocity_periodic, h1]
  · refine (hV.linearIndependent_frame i x).map' _ (LinearMap.ker_eq_bot'.2 fun v hv => ?_)
    rw [← inner_self_eq_zero (𝕜 := ℝ), ← inner_swing (hu i (0, x.2)) (hu i x) (hopp i x.1 x.2), hv,
      inner_zero_left]
  · have h1 : ⟪velocity X i (0, t), V i t j⟫ = 0 := hV.inner_frame i 0 t j
    have h2 := inner_swing (hu i (0, t)) (hu i (s, t)) (hopp i s t) (u i (0, t)) (V i t j)
    rw [swing_left (hu i (0, t)) (hopp i s t), real_inner_smul_left (velocity X i (0, t)), h1,
      mul_zero] at h2
    show ⟪velocity X i (s, t), _⟫ = 0
    rw [huv, real_inner_smul_left]
    exact mul_eq_zero_of_right _ h2
  · exact funext fun j => swing_self (hu _ _) _
  · have h2 : u i (s, t) = u i (0, t) := by
      simp only [u, h1, norm_smul, Real.norm_of_nonneg hc.le, smul_smul]
      rw [mul_inv, mul_right_comm, inv_mul_cancel₀ hc.ne', one_mul]
    exact funext fun j => (congrArg (fun w => swing (u i (0, t)) w (V i t j)) h2).trans
      (swing_self (hu _ _) _)

end FieldTheoryResults.FramedCurves
