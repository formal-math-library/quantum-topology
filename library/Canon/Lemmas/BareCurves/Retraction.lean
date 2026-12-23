/-
Retractions onto pieces of submanifolds, with bounds.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Retractions onto pieces of submanifolds

A parametrisation of a piece of a submanifold with bounds on its first two derivatives, and with a
bounded linear inverse of its derivative at the centre, gives a retraction of a ball onto the piece.
The radius of the ball and the bounds of the retraction depend only on the given bounds.

## Main results

* `BareCurves.exists_inverse_of_norm_fderiv_sub_le`: the inverse function theorem on a ball.
* `BareCurves.exists_retraction`: the retraction.
-/

open Metric
open scoped ContDiff NNReal

noncomputable section

namespace BareCurves

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A smooth map whose derivative is close to the identity on a ball has a smooth inverse on a ball
around the image of the centre. -/
theorem exists_inverse_of_norm_fderiv_sub_le {A : E → E} {ρ : ℝ} (hρ : 0 < ρ)
    (hA : ContDiffOn ℝ ∞ A (ball 0 ρ))
    (hA' : ∀ y ∈ ball (0 : E) ρ, ‖fderiv ℝ A y - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2) :
    ∃ S : E → E, ContDiffOn ℝ ∞ S (ball (A 0) (ρ / 4)) ∧
      (∀ z ∈ ball (A 0) (ρ / 4), S z ∈ ball 0 ρ ∧ A (S z) = z) ∧
      ∀ y ∈ ball (0 : E) ρ, A y ∈ ball (A 0) (ρ / 4) → S (A y) = y := by
  have := FiniteDimensional.complete ℝ E
  have hd : ∀ y ∈ ball (0 : E) ρ, HasFDerivAt A (fderiv ℝ A y) y := fun y hy =>
    ((hA.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have happ : ApproximatesLinearOn A (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) (ball 0 ρ)
      (1 / 2 : ℝ≥0) := fun x hx y hy => by
    simpa using (convex_ball (0 : E) ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (fun z hz => (hd z hz).hasFDerivWithinAt) hA' hy hx
  have hc : Subsingleton E ∨ (1 / 2 : ℝ≥0) <
      ‖((ContinuousLinearEquiv.refl ℝ E).symm : E →L[ℝ] E)‖₊⁻¹ := by
    rcases subsingleton_or_nontrivial E with h | h
    · exact .inl h
    · refine .inr ?_
      have : ‖((ContinuousLinearEquiv.refl ℝ E).symm : E →L[ℝ] E)‖₊ = 1 := by
        ext
        exact ContinuousLinearMap.norm_id
      rw [this]
      norm_num
  set Θ := happ.toOpenPartialHomeomorph A (ball 0 ρ) hc isOpen_ball
  have htar : ball (A 0) (ρ / 4) ⊆ Θ.target := fun z hz => by
    obtain ⟨y, hy, rfl⟩ := happ.surjOn_closedBall_of_nonlinearRightInverse
      ⟨id, 1, fun y => by simp, fun y => rfl⟩ (half_pos hρ).le
      (closedBall_subset_ball (half_lt_self hρ))
      (show z ∈ closedBall (A 0) _ from ball_subset_closedBall (by
        convert hz using 2
        norm_num
        ring))
    exact ⟨y, closedBall_subset_ball (half_lt_self hρ) hy, rfl⟩
  refine ⟨Θ.symm, fun z hz => ?_, fun z hz => ⟨Θ.map_target (htar hz), Θ.right_inv (htar hz)⟩,
    fun y hy _ => Θ.left_inv hy⟩
  have hy : Θ.symm z ∈ ball (0 : E) ρ := Θ.map_target (htar hz)
  have hinj : Function.Injective (fderiv ℝ A (Θ.symm z)) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h := (fderiv ℝ A (Θ.symm z) - ContinuousLinearMap.id ℝ E).le_of_opNorm_le
      (hA' _ hy) v
    rw [sub_apply, hv, ContinuousLinearMap.id_apply, zero_sub, norm_neg] at h
    exact norm_le_zero_iff.1 (by linarith)
  exact (Θ.contDiffAt_symm (f₀' := (LinearEquiv.ofInjectiveEndo
    (fderiv ℝ A (Θ.symm z) : E →ₗ[ℝ] E) hinj).toContinuousLinearEquiv) (htar hz) (hd _ hy)
      (hA.contDiffAt (isOpen_ball.mem_nhds hy))).contDiffWithinAt

/-- **A retraction onto a piece of a submanifold**, with bounds. -/
theorem exists_retraction {b : ℝ} (hb : 1 ≤ b) {G : E → V} {P : V →L[ℝ] E}
    (hG : ContDiffOn ℝ ∞ G (ball 0 1))
    (hGb : ∀ y ∈ ball 0 1, ‖fderiv ℝ G y‖ ≤ b ∧ ‖fderiv ℝ (fderiv ℝ G) y‖ ≤ b)
    (hP : ∀ v, P (fderiv ℝ G 0 v) = v) (hPb : ‖P‖ ≤ b) :
    ∃ g : V → V, ContDiffOn ℝ ∞ g (ball (G 0) (8 * b ^ 3)⁻¹) ∧
      (∀ x ∈ ball (G 0) (8 * b ^ 3)⁻¹, ‖fderiv ℝ g x‖ ≤ 12 * b ^ 5) ∧
      (∀ x ∈ ball (G 0) (8 * b ^ 3)⁻¹, ∀ x' ∈ ball (G 0) (8 * b ^ 3)⁻¹,
        ‖fderiv ℝ g x - fderiv ℝ g x'‖ ≤ 12 * b ^ 5 * ‖x - x'‖) ∧
      (∀ x ∈ ball (G 0) (8 * b ^ 3)⁻¹, ∃ y ∈ ball 0 1, g x = G y ∧
        ∀ v, ∃ w, fderiv ℝ g x v = fderiv ℝ G y w) ∧
      ∀ y ∈ ball 0 (2 * b ^ 2)⁻¹, G y ∈ ball (G 0) (8 * b ^ 3)⁻¹ → g (G y) = G y := by
  have hb0 : 0 < b := by linarith
  set ρ : ℝ := (2 * b ^ 2)⁻¹ with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
  have hsub : ball (0 : E) ρ ⊆ ball 0 1 := ball_subset_ball hρ1
  have hG1 : ∀ y ∈ ball (0 : E) 1, HasFDerivAt G (fderiv ℝ G y) y := fun y hy =>
    ((hG.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have hG2 : ∀ y ∈ ball (0 : E) 1, ∀ y' ∈ ball (0 : E) 1,
      ‖fderiv ℝ G y - fderiv ℝ G y'‖ ≤ b * ‖y - y'‖ := fun y hy y' hy' =>
    (convex_ball (0 : E) 1).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun z hz =>
      ((hG.fderiv_of_isOpen isOpen_ball (m := ∞) (by simp)).contDiffAt
        (isOpen_ball.mem_nhds hz)).differentiableAt (by simp)) (fun z hz => (hGb z hz).2) hy' hy
  have hA1 : ∀ y ∈ ball (0 : E) 1, HasFDerivAt (P ∘ G) (P.comp (fderiv ℝ G y)) y := fun y hy =>
    P.hasFDerivAt.comp y (hG1 y hy)
  -- the derivative of `P ∘ G` is close to the identity
  have hA2 : ∀ y ∈ ball (0 : E) ρ, ‖fderiv ℝ (P ∘ G) y - ContinuousLinearMap.id ℝ E‖ ≤ 1 / 2 :=
    fun y hy => by
    rw [(hA1 y (hsub hy)).fderiv, show P.comp (fderiv ℝ G y) - ContinuousLinearMap.id ℝ E =
      P.comp (fderiv ℝ G y - fderiv ℝ G 0) from ContinuousLinearMap.ext fun v => by simp [hP]]
    refine (P.opNorm_comp_le _).trans ?_
    have h1 := hG2 y (hsub hy) 0 (mem_ball_self one_pos)
    rw [sub_zero] at h1
    rw [mem_ball_zero_iff] at hy
    calc ‖P‖ * ‖fderiv ℝ G y - fderiv ℝ G 0‖ ≤ b * (b * ρ) := by gcongr; exact h1.trans (by gcongr)
      _ = 1 / 2 := by rw [hρ]; field_simp
  obtain ⟨S, hS, hS1, hS2⟩ := exists_inverse_of_norm_fderiv_sub_le hρ0
    ((P.contDiff.comp_contDiffOn hG).mono hsub) hA2
  set U := ball (G 0) (8 * b ^ 3)⁻¹
  have hPU : ∀ x ∈ U, P x ∈ ball ((P ∘ G) 0) (ρ / 4) := fun x hx => by
    rw [mem_ball_iff_norm, Function.comp_apply, ← map_sub]
    refine (P.le_of_opNorm_le hPb _).trans_lt ?_
    calc b * ‖x - G 0‖ < b * (8 * b ^ 3)⁻¹ := by gcongr; exact mem_ball_iff_norm.1 hx
      _ = ρ / 4 := by rw [hρ]; field_simp; norm_num
  set h : V → E := S ∘ P
  have hh : ContDiffOn ℝ ∞ h U := hS.comp P.contDiff.contDiffOn hPU
  have hhm : ∀ x ∈ U, h x ∈ ball (0 : E) ρ := fun x hx => (hS1 _ (hPU x hx)).1
  have hh1 : ∀ x ∈ U, HasFDerivAt h (fderiv ℝ h x) x := fun x hx =>
    ((hh.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  -- the derivative of the coordinates solves a linear equation
  have heq : ∀ x ∈ U, ∀ v, P (fderiv ℝ G (h x) (fderiv ℝ h x v)) = P v := fun x hx v => by
    have h1 : HasFDerivAt ((P ∘ G) ∘ h) P x := P.hasFDerivAt.congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun y hy => (hS1 _ (hPU y hy)).2)
    exact DFunLike.congr_fun (((hA1 _ (hsub (hhm x hx))).comp x (hh1 x hx)).unique h1) v
  have hinv : ∀ y ∈ ball (0 : E) ρ, ∀ w, ‖w‖ ≤ 2 * ‖P (fderiv ℝ G y w)‖ := fun y hy w => by
    have h1 := (fderiv ℝ (P ∘ G) y - ContinuousLinearMap.id ℝ E).le_of_opNorm_le (hA2 y hy) w
    rw [(hA1 y (hsub hy)).fderiv, sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply] at h1
    have h2 := norm_sub_norm_le w (P (fderiv ℝ G y w))
    rw [norm_sub_rev] at h1
    linarith
  have hh2 : ∀ x ∈ U, ‖fderiv ℝ h x‖ ≤ 2 * b := fun x hx =>
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => by
      refine (hinv _ (hhm x hx) _).trans ?_
      rw [heq x hx, mul_assoc]
      gcongr
      exact P.le_of_opNorm_le hPb v
  have hh3 : ∀ x ∈ U, ∀ x' ∈ U, ‖h x - h x'‖ ≤ 2 * b * ‖x - x'‖ := fun x hx x' hx' =>
    (convex_ball (G 0) _).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun z hz => (hh1 z hz).differentiableAt) hh2 hx' hx
  have hG3 : ∀ x ∈ U, ∀ x' ∈ U,
      ‖fderiv ℝ G (h x) - fderiv ℝ G (h x')‖ ≤ 2 * b ^ 2 * ‖x - x'‖ := fun x hx x' hx' =>
    (hG2 _ (hsub (hhm x hx)) _ (hsub (hhm x' hx'))).trans
      ((mul_le_mul_of_nonneg_left (hh3 x hx x' hx') hb0.le).trans_eq (by ring))
  have hh4 : ∀ x ∈ U, ∀ x' ∈ U, ‖fderiv ℝ h x - fderiv ℝ h x'‖ ≤ 8 * b ^ 4 * ‖x - x'‖ :=
    fun x hx x' hx' => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => by
      refine (hinv _ (hhm x hx) _).trans ?_
      have h1 : P (fderiv ℝ G (h x) ((fderiv ℝ h x - fderiv ℝ h x') v)) =
          P ((fderiv ℝ G (h x') - fderiv ℝ G (h x)) (fderiv ℝ h x' v)) := by
        rw [sub_apply, sub_apply, map_sub, map_sub, map_sub, heq x hx, heq x' hx']
      rw [h1]
      calc 2 * ‖P ((fderiv ℝ G (h x') - fderiv ℝ G (h x)) (fderiv ℝ h x' v))‖
          ≤ 2 * (b * (2 * b ^ 2 * ‖x' - x‖ * (2 * b * ‖v‖))) := by
            gcongr
            refine (P.le_of_opNorm_le hPb _).trans ?_
            gcongr
            exact (ContinuousLinearMap.le_of_opNorm_le _ (hG3 x' hx' x hx) _).trans
              (by gcongr; exact ContinuousLinearMap.le_of_opNorm_le _ (hh2 x' hx') v)
        _ = 8 * b ^ 4 * ‖x - x'‖ * ‖v‖ := by rw [norm_sub_rev x']; ring
  have hg1 : ∀ x ∈ U, fderiv ℝ (G ∘ h) x = (fderiv ℝ G (h x)).comp (fderiv ℝ h x) :=
    fun x hx => ((hG1 _ (hsub (hhm x hx))).comp x (hh1 x hx)).fderiv
  refine ⟨G ∘ h, hG.comp hh fun x hx => hsub (hhm x hx), fun x hx => ?_, fun x hx x' hx' => ?_,
    fun x hx => ⟨h x, hsub (hhm x hx), rfl, fun v => ⟨fderiv ℝ h x v, by rw [hg1 x hx]; rfl⟩⟩,
    fun y hy hGy => congrArg G (hS2 y hy (hPU _ hGy))⟩
  · rw [hg1 x hx]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc ‖fderiv ℝ G (h x)‖ * ‖fderiv ℝ h x‖ ≤ b * (2 * b) := by
          gcongr
          exacts [(hGb _ (hsub (hhm x hx))).1, hh2 x hx]
      _ ≤ 12 * b ^ 5 := by nlinarith [pow_le_pow_right₀ hb (show 2 ≤ 5 by norm_num), pow_pos hb0 5]
  · rw [hg1 x hx, hg1 x' hx', show (fderiv ℝ G (h x)).comp (fderiv ℝ h x) -
      (fderiv ℝ G (h x')).comp (fderiv ℝ h x') =
        (fderiv ℝ G (h x) - fderiv ℝ G (h x')).comp (fderiv ℝ h x) +
          (fderiv ℝ G (h x')).comp (fderiv ℝ h x - fderiv ℝ h x') from
      ContinuousLinearMap.ext fun v => by simp]
    refine (norm_add_le _ _).trans ((add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
      (ContinuousLinearMap.opNorm_comp_le _ _)).trans ?_)
    calc ‖fderiv ℝ G (h x) - fderiv ℝ G (h x')‖ * ‖fderiv ℝ h x‖ +
          ‖fderiv ℝ G (h x')‖ * ‖fderiv ℝ h x - fderiv ℝ h x'‖
        ≤ 2 * b ^ 2 * ‖x - x'‖ * (2 * b) + b * (8 * b ^ 4 * ‖x - x'‖) := by
          gcongr
          exacts [hG3 x hx x' hx', hh2 x hx, (hGb _ (hsub (hhm x' hx'))).1, hh4 x hx x' hx']
      _ = (4 * b ^ 3 + 8 * b ^ 5) * ‖x - x'‖ := by ring
      _ ≤ 12 * b ^ 5 * ‖x - x'‖ := by
          gcongr
          linarith [pow_le_pow_right₀ hb (show 3 ≤ 5 by norm_num)]

end BareCurves
