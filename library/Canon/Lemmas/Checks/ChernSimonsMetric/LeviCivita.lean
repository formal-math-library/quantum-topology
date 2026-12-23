/-
The Chern–Simons form of a frame that comes from a map to SL(2, ℂ).
-/
import Canon.Lemmas.Checks.ChernSimonsMetric.Algebra
import Canon.Lemmas.Checks.ChernSimonsMetric.Cartan
import Canon.Lemmas.Manifold.DifferentialForm.Local

/-!
# Frames with the velocities of a Maurer–Cartan form as coframe

Let `Θ` be a form on `ℝ³` with traceless complex matrices as values that solves the Maurer–Cartan
equation, and let the coframe of a frame be the velocity of `Θ`, or its negative.  Then the
Levi-Civita connection of the frame is the rotation of `Θ`.

## Main results

* `Checks.ChernSimonsMetric.frameConnectionEntry_eq_matrixForm`
* `Checks.ChernSimonsMetric.matrixChernSimonsForm_eq`: the Chern–Simons form of the connection is
  eight times the real part of `-1/6 tr (Θ³)`.
-/

open Set Manifold Hyperbolic.GaugeVolumeForm
open scoped Manifold ContDiff

noncomputable section

namespace Checks.ChernSimonsMetric

variable {Θ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ × ℂ × ℂ}

/-- The one-form that a linear function of the matrix makes of a matrix-valued form. -/
def matrixForm (Θ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ × ℂ × ℂ)
    (l : ℂ × ℂ × ℂ →L[ℝ] ℝ) :
    (x : EuclideanSpace ℝ (Fin 3)) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ := fun x =>
  ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 3)) ℝ (0 : Fin 1) (l.comp (Θ x))

/-- The value of the one-form. -/
theorem matrixForm_apply (l : ℂ × ℂ × ℂ →L[ℝ] ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (v : TangentSpace (𝓡 3) x) :
    matrixForm Θ l x ![v] = l (Θ x v) :=
  rfl

/-- The differential of the one-form, by the Maurer–Cartan equation. -/
theorem extDeriv_matrixForm (hΘ : ContDiff ℝ ∞ Θ)
    (hmc : ∀ y u v, fderiv ℝ Θ y u v - fderiv ℝ Θ y v u = -bracket (Θ y u) (Θ y v))
    (l : ℂ × ℂ × ℂ →L[ℝ] ℝ) (x : EuclideanSpace ℝ (Fin 3)) (u v : TangentSpace (𝓡 3) x) :
    Manifold.extDeriv (𝓡 3) (matrixForm Θ l) x ![u, v] = -l (bracket (Θ x u) (Θ x v)) := by
  have hd := (hΘ.differentiable (by simp) x)
  have hη : DifferentiableAt ℝ (fun x => (show EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] ℝ from
      matrixForm Θ l x)) x :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 3)) (F := ℝ)
      (0 : Fin 1)).toContinuousLinearEquiv.differentiableAt.comp x
      ((differentiableAt_const l).clm_comp hd)
  have hval : ∀ u v, fderiv ℝ (fun y => l (Θ y v)) x u = l (fderiv ℝ Θ x u v) := fun u v => by
    have h := l.hasFDerivAt.comp x (hd.hasFDerivAt.clm_apply (hasFDerivAt_const v x))
    refine (DFunLike.congr_fun h.fderiv u).trans ?_
    simp
  refine (Manifold.extDeriv_oneForm_apply hη u v).trans
    ((congrArg₂ (· - ·) (hval u v) (hval v u)).trans ?_)
  exact (map_sub l _ _).symm.trans ((congrArg l (hmc x u v)).trans (map_neg l _))

variable {e : Fin 3 → (x : EuclideanSpace ℝ (Fin 3)) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {ε : ℝ}

/-- **The Levi-Civita connection of the frame is the rotation of the form.** -/
theorem frameConnectionEntry_eq_matrixForm (hΘ : ContDiff ℝ ∞ Θ)
    (hmc : ∀ y u v, fderiv ℝ Θ y u v - fderiv ℝ Θ y v u = -bracket (Θ y u) (Θ y v))
    (hco : ∀ k x v, he.coeff k x v = ε * velocity k (Θ x v)) (k j : Fin 3) :
    frameConnectionEntry he k j = matrixForm Θ (rotation k j) := by
  have hcof : ∀ k, coframe he k = matrixForm Θ (ε • velocity k) := fun k => by
    funext x
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [show v = ![v 0] from funext fun i => by fin_cases i; rfl, coframe_apply, hco]
    rfl
  have hδ : ∀ x i j, ε * velocity j (Θ x (e i x)) = if i = j then 1 else 0 := fun x i j => by
    rw [← hco, ← coframe_apply, coframe, ofFrame_apply_frame]
  funext x
  refine frameConnectionEntry_eq_of_structure he (A := fun k j => matrixForm Θ (rotation k j))
    (fun k j v => ?_) (fun k i j => ?_) k j
  · exact rotation_skew k j _
  · rw [hcof, extDeriv_matrixForm hΘ hmc]
    show -(ε * velocity k _) = _
    rw [velocity_bracket, Finset.mul_sum]
    simp only [mul_sub, mul_left_comm ε, hδ]
    simp [Finset.sum_sub_distrib]
    rfl

/-- **The Chern–Simons form of the frame** is eight times the real part of `-1/6 tr (Θ³)`. -/
theorem matrixChernSimonsForm_eq (hΘ : ContDiff ℝ ∞ Θ)
    (hmc : ∀ y u v, fderiv ℝ Θ y u v - fderiv ℝ Θ y v u = -bracket (Θ y u) (Θ y v))
    (hco : ∀ k x v, he.coeff k x v = ε * velocity k (Θ x v)) (x : EuclideanSpace ℝ (Fin 3))
    (u v w : TangentSpace (𝓡 3) x) :
    matrixChernSimonsForm (frameConnectionEntry he) x ![u, v, w] =
      8 * (-det₃ (Θ x u).1 (Θ x u).2.1 (Θ x u).2.2 (Θ x v).1 (Θ x v).2.1 (Θ x v).2.2
        (Θ x w).1 (Θ x w).2.1 (Θ x w).2.2).re := by
  rw [← trace_rotation_eq, show frameConnectionEntry he = fun k j => matrixForm Θ (rotation k j)
    from funext₂ (frameConnectionEntry_eq_matrixForm he hΘ hmc hco)]
  simp only [matrixChernSimonsForm, Finset.sum_apply, Pi.add_apply, Pi.smul_apply,
    ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, wedgeOne_apply_two, wedgeOne_apply_one,
    ContinuousLinearMap.mul_apply', extDeriv_matrixForm hΘ hmc, matrixForm_apply, smul_eq_mul]

end Checks.ChernSimonsMetric

end
