/-
Rotations of the solutions of semilinear equations.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Rotations of solutions

An action of the circle on a Hilbert space which commutes with a diagonal operator takes solutions
of equations to solutions.  A rotation by an angle which depends on the time adds the generator,
times the derivative of the angle, to the equation.

## Main results

* `SemilinearFlow.IsCircleAction.rotate_rotate`: angles add.
* `SemilinearFlow.IsCircleAction.inner_rotate`: rotations are isometries.
* `SemilinearFlow.IsCircleAction.isSolution_rotate`: rotations of solutions.
* `SemilinearFlow.fderiv_rotate`: the derivative of an equivariant map.
-/

open Filter Topology
open FarTopology.InstantonClosed.Cylinder (IsSolution)
open FurtherProofs.InstantonKnot (IsDiagonal)
open scoped RealInnerProductSpace

noncomputable section

namespace SemilinearFlow

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : HilbertBasis ι ℝ H}
  {lam : ι → ℝ} {J : H →L[ℝ] H}

theorem rotate_apply (θ : ℝ) (x : H) :
    rotate J θ x = x + Real.sin θ • J x + (1 - Real.cos θ) • J (J x) := rfl

@[simp]
theorem rotate_zero : rotate J 0 = ContinuousLinearMap.id ℝ H := by
  ext x
  simp [rotate_apply]

namespace IsCircleAction

variable (hJ : IsCircleAction b lam J)
include hJ

theorem inner_self (x : H) : ⟪J x, x⟫ = 0 := by
  have h := hJ.inner_left x x
  rw [real_inner_comm (J x) x] at h
  linarith [real_inner_comm x (J x)]

/-- The generator after a rotation. -/
theorem apply_rotate (θ : ℝ) (x : H) :
    J (rotate J θ x) = Real.cos θ • J x + Real.sin θ • J (J x) := by
  rw [rotate_apply, map_add, map_add, map_smul, map_smul, hJ.apply_apply_apply]
  module

theorem rotate_comm (θ : ℝ) (x : H) : rotate J θ (J x) = J (rotate J θ x) := by
  rw [hJ.apply_rotate, rotate_apply, hJ.apply_apply_apply]
  module

/-- **Angles add.** -/
theorem rotate_rotate (θ φ : ℝ) (x : H) : rotate J θ (rotate J φ x) = rotate J (θ + φ) x := by
  rw [rotate_apply θ, hJ.apply_rotate, map_add, map_smul, map_smul, hJ.apply_apply_apply,
    rotate_apply, rotate_apply, Real.sin_add, Real.cos_add]
  module

theorem rotate_neg_rotate (θ : ℝ) (x : H) : rotate J (-θ) (rotate J θ x) = x := by
  rw [hJ.rotate_rotate, neg_add_cancel, rotate_zero, ContinuousLinearMap.id_apply]

theorem rotate_rotate_neg (θ : ℝ) (x : H) : rotate J θ (rotate J (-θ) x) = x := by
  rw [hJ.rotate_rotate, add_neg_cancel, rotate_zero, ContinuousLinearMap.id_apply]

theorem inner_rotate_left (θ : ℝ) (x y : H) : ⟪rotate J θ x, y⟫ = ⟪x, rotate J (-θ) y⟫ := by
  simp only [rotate_apply, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, hJ.inner_left, Real.sin_neg, Real.cos_neg]
  ring

/-- **Rotations are isometries.** -/
theorem inner_rotate (θ : ℝ) (x y : H) : ⟪rotate J θ x, rotate J θ y⟫ = ⟪x, y⟫ := by
  rw [hJ.inner_rotate_left, hJ.rotate_neg_rotate]

theorem norm_rotate (θ : ℝ) (x : H) : ‖rotate J θ x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_real_inner, hJ.inner_rotate, ← norm_eq_sqrt_real_inner]

end IsCircleAction

/-- The product of a solution with a function of the time. -/
theorem isSolution_smul {f v : ℝ → H} (h : IsSolution b lam f v) {τ τ' : ℝ → ℝ}
    (hτ : ∀ t, HasDerivAt τ (τ' t) t) :
    IsSolution b lam (fun t => τ t • f t + τ' t • v t) fun t => τ t • v t := fun k t => by
  simp only [inner_add_right, real_inner_smul_right]
  exact ((hτ t).mul (h k t)).congr_deriv (by ring)

namespace IsCircleAction

variable (hJ : IsCircleAction b lam J) (hfin : ∀ r : ℝ, ∃ F : Finset ι, ∀ k ∉ F, r ≤ |lam k|)
include hJ hfin

/-- The generator takes solutions to solutions. -/
theorem isSolution_apply {f v : ℝ → H} (h : IsSolution b lam f v) :
    IsSolution b lam (fun t => J (f t)) fun t => J (v t) := fun k t => by
  obtain ⟨F, hF⟩ := hfin (|lam k| + 1)
  -- the image of a vector of the basis is an eigenvector
  have h1 (j : ι) : lam k * ⟪b j, J (b k)⟫ = lam j * ⟪b j, J (b k)⟫ := by
    classical
    have h2 : IsDiagonal b lam (b k) (lam k • b k) := fun j => by
      rw [real_inner_smul_right, orthonormal_iff_ite.1 b.orthonormal]
      split_ifs with h
      · rw [h]
      · ring
    have h3 := hJ.isDiagonal h2 j
    rwa [map_smul, real_inner_smul_right] at h3
  have h2 (x : H) : ⟪b k, J x⟫ = -∑ j ∈ F, ⟪b j, J (b k)⟫ * ⟪b j, x⟫ := by
    have h3 : ⟪b k, J x⟫ = -⟪J (b k), x⟫ := by rw [hJ.inner_left, neg_neg]
    rw [h3, ← (b.hasSum_inner_mul_inner (J (b k)) x).tsum_eq, tsum_eq_sum (s := F) fun j hj => ?_]
    · exact congrArg _ (Finset.sum_congr rfl fun j _ => by rw [real_inner_comm])
    · have h4 : ⟪b j, J (b k)⟫ = 0 := by
        by_contra h5
        have h6 := hF j hj
        rw [← mul_right_cancel₀ h5 (h1 j)] at h6
        linarith
      rw [real_inner_comm, h4, zero_mul]
  simp only [h2]
  refine (HasDerivAt.fun_sum fun j _ => (h j t).const_mul ⟪b j, J (b k)⟫).fun_neg.congr_deriv ?_
  rw [mul_neg, sub_neg_eq_add, Finset.mul_sum, neg_add_eq_sub, ← Finset.sum_sub_distrib,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by linear_combination -⟪b j, v t⟫ * h1 j

/-- **Rotations of solutions** by an angle which depends on the time. -/
theorem isSolution_rotate {f v : ℝ → H} (h : IsSolution b lam f v) {θ θ' : ℝ → ℝ}
    (hθ : ∀ t, HasDerivAt θ (θ' t) t) :
    IsSolution b lam (fun t => rotate J (θ t) (f t) + θ' t • J (rotate J (θ t) (v t)))
      fun t => rotate J (θ t) (v t) := by
  have h1 := hJ.isSolution_apply hfin h
  have h2 := (h.add (isSolution_smul h1 fun t => (hθ t).sin)).add
    (isSolution_smul (hJ.isSolution_apply hfin h1) fun t => (hθ t).cos.const_sub 1)
  convert h2 using 2 with t
  · rw [hJ.apply_rotate, rotate_apply]
    simp only [Pi.add_apply]
    module
  · rfl

end IsCircleAction

section Equivariant

variable {U : Set H} {N : H → H}

/-- The derivative of a rotation in the angle. -/
theorem IsCircleAction.hasDerivAt_rotate (hJ : IsCircleAction b lam J) (x : H) (θ : ℝ) :
    HasDerivAt (fun θ => rotate J θ x) (J (rotate J θ x)) θ := by
  refine (((hasDerivAt_const θ x).add ((Real.hasDerivAt_sin θ).smul_const (J x))).add
    (((Real.hasDerivAt_cos θ).const_sub 1).smul_const (J (J x)))).congr_deriv ?_
  rw [hJ.apply_rotate]
  module

variable (hU : IsOpen U) (hN : DifferentiableOn ℝ N U)
  (hNJ : ∀ θ, ∀ x ∈ U, rotate J θ x ∈ U ∧ N (rotate J θ x) = rotate J θ (N x))
include hU hN hNJ

/-- **The derivative of an equivariant map** is equivariant. -/
theorem fderiv_rotate {x : H} (hx : x ∈ U) (θ : ℝ) (u : H) :
    fderiv ℝ N (rotate J θ x) (rotate J θ u) = rotate J θ (fderiv ℝ N x u) := by
  have h (y : H) (hy : y ∈ U) : HasFDerivAt N (fderiv ℝ N y) y :=
    (hN.differentiableAt (hU.mem_nhds hy)).hasFDerivAt
  have h1 := (h _ (hNJ θ x hx).1).comp x (rotate J θ).hasFDerivAt
  have h2 := (rotate J θ).hasFDerivAt.comp x (h x hx)
  exact congrArg (· u) (h1.unique (h2.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (hU.mem_nhds hx) fun y hy => (hNJ θ y hy).2)))

/-- The derivative of an equivariant map in the direction of the circle. -/
theorem IsCircleAction.fderiv_apply (hJ : IsCircleAction b lam J) {x : H} (hx : x ∈ U) :
    fderiv ℝ N x (J x) = J (N x) := by
  have h1 := hJ.hasDerivAt_rotate x 0
  have h2 := hJ.hasDerivAt_rotate (N x) 0
  simp only [rotate_zero, ContinuousLinearMap.id_apply] at h1 h2
  have h3 : HasFDerivAt N (fderiv ℝ N x) (rotate J 0 x) := by
    rw [rotate_zero]
    exact (hN.differentiableAt (hU.mem_nhds hx)).hasFDerivAt
  exact (h3.comp_hasDerivAt 0 h1).unique (h2.congr_of_eventuallyEq
    (Eventually.of_forall fun θ => (hNJ θ x hx).2))

end Equivariant

end SemilinearFlow
