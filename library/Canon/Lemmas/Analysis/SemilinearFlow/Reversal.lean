/-
Semilinear flows with the opposite direction of time.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.Rotation

/-!
# The opposite direction of time

Read backwards, a flow line of the equation `y' + D y + N y = 0` is a flow line of the equation with
`-D` and `-N`.  Rest points stay hyperbolic modulo the circle.

## Main results

* `SemilinearFlow.isSolution_reverse`: solutions.
* `SemilinearFlow.IsFlowLine.reverse`: flow lines.
* `SemilinearFlow.IsHyperbolicAt.reverse`: rest points.
-/

open Filter Topology
open FarTopology.InstantonClosed.Cylinder (IsSolution)
open FurtherProofs.InstantonKnot (IsDiagonal IsEigenvalueAt)
open scoped RealInnerProductSpace

noncomputable section

namespace SemilinearFlow

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : HilbertBasis ι ℝ H}
  {lam : ι → ℝ} {J : H →L[ℝ] H} {N : H → H}

/-- The values of the opposite of a diagonal operator. -/
theorem isDiagonal_neg_iff {x p : H} : IsDiagonal b (-lam) x p ↔ IsDiagonal b lam x (-p) :=
  forall_congr' fun k => by rw [inner_neg_right, Pi.neg_apply, neg_mul, neg_eq_iff_eq_neg]

/-- The eigenvalues of the opposite operator. -/
theorem isEigenvalueAt_reverse {B : H →L[ℝ] H} {m τ : ℝ} (h : IsEigenvalueAt b lam B m τ) :
    IsEigenvalueAt b (-lam) (-B) (-m) (-τ) := by
  obtain ⟨u, v, p, q, h0, hu, hv, h1, h2⟩ := h
  refine ⟨u, v, -p, -q, h0, isDiagonal_neg_iff.2 (by rwa [neg_neg]),
    isDiagonal_neg_iff.2 (by rwa [neg_neg]), ?_, ?_⟩
  · rw [_root_.neg_apply, ← neg_add, h1]
    module
  · rw [_root_.neg_apply, ← neg_add, h2]
    module

/-- The action of the circle for the opposite diagonal operator. -/
theorem IsCircleAction.reverse (hJ : IsCircleAction b lam J) : IsCircleAction b (-lam) J where
  inner_left := hJ.inner_left
  apply_apply_apply := hJ.apply_apply_apply
  isDiagonal h := isDiagonal_neg_iff.2 <| by
    rw [← map_neg]
    exact hJ.isDiagonal (isDiagonal_neg_iff.1 h)

/-- **Solutions** read backwards. -/
theorem isSolution_reverse {f v : ℝ → H} (h : IsSolution b lam f v) :
    IsSolution b (-lam) (fun t => -f (-t)) fun t => v (-t) := fun k t => by
  refine ((h k (-t)).scomp t (hasDerivAt_neg t)).congr_deriv ?_
  simp only [inner_neg_right, Pi.neg_apply, smul_eq_mul]
  ring

/-- **Flow lines** read backwards. -/
theorem IsFlowLine.reverse {x x' : H} {y : ℝ → H} (h : IsFlowLine b lam N x x' y) :
    IsFlowLine b (-lam) (-N) x' x fun t => y (-t) where
  continuous := h.continuous.comp continuous_neg
  isSolution := isSolution_reverse h.isSolution
  tendsto_atBot := h.tendsto_atTop.comp tendsto_neg_atBot_atTop
  tendsto_atTop := h.tendsto_atBot.comp tendsto_neg_atTop_atBot

/-- **Hyperbolic rest points** stay hyperbolic. -/
theorem IsHyperbolicAt.reverse (hJ : IsCircleAction b lam J) {x : H}
    (h : IsHyperbolicAt b lam J N x) (hN : fderiv ℝ N x (J x) = J (N x)) :
    IsHyperbolicAt b (-lam) J (-N) x := by
  refine ⟨isDiagonal_neg_iff.2 (by simpa using h.1), h.2.1, fun τ => ?_⟩
  rintro ⟨u, v, p, q, h0, hu, hv, h1, h2⟩
  have hlin (N : H → H) (w : H) : linearTerm J N x w = fderiv ℝ N x w + ⟪J x, w⟫ • J x := rfl
  rw [hlin, fderiv_neg, _root_.neg_apply] at h1 h2
  set β := ⟪J x, J x⟫ with hβ
  have hβ0 : 0 < β := real_inner_self_pos.2 h.2.1
  have hτ : 0 < β ^ 2 + τ ^ 2 := by positivity
  obtain ⟨c, d, e1, e2⟩ : ∃ c d : ℝ, 2 * ⟪J x, u⟫ + c * β = τ * d ∧
      2 * ⟪J x, v⟫ + d * β = -τ * c := by
    refine ⟨-2 * (⟪J x, u⟫ * β + ⟪J x, v⟫ * τ) / (β ^ 2 + τ ^ 2),
      -2 * (⟪J x, v⟫ * β - ⟪J x, u⟫ * τ) / (β ^ 2 + τ ^ 2), ?_, ?_⟩ <;> field_simp <;> ring
  have hD := hJ.isDiagonal h.1
  have hadd {w r : H} (hw : IsDiagonal b (-lam) w r) (c : ℝ) :
      IsDiagonal b lam (w + c • J x) (-r + c • J (-N x)) := fun k => by
    rw [inner_add_right, inner_add_right, isDiagonal_neg_iff.1 hw k, hD.smul c k, mul_add]
  refine h.2.2 (-τ) ⟨u + c • J x, v + d • J x, -p + c • J (-N x), -q + d • J (-N x),
    fun h3 => h0 ?_, hadd hu c, hadd hv d, ?_, ?_⟩
  · have h4 {w : H} {c : ℝ} (hw : w + c • J x = 0) : ⟪J x, w⟫ = -c * β := by
      rw [eq_neg_of_add_eq_zero_left hw, inner_neg_right, real_inner_smul_right, neg_mul]
    rw [h4 h3.1] at e1
    rw [h4 h3.2] at e2
    have h5 : c = 0 := by
      refine (mul_eq_zero_iff_left hτ.ne').1 ?_
      linear_combination -β * e1 + τ * e2
    have h6 : d = 0 := by
      refine (mul_eq_zero_iff_left hτ.ne').1 ?_
      linear_combination -β * e2 - τ * e1
    simpa [h5, h6] using h3
  · rw [← eq_sub_iff_add_eq] at h1
    rw [hlin, map_add, map_smul, hN, inner_add_right, real_inner_smul_right, ← hβ, h1, map_neg]
    linear_combination (norm := module) e1 • J x
  · rw [← eq_sub_iff_add_eq] at h2
    rw [hlin, map_add, map_smul, hN, inner_add_right, real_inner_smul_right, ← hβ, h2, map_neg]
    linear_combination (norm := module) e2 • J x

end SemilinearFlow
