/-
Operators whose formal adjoint is bounded below.
-/
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Operators whose formal adjoint is bounded below

A linear map `A` from a space of test vectors to a Hilbert space stands for the formal adjoint of an
operator, and a map `J` for the inclusion of the test vectors. If `J` is bounded by `A` the weak
equation `⟪x, A y⟫ = ⟪f, J y⟫` has a solution `x` for every `f`, and every solution differs from one
of norm at most a multiple of that of `f` by a vector orthogonal to the values of `A`.

## Main results

* `LinearMap.exists_inner_eq_of_norm_le`: solutions of the weak equation.
* `LinearMap.exists_add_eq_of_norm_le`: the bound of the solutions.
-/

open Submodule

namespace LinearMap

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [AddCommGroup E] [Module 𝕜 E]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  {A J : E →ₗ[𝕜] H} {C : ℝ}

/-- If `J` is bounded by `A`, the weak equation has a solution for every right hand side. -/
theorem exists_inner_eq_of_norm_le (h : ∀ y, ‖J y‖ ≤ C * ‖A y‖) (f : H) :
    ∃ x : H, ∀ y, inner 𝕜 x (A y) = inner 𝕜 f (J y) := by
  set ℓ : E →ₗ[𝕜] 𝕜 := (innerSL 𝕜 f).toLinearMap ∘ₗ J
  have hℓ : ∀ y, ‖ℓ y‖ ≤ ‖f‖ * C * ‖A y‖ := fun y => by
    rw [mul_assoc]
    exact (norm_inner_le_norm f (J y)).trans (mul_le_mul_of_nonneg_left (h y) (norm_nonneg f))
  have hker : ker A ≤ ker ℓ := fun y hy => by
    have := hℓ y
    rw [mem_ker.1 hy, norm_zero, mul_zero] at this
    exact norm_le_zero_iff.1 this
  set g : range A →ₗ[𝕜] 𝕜 := (ker A).liftQ ℓ hker ∘ₗ A.quotKerEquivRange.symm.toLinearMap
  have hg : ∀ y, g ⟨A y, mem_range_self A y⟩ = ℓ y := fun y => by
    have : A.quotKerEquivRange.symm ⟨A y, mem_range_self A y⟩ = (ker A).mkQ y :=
      A.quotKerEquivRange.symm_apply_eq.2 rfl
    simp [g, this]
  obtain ⟨G, hG, -⟩ := exists_extension_norm_eq (range A) (g.mkContinuous (‖f‖ * C) (by
    rintro ⟨-, y, rfl⟩
    rw [hg]
    exact hℓ y))
  refine ⟨(InnerProductSpace.toDual 𝕜 H).symm G, fun y => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  exact (hG ⟨A y, mem_range_self A y⟩).trans (hg y)

/-- If `J` is bounded by `A`, a solution of the weak equation is bounded by the right hand side up
to a vector orthogonal to the values of `A`. -/
theorem exists_add_eq_of_norm_le (hC : 0 ≤ C) (h : ∀ y, ‖J y‖ ≤ C * ‖A y‖) {x f : H}
    (hx : ∀ y, inner 𝕜 x (A y) = inner 𝕜 f (J y)) :
    ∃ v w : H, v + w = x ∧ ‖v‖ ≤ C * ‖f‖ ∧ (∀ y, inner 𝕜 w (A y) = 0) ∧
      ∀ u : H, (∀ y, inner 𝕜 u (A y) = 0) → inner 𝕜 u v = 0 := by
  set K := (range A).topologicalClosure
  have hK : ∀ u ∈ Kᗮ, ∀ y, inner 𝕜 u (A y) = 0 := fun u hu y =>
    K.inner_left_of_mem_orthogonal (le_topologicalClosure _ (mem_range_self A y)) hu
  have hw := K.sub_starProjection_mem_orthogonal x
  set v := K.starProjection x
  have hv : v ∈ K := K.starProjection_apply_mem x
  have hle : ∀ u ∈ K, ‖inner 𝕜 v u‖ ≤ C * ‖f‖ * ‖u‖ := fun u hu => by
    refine closure_minimal (s := (range A : Set H)) (t := {u | ‖inner 𝕜 v u‖ ≤ C * ‖f‖ * ‖u‖})
      ?_ (isClosed_le (by fun_prop) (by fun_prop)) hu
    rintro - ⟨y, rfl⟩
    have h1 : inner 𝕜 v (A y) = inner 𝕜 f (J y) := by
      have := hK _ hw y
      rwa [inner_sub_left, hx, sub_eq_zero, eq_comm] at this
    rw [Set.mem_ofPred_eq, h1]
    nlinarith [norm_inner_le_norm (𝕜 := 𝕜) f (J y), h y, norm_nonneg f]
  refine ⟨v, x - v, add_sub_cancel _ _, ?_, hK _ hw, fun u hu => ?_⟩
  · have h1 := hle v hv
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, sq] at h1
    rcases (norm_nonneg v).eq_or_lt' with h0 | h0
    · rw [h0]
      positivity
    · exact le_of_mul_le_mul_right h1 h0
  · refine closure_minimal (s := (range A : Set H)) (t := {v | inner 𝕜 u v = 0}) ?_
      (isClosed_eq (by fun_prop) continuous_const) hv
    rintro - ⟨y, rfl⟩
    exact hu y

end LinearMap
