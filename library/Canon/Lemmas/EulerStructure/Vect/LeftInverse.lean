/-
Left inverses of continuous families of injective linear maps.
-/
import Canon.Lemmas.Analysis.EndomorphismInverse
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Ring.Units

/-!
# The orthogonal left inverse of an injective linear map

For an injective linear map `A` between finite-dimensional real inner product spaces the map
`(A* A)⁻¹ A*` is a left inverse, it depends continuously on `A`, and `A (A* A)⁻¹ A*` is the
orthogonal projection onto the range of `A`.

## Main definitions and results

* `EulerVect.pinv`, `EulerVect.pinv_apply`: the left inverse.
* `EulerVect.continuousAt_pinv`: it is continuous at injective maps.
* `EulerVect.apply_pinv_comp`: the projection does not change under reparametrisation.
-/

open Function Module
open scoped InnerProductSpace

noncomputable section

namespace EulerVect

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- The map `(A* A)⁻¹ A*`, the orthogonal left inverse of an injective map `A`. -/
def pinv (A : V →L[ℝ] W) : W →L[ℝ] V :=
  (Ring.inverse (ContinuousLinearMap.adjoint A ∘L A)) ∘L ContinuousLinearMap.adjoint A

/-- The map `A* A` is invertible when `A` is injective. -/
theorem isUnit_adjoint_comp_self {A : V →L[ℝ] W} (hA : Injective A) :
    IsUnit (ContinuousLinearMap.adjoint A ∘L A) := by
  have hinj : Injective (ContinuousLinearMap.adjoint A ∘L A).toLinearMap := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => hA ?_
    rw [map_zero, ← inner_self_eq_zero (𝕜 := ℝ), ← ContinuousLinearMap.adjoint_inner_left]
    rw [show ContinuousLinearMap.adjoint A (A v) = 0 from hv, inner_zero_left]
  rw [ContinuousLinearMap.isUnit_iff_bijective]
  exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩

/-- `pinv A` is a left inverse of an injective map. -/
theorem pinv_apply {A : V →L[ℝ] W} (hA : Injective A) (v : V) : pinv A (A v) = v :=
  DFunLike.congr_fun (Ring.inverse_mul_cancel _ (isUnit_adjoint_comp_self hA)) v

/-- A vector `a` with `w - A a` orthogonal to the range is the value of the left inverse. -/
theorem pinv_eq_of_inner_eq_zero {A : V →L[ℝ] W} (hA : Injective A) {w : W} {a : V}
    (h : ∀ v, ⟪A v, w - A a⟫_ℝ = 0) : pinv A w = a := by
  have h1 : ContinuousLinearMap.adjoint A (w - A a) = 0 :=
    ext_inner_left ℝ fun v => by
      rw [inner_zero_right, ContinuousLinearMap.adjoint_inner_right, h]
  rw [map_sub, sub_eq_zero] at h1
  conv_rhs => rw [← pinv_apply hA a]
  simp only [pinv, ContinuousLinearMap.comp_apply, h1]

/-- The residue of the left inverse is orthogonal to the range. -/
theorem inner_sub_apply_pinv {A : V →L[ℝ] W} (hA : Injective A) (w : W) (v : V) :
    ⟪A v, w - A (pinv A w)⟫_ℝ = 0 := by
  rw [← ContinuousLinearMap.adjoint_inner_right, map_sub]
  have h : ContinuousLinearMap.adjoint A (A (pinv A w)) = ContinuousLinearMap.adjoint A w :=
    DFunLike.congr_fun (Ring.mul_inverse_cancel _ (isUnit_adjoint_comp_self hA))
      (ContinuousLinearMap.adjoint A w)
  rw [h, sub_self, inner_zero_right]

/-- The projection onto the range does not depend on the parametrisation of the range. -/
theorem apply_pinv_comp {A : V →L[ℝ] W} (hA : Injective A) {B : V →L[ℝ] V} (hB : Bijective B)
    (w : W) : (A ∘L B) (pinv (A ∘L B) w) = A (pinv A w) := by
  obtain ⟨a, ha⟩ := hB.2 (pinv A w)
  have h : pinv (A ∘L B) w = a := by
    refine pinv_eq_of_inner_eq_zero (A := A ∘L B) (hA.comp hB.1) fun v => ?_
    simp only [ContinuousLinearMap.comp_apply, ha]
    exact inner_sub_apply_pinv hA w (B v)
  rw [h, ContinuousLinearMap.comp_apply, ha]

/-- The left inverse depends continuously on the injective map. -/
theorem continuousAt_pinv {A : V →L[ℝ] W} (hA : Injective A) : ContinuousAt pinv A := by
  have hadj : Continuous fun C : V →L[ℝ] W => ContinuousLinearMap.adjoint C :=
    (ContinuousLinearMap.adjoint : (V →L[ℝ] W) ≃ₗᵢ⋆[ℝ] (W →L[ℝ] V)).continuous
  obtain ⟨u, hu⟩ := isUnit_adjoint_comp_self hA
  have h1 : ContinuousAt (fun C : V →L[ℝ] W =>
      Ring.inverse (ContinuousLinearMap.adjoint C ∘L C)) A := by
    refine ContinuousAt.comp (g := Ring.inverse) ?_
      (hadj.clm_comp (continuous_id (X := V →L[ℝ] W))).continuousAt
    show ContinuousAt Ring.inverse (ContinuousLinearMap.adjoint A ∘L A)
    rw [← hu]
    exact u.continuousAt_ringInverse
  exact h1.clm_comp hadj.continuousAt

/-- The left inverses of a continuous family of injective maps are continuous. -/
theorem continuousOn_pinv {X : Type*} [TopologicalSpace X] {A : X → V →L[ℝ] W} {s : Set X}
    (hA : ContinuousOn A s) (hinj : ∀ x ∈ s, Injective (A x)) :
    ContinuousOn (fun x => pinv (A x)) s :=
  fun x hx => (continuousAt_pinv (hinj x hx)).comp_continuousWithinAt (hA x hx)

end EulerVect
