/-
The norms in which distances of almost complex structures are measured.
-/
import Canon.Lemmas.BareCurves.Linear.EndoFields

/-!
# Norms of tangent spaces

A symplectic form that tames an almost complex structure defines a norm on each tangent space.  It
measures the distances of endomorphisms.

## Main definition

* `BareCurves.structureNorm`: the norm.
-/

open Manifold SkeinCount
open scoped ContDiff

noncomputable section

namespace BareCurves

section Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {p : Seminorm ℝ E} {B : E →L[ℝ] E} {η : ℝ}

/-- Maps that are bounded below are invertible. -/
theorem isUnit_of_le (hp : ∀ v, p v = 0 → v = 0) (hη : 0 < η) (hB : ∀ v, η * p v ≤ p (B v)) :
    IsUnit B := by
  have := FiniteDimensional.complete ℝ E
  have h : Function.Injective (B : E →ₗ[ℝ] E) := (injective_iff_map_eq_zero _).2 fun v hv =>
    hp v ((nonpos_of_mul_nonpos_right ((hB v).trans_eq ((congrArg p hv).trans (map_zero p)))
      hη).antisymm (apply_nonneg p v))
  exact ContinuousLinearMap.isUnit_iff_bijective.2 ⟨h, LinearMap.surjective_of_injective h⟩

/-- Sums of the identity and a small map are invertible. -/
theorem isUnit_one_add_of_le (hp : ∀ v, p v = 0 → v = 0) (h1 : η < 1)
    (hB : ∀ v, p (B v) ≤ η * p v) : IsUnit (1 + B) :=
  isUnit_of_le hp (sub_pos.2 h1) fun v => by
    have h := map_sub_le_add p ((1 + B) v) (B v)
    rw [show (1 + B) v - B v = v from add_sub_cancel_right v _] at h
    linarith [hB v]

end Pointwise

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X}
  (hσ : σ.IsTamed J) (x : X)

/-- **The norm** of the tangent space at `x`, given by a form that tames `J`. -/
def structureNorm : Seminorm ℝ E :=
  .of (fun v : E => √(σ.toFun x ![v, J x v])) (fun v w => by
    have h0 := apply_nonneg_of_isTamed σ hσ x
    refine Real.sqrt_le_left (by positivity) |>.2 ?_
    have h1 := apply_two_add_le (E := E) (f := σ.toFun x) (A := J x) h0 (v := v) (w := w)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) zero_le_one
      ((Real.sq_sqrt (h0 v)).ge.trans_eq (mul_one _).symm)
      ((Real.sq_sqrt (h0 w)).ge.trans_eq (mul_one _).symm)
    rwa [mul_one] at h1) fun c v => by
    have h1 := apply_two_smul_smul (E := E) (σ.toFun x) (J x) c v
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg c)]
    exact congrArg Real.sqrt h1

variable {x}

theorem eq_zero_of_structureNorm_eq_zero {v : E} (hv : structureNorm hσ x v = 0) : v = 0 := by
  by_contra h
  exact (Real.sqrt_pos.2 (hσ x v h)).ne' hv

theorem isWithin_iff_structureNorm {ε : ℝ} (hε : 0 ≤ ε)
    {A B : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} :
    IsWithin σ J ε x A B ↔
      ∀ v : E, structureNorm hσ x ((A - B) v) ≤ ε * structureNorm hσ x v := by
  refine forall_congr' fun v => ?_
  show _ ↔ √_ ≤ ε * √_
  rw [← Real.sqrt_sq hε, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hε,
    Real.sqrt_le_sqrt_iff (mul_nonneg (sq_nonneg ε) (apply_nonneg_of_isTamed σ hσ x v))]

/-- The almost complex structure keeps the norm. -/
theorem structureNorm_apply (hJ : IsAlmostComplexStructure J) (v : E) :
    structureNorm hσ x (J x v) = structureNorm hσ x v := by
  have h1 : J x (J x v) = -v := congrArg (· v) (hJ.comp_self x)
  show √(σ.toFun x ![J x v, J x (J x v)]) = √_
  rw [h1]
  exact congrArg Real.sqrt (((apply_two_neg (E := E) (σ.toFun x) (J x v) v)).trans
    (apply_two_swap (E := E) (σ.toFun x) v (J x v)).symm)

end BareCurves
