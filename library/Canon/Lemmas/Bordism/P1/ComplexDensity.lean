/-
The Pontryagin integrand of a complex one-form from those of three real ones.
-/
import Canon.Lemmas.Manifold.Pontryagin.ChernSimons

/-!
# The Pontryagin integrand of a complex one-form

Let `R` be an algebra with trace `T` and `S` its complexification, with the inclusions `K` and
`i K` of `R`.  For one-forms `A` and `b` with values in `R` the real part of the Pontryagin
integrand of `A + i b` is `2 P (A) - (P (A + b) + P (A - b)) / 2`.

## Main definitions

* `Manifold.IsComplexification K K'`: the rule of multiplication.
* `Manifold.mixedCurvature`: the part of the curvature of `A + b` which is linear in `b`.

## Main results

* `Manifold.pontryaginDensity_complex`: the formula.
-/

open Set

noncomputable section

namespace Manifold

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] {S : Type*} [NormedRing S] [NormedAlgebra ℝ S]

/-- Two linear maps of an algebra into another one multiply as the real and the imaginary part of
its complexification. -/
def IsComplexification (K K' : R →L[ℝ] S) : Prop :=
  ∀ p q p' q' : R, (K p + K' q) * (K p' + K' q') = K (p * p' - q * q') + K' (p * q' + q * p')

/-- The part of the curvature of `A + b` which is linear in `b`. -/
def mixedCurvature (A b : V → V →L[ℝ] R) (U : Set V) (z u v : V) : R :=
  fderivWithin ℝ b U z u v - fderivWithin ℝ b U z v u +
    ((A z u * b z v - b z v * A z u) - (A z v * b z u - b z u * A z v))

variable {U : Set V} {z : V} {A b : V → V →L[ℝ] R}

/-- The one-form `A + i b` is differentiable with its parts. -/
theorem hasFDerivWithinAt_complex (K K' : R →L[ℝ] S) (hA : DifferentiableWithinAt ℝ A U z)
    (hb : DifferentiableWithinAt ℝ b U z) :
    HasFDerivWithinAt (fun y => K.comp (A y) + K'.comp (b y))
      ((ContinuousLinearMap.compL ℝ V R S K).comp (fderivWithin ℝ A U z) +
        (ContinuousLinearMap.compL ℝ V R S K').comp (fderivWithin ℝ b U z)) U z :=
  ((ContinuousLinearMap.compL ℝ V R S K).hasFDerivAt.comp_hasFDerivWithinAt z
      hA.hasFDerivWithinAt).add
    ((ContinuousLinearMap.compL ℝ V R S K').hasFDerivAt.comp_hasFDerivWithinAt z
      hb.hasFDerivWithinAt)

/-- The difference of two differentiable one-forms is differentiable. -/
theorem differentiableWithinAt_sub_form (hA : DifferentiableWithinAt ℝ A U z)
    (hb : DifferentiableWithinAt ℝ b U z) : DifferentiableWithinAt ℝ (A - b) U z :=
  hA.sub hb

/-- The derivative of a function of the values of a one-form. -/
theorem fderivWithin_comp_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : V → V →L[ℝ] R} (hz : UniqueDiffWithinAt ℝ U z) (hf : DifferentiableWithinAt ℝ f U z)
    (ε : R →L[ℝ] F) (p q : V) :
    fderivWithin ℝ (fun y => ε (f y q)) U z p = ε (fderivWithin ℝ f U z p q) :=
  congrArg (fun L : V →L[ℝ] F => L p)
    (((ε.comp (ContinuousLinearMap.apply ℝ R q)).hasFDerivAt.comp_hasFDerivWithinAt z
      hf.hasFDerivWithinAt).fderivWithin hz)

/-- The derivative of a linear function of a function. -/
theorem fderivWithin_clm_comp {f : V → R} (hz : UniqueDiffWithinAt ℝ U z)
    (hf : DifferentiableWithinAt ℝ f U z) (K : R →L[ℝ] S) (w : V) :
    fderivWithin ℝ (fun y => K (f y)) U z w = K (fderivWithin ℝ f U z w) :=
  congrArg (fun L : V →L[ℝ] S => L w)
    ((K.hasFDerivAt.comp_hasFDerivWithinAt z hf.hasFDerivWithinAt).fderivWithin hz)

/-- The curvature of the complex one-form. -/
theorem localCurvature_complex {K K' : R →L[ℝ] S} (hK : IsComplexification K K')
    (hz : UniqueDiffWithinAt ℝ U z) (hA : DifferentiableWithinAt ℝ A U z)
    (hb : DifferentiableWithinAt ℝ b U z) (u v : V) :
    localCurvature (fun y => K.comp (A y) + K'.comp (b y)) U z u v =
      K (localCurvature A U z u v - (b z u * b z v - b z v * b z u)) +
        K' (mixedCurvature A b U z u v) := by
  have h := (hasFDerivWithinAt_complex K K' hA hb).fderivWithin hz
  have hp : ∀ w w' : V, (K.comp (A z) + K'.comp (b z)) w * (K.comp (A z) + K'.comp (b z)) w' =
      K (A z w * A z w' - b z w * b z w') + K' (A z w * b z w' + b z w * A z w') := fun w w' =>
    hK _ _ _ _
  rw [localCurvature, h, hp, hp]
  simp only [localCurvature, mixedCurvature, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply, map_add, map_sub]
  abel

/-- The curvature of a sum of one-forms. -/
theorem localCurvature_add_form (hz : UniqueDiffWithinAt ℝ U z)
    (hA : DifferentiableWithinAt ℝ A U z) (hb : DifferentiableWithinAt ℝ b U z) (u v : V) :
    localCurvature (A + b) U z u v =
      localCurvature A U z u v + (b z u * b z v - b z v * b z u) + mixedCurvature A b U z u v := by
  rw [localCurvature, fderivWithin_add hz hA hb]
  simp only [localCurvature, mixedCurvature, add_apply, Pi.add_apply, add_mul, mul_add]
  abel

/-- The curvature of a difference of one-forms. -/
theorem localCurvature_sub_form (hz : UniqueDiffWithinAt ℝ U z)
    (hA : DifferentiableWithinAt ℝ A U z) (hb : DifferentiableWithinAt ℝ b U z) (u v : V) :
    localCurvature (A - b) U z u v =
      localCurvature A U z u v + (b z u * b z v - b z v * b z u) - mixedCurvature A b U z u v := by
  rw [localCurvature, fderivWithin_sub hz hA hb]
  simp only [localCurvature, mixedCurvature, sub_apply, Pi.sub_apply, sub_mul, mul_sub]
  abel

/-- **The Pontryagin integrand of a complex one-form** from those of three real ones. -/
theorem pontryaginDensity_complex {K K' : R →L[ℝ] S} (hK : IsComplexification K K')
    {T : R →L[ℝ] ℝ} {T' : S →L[ℝ] ℝ} (hT : ∀ x y, T (x * y) = T (y * x))
    (hTK : ∀ p q, T' (K p + K' q) = T p) (hz : UniqueDiffWithinAt ℝ U z)
    (hA : DifferentiableWithinAt ℝ A U z) (hb : DifferentiableWithinAt ℝ b U z) (v : Fin 4 → V) :
    pontryaginDensity T' (fun y => K.comp (A y) + K'.comp (b y)) U v z =
      2 * pontryaginDensity T A U v z -
        (1 / 2) * (pontryaginDensity T (A + b) U v z + pontryaginDensity T (A - b) U v z) := by
  have h0 := altSum_curvature_product T hT (0 : Fin 4 → Fin 4 → R) fun i => b z (v i)
  simp only [Pi.zero_apply, sub_zero, zero_add, zero_mul, map_zero] at h0
  rw [show altSum (fun _ : Equiv.Perm (Fin 4) => (0 : ℝ)) = 0 by simp [altSum], mul_zero, mul_zero,
    add_zero] at h0
  simp only [pontryaginDensity]
  rw [← altSum_add, ← altSum_const_mul, ← altSum_const_mul, ← altSum_sub]
  refine Eq.trans ?_ (add_zero _)
  rw [← mul_zero (2 : ℝ), ← h0, ← altSum_const_mul, ← altSum_add]
  refine congrArg altSum (funext fun σ => ?_)
  rw [localCurvature_complex hK hz hA hb, localCurvature_complex hK hz hA hb, hK, hTK,
    localCurvature_add_form hz hA hb, localCurvature_add_form hz hA hb,
    localCurvature_sub_form hz hA hb, localCurvature_sub_form hz hA hb]
  set F := localCurvature A U z (v (σ 0)) (v (σ 1))
  set F' := localCurvature A U z (v (σ 2)) (v (σ 3))
  set β := b z (v (σ 0)) * b z (v (σ 1)) - b z (v (σ 1)) * b z (v (σ 0))
  set β' := b z (v (σ 2)) * b z (v (σ 3)) - b z (v (σ 3)) * b z (v (σ 2))
  set Q := mixedCurvature A b U z (v (σ 0)) (v (σ 1))
  set Q' := mixedCurvature A b U z (v (σ 2)) (v (σ 3))
  simp only [sub_mul, mul_sub, add_mul, mul_add, map_add, map_sub]
  ring

end Manifold

end
