/-
The adjoint action of a point is by Lie algebra automorphisms, and that of exp (s ξ) is exp (s ad ξ).
-/
import Canon.ClassicalLanglands.AdjointRepresentation
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.Exponential
import Canon.Lemmas.Hopf.CartierReduced
import Canon.Lemmas.Hopf.PointTranslation
import Canon.Lemmas.RingTheory.OpenOrbit

/-!
# The adjoint action of exponentials

The adjoint action of a point is conjugation in the convolution algebra of linear forms, so it
preserves brackets; along the curve `s ↦ exp (s ξ)` it is the exponential series of `ad ξ`.

## Main results

* `HopfAlgebra.PointDerivation.adjoint_bracket`: `Ad g` preserves brackets.
* `HopfAlgebra.PointDerivation.adjoint_expPoint`: `Ad (exp (s ξ)) = exp (s ad ξ)`.
-/

noncomputable section

open Coalgebra TensorProduct WithConv

namespace HopfAlgebra

section Ring

variable {k : Type*} [CommRing k] {H : Type*} [CommRing H] [HopfAlgebra k H]

/-- The convolution of two points, as linear forms. -/
theorem toConv_toLinearMap_mul (g h : H →ₐ[k] k) :
    toConv g.toLinearMap * toConv h.toLinearMap =
      toConv (toConv g * toConv h).ofConv.toLinearMap := by
  refine WithConv.ofConv_injective (LinearMap.ext fun f => ?_)
  rw [← apply_leftShift_linear, ofConv_toConv]
  simp [apply_leftShift]

/-- The inverse of a point times the point is the unit, as linear forms. -/
theorem toConv_pointInv_mul_toLinearMap (g : H →ₐ[k] k) :
    toConv (pointInv g).toLinearMap * toConv g.toLinearMap = 1 := by
  rw [toConv_toLinearMap_mul, toConv_pointInv, inv_mul_cancel]
  rfl

/-- The adjoint action of a point preserves brackets. -/
theorem PointDerivation.adjoint_bracket (g : H →ₐ[k] k) (ξ η : PointDerivation k H) :
    PointDerivation.adjoint g ⁅ξ, η⁆ =
      ⁅PointDerivation.adjoint g ξ, PointDerivation.adjoint g η⁆ := by
  have hL : ∀ ξ η : PointDerivation k H, toConv (PointDerivation.toForm k H ⁅ξ, η⁆) =
      toConv (PointDerivation.toForm k H ξ) * toConv (PointDerivation.toForm k H η) -
        toConv (PointDerivation.toForm k H η) * toConv (PointDerivation.toForm k H ξ) :=
    fun ξ η => WithConv.ofConv_injective (LinearMap.ext fun f => by
      simp [PointDerivation.toForm_lie])
  have h : toConv (PointDerivation.toForm k H (PointDerivation.adjoint g ⁅ξ, η⁆)) =
      toConv (PointDerivation.toForm k H
        ⁅PointDerivation.adjoint g ξ, PointDerivation.adjoint g η⁆) := by
    simp only [hL, PointDerivation.toConv_toForm_adjoint]
    have hinv := toConv_pointInv_mul_toLinearMap g
    have e : ∀ a b x y z : WithConv (H →ₗ[k] k), b * a = 1 →
        a * (x * y) * z = a * x * b * (a * y * z) := fun a b x y z hab => by
      rw [show a * x * b * (a * y * z) = a * x * (b * a) * y * z by simp only [mul_assoc],
        hab, mul_one, mul_assoc a x]
    rw [mul_sub, sub_mul, e _ _ _ _ _ hinv, e _ _ _ _ _ hinv]
  exact PointDerivation.ext fun f => congrArg (fun φ => φ.ofConv f) h

/-- The adjoint actions of a point and of its inverse cancel. -/
theorem PointDerivation.adjoint_pointInv_adjoint (g : H →ₐ[k] k) (ξ : PointDerivation k H) :
    PointDerivation.adjoint (pointInv g) (PointDerivation.adjoint g ξ) = ξ := by
  rw [PointDerivation.adjoint_adjoint, toConv_pointInv, inv_mul_cancel,
    PointDerivation.adjoint_one]

/-- The function `g ↦ (Ad g η) f` on the group. -/
def adjointCoefficient (η : PointDerivation k H) (f : H) : H :=
  TensorProduct.lid k H ((PointDerivation.toForm k H η).rTensor H (conjugationCoaction k H f))

/-- The value of an adjoint coefficient at a point. -/
theorem apply_adjointCoefficient (g : H →ₐ[k] k) (η : PointDerivation k H) (f : H) :
    g (adjointCoefficient η f) =
      PointDerivation.toForm k H (PointDerivation.adjoint g η) f := by
  rw [PointDerivation.adjoint_apply, ← rid_lTensor_conjugationCoaction, adjointCoefficient]
  induction conjugationCoaction k H f using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul u v => simp [mul_comm]

end Ring

variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k] {H : Type*} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H]

/-- The invariant derivation of `ξ` sends the coefficient of `η` to that of `⁅ξ, η⁆`. -/
theorem invariantDerivation_adjointCoefficient (ξ η : PointDerivation k H) (f : H) :
    invariantDerivation k H ξ (adjointCoefficient η f) = adjointCoefficient ⁅ξ, η⁆ f := by
  have : IsReduced H := isReduced_of_charZero (k := k)
  have hext : ∀ a b : H, (∀ g : H →ₐ[k] k, g a = g b) → a = b := fun a b h => sub_eq_zero.1
    (OpenOrbit.eq_zero_of_forall_point (k := k) _ fun g => by rw [map_sub, h g, sub_self])
  have hshift : ∀ g : H →ₐ[k] k,
      leftShift g (adjointCoefficient η f) = adjointCoefficient η (pointConjugation g f) :=
    fun g => hext _ _ fun h => by
      rw [apply_leftShift, ← AlgHom.toLinearMap_apply]
      change (toConv g * toConv h).ofConv (adjointCoefficient η f) = _
      rw [apply_adjointCoefficient, apply_adjointCoefficient, ← PointDerivation.adjoint_adjoint,
        PointDerivation.adjoint_apply g]
  refine hext _ _ fun g => ?_
  rw [invariantDerivation_apply, ← AlgHom.toLinearMap_apply, ← ofConv_toConv g.toLinearMap,
    apply_formTranslate, ← apply_leftShift_linear, ofConv_toConv, hshift]
  rw [show PointDerivation.toForm k H ξ (adjointCoefficient η (pointConjugation g f)) =
    PointDerivation.toForm k H ⁅ξ, η⁆ (pointConjugation g f) from
      pointDerivation_tmul_conjugationCoaction ξ η _, apply_adjointCoefficient,
    PointDerivation.adjoint_apply]

/-- Along the exponential curve of `ξ` the adjoint action is the exponential series of `ad ξ`. -/
theorem PointDerivation.adjoint_expPoint (ξ η : PointDerivation k H)
    (hξ : ∀ f, ∃ n, (invariantDerivation k H ξ)^[n] f = 0) (s : k) {N : ℕ}
    (hN : (fun x => ⁅ξ, x⁆)^[N] η = 0) :
    PointDerivation.adjoint (expPoint ξ hξ s) η =
      ∑ n ∈ Finset.range N, ((n.factorial : k)⁻¹ * s ^ n) • (fun x => ⁅ξ, x⁆)^[n] η := by
  refine PointDerivation.ext fun f => ?_
  rw [← apply_adjointCoefficient, expPoint_apply]
  have hit : ∀ n, (invariantDerivation k H ξ)^[n] (adjointCoefficient η f) =
      adjointCoefficient ((fun x => ⁅ξ, x⁆)^[n] η) f := fun n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply',
        invariantDerivation_adjointCoefficient]
  have hcoeff : ∀ n, (expCurve ξ hξ (adjointCoefficient η f)).coeff n =
      (n.factorial : k)⁻¹ * PointDerivation.toForm k H ((fun x => ⁅ξ, x⁆)^[n] η) f := fun n => by
    rw [coeff_expCurve, ← counit_formTranslate, ← iterate_invariantDerivation, hit,
      ← Bialgebra.counitAlgHom_apply, apply_adjointCoefficient]
    congr 2
    exact congrArg _ (PointDerivation.adjoint_one _)
  have hzero : ∀ n, N ≤ n → (fun x => ⁅ξ, x⁆)^[n] η = 0 := fun n hn => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [add_comm, Function.iterate_add_apply, hN]
    exact Function.iterate_fixed (lie_zero ξ) m
  rw [Polynomial.eval_eq_sum_range' (n := N + (expCurve ξ hξ
      (adjointCoefficient η f)).natDegree + 1) (by omega), map_sum, LinearMap.sum_apply]
  refine (Finset.sum_subset (Finset.range_mono (by omega)) fun n _ hn => ?_).symm.trans
    (Finset.sum_congr rfl fun n _ => ?_)
  · rw [hcoeff, hzero n (not_lt.1 fun h => hn (Finset.mem_range.2 h))]
    simp
  · rw [hcoeff, map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring

end HopfAlgebra
