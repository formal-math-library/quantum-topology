/-
The adjoint action of the invertible power series on the Heisenberg algebra.
-/
import Canon.Lemmas.ComplementaryLemmas.HeisenbergPair.Heisenberg
import Canon.Lemmas.ComplementaryLemmas.HeisenbergPair.LogDerivative
import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Derivative
import Mathlib.Algebra.CharZero.Infinite

/-!
# The adjoint action on the Heisenberg algebra

The group of invertible power series `u` acts on the Heisenberg algebra `k((t)) ⊕ k` by
`(f, a) ↦ (f, a + Res f u' / u dt)`.  This is an algebraic representation, and its derivative is the
bracket with the power series.

## Main definitions

All names are in `ComplementaryLemmas.HeisenbergPair`.

* `adjoint`: the adjoint action.
* `inclusion`: the Lie algebra of power series in the Heisenberg algebra.

## Main results

* `isAlgebraic_adjoint`: the action is algebraic, and its derivative is the bracket.
-/

noncomputable section

open HopfAlgebra LieAlgebra LaurentSeries PowerSeries TensorProduct

namespace ComplementaryLemmas.HeisenbergPair

open RegularFunctions

attribute [local instance 100] LieRing.ofAssociativeRing

variable (k : Type*) [Field k] [CharZero k]

/-- The power series `p` as the elements `(p, 0)` of the Heisenberg algebra. -/
def inclusion : k⟦X⟧ →ₗ⁅k⁆ Heisenberg k where
  toLinearMap := (coords k).symm.toLinearMap ∘ₗ LinearMap.inl k _ k ∘ₗ
    (HahnSeries.ofPowerSeriesAlg ℤ k).toLinearMap
  map_lie' {p q} := by
    change (coords k).symm (HahnSeries.ofPowerSeries ℤ k ⁅p, q⁆, 0) =
      ⁅(coords k).symm (HahnSeries.ofPowerSeries ℤ k p, 0),
        (coords k).symm (HahnSeries.ofPowerSeries ℤ k q, 0)⁆
    rw [LinearEquiv.symm_apply_eq, coords_lie, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply, residuePairing_ofPowerSeries, Ring.lie_def, mul_comm, sub_self,
      map_zero]

variable {k}

/-- The coordinates of a power series in the Heisenberg algebra. -/
@[simp]
theorem coords_inclusion (p : k⟦X⟧) :
    coords k (inclusion k p) = (HahnSeries.ofPowerSeries ℤ k p, 0) :=
  (coords k).apply_symm_apply _

/-- The residue `Res f u' / u dt` for the first component `f` of an element of the Heisenberg
algebra. -/
def residue (u : k⟦X⟧ˣ) : Heisenberg k →ₗ[k] k :=
  HahnSeries.coeff.linearMap (-1) ∘ₗ
    LinearMap.mulRight k (HahnSeries.ofPowerSeries ℤ k (logDerivative u)) ∘ₗ LinearMap.fst k _ k ∘ₗ
      (coords k).toLinearMap

/-- The values of the residue. -/
theorem residue_apply (u : k⟦X⟧ˣ) (x : Heisenberg k) : residue u x =
    ((coords k x).1 * HahnSeries.ofPowerSeries ℤ k (logDerivative u)).coeff (-1) :=
  rfl

/-- The residue is additive in the invertible power series. -/
theorem residue_mul (u v : k⟦X⟧ˣ) : residue (u * v) = residue u + residue v := by
  ext x
  rw [LinearMap.add_apply, residue_apply, logDerivative_mul, map_add, mul_add,
    HahnSeries.coeff_add]
  rfl

/-- The residue at the central element is zero. -/
theorem residue_one (u : k⟦X⟧ˣ) : residue u (one k : Heisenberg k) = 0 := by
  rw [residue_apply, one, LinearEquiv.apply_symm_apply, zero_mul, HahnSeries.coeff_zero]

variable (k) in
/-- The adjoint action of the invertible power series on the Heisenberg algebra:
`(f, a) ↦ (f, a + Res f u' / u dt)`. -/
def adjoint : Representation k k⟦X⟧ˣ (Heisenberg k) where
  toFun u := 1 + (residue u).smulRight (one k : Heisenberg k)
  map_one' := by
    ext x
    simp [residue_apply]
  map_mul' u v := by
    ext x
    simp [residue_mul, residue_one, add_smul, add_assoc, add_comm (residue u x • _)]

/-- The values of the adjoint action. -/
theorem adjoint_apply (u : k⟦X⟧ˣ) (x : Heisenberg k) :
    adjoint k u x = x + residue u x • (one k : Heisenberg k) :=
  rfl

/-- The residue as a regular function of the invertible power series. -/
def residueFunction (x : Heisenberg k) : (powerSeriesUnits k).Ring :=
  Finsupp.linearCombination k logCoefficient (polarCoeff k (coords k x).1)

/-- The values of the residue as a regular function. -/
theorem eval_residueFunction (x : Heisenberg k) (u : k⟦X⟧ˣ) :
    (powerSeriesUnits k).eval u (residueFunction x) = residue u x := by
  rw [residue_apply, coeff_mul_ofPowerSeries, residueFunction, ← AlgHom.toLinearMap_apply,
    Finsupp.apply_linearCombination]
  exact congrArg (Finsupp.linearCombination k · _) (funext fun n ↦ eval_logCoefficient u n)

/-- The derivative of the residue is the bracket. -/
theorem toForm_residueFunction (x : Heisenberg k)
    (ξ : PointDerivation k (powerSeriesUnits k).Ring) :
    PointDerivation.toForm k (powerSeriesUnits k).Ring ξ (residueFunction x) •
      (one k : Heisenberg k) = ⁅inclusion k (powerSeriesUnitsLieEquiv ξ), x⁆ := by
  refine (coords k).injective ?_
  have h : (fun n ↦ PointDerivation.toForm k (powerSeriesUnits k).Ring ξ (logCoefficient n)) =
      derivCoeff k (HahnSeries.ofPowerSeries ℤ k (powerSeriesUnitsLieEquiv ξ)) := funext fun n ↦ by
    rw [toForm_logCoefficient, derivCoeff_ofPowerSeries, coeff_derivative,
      coeff_powerSeriesUnitsLieEquiv, mul_comm]
  rw [coords_lie, coords_inclusion, residuePairing_eq, polarCoeff_ofPowerSeries, map_zero, sub_zero,
    ← h, residueFunction, Finsupp.apply_linearCombination, map_smul, one,
    LinearEquiv.apply_symm_apply]
  simp [Function.comp_def]

/-- The adjoint action is algebraic, and its derivative is the bracket with the power series. -/
theorem isAlgebraic_adjoint : (powerSeriesUnits k).IsAlgebraic (adjoint k) fun ξ ↦
    LieAlgebra.ad k (Heisenberg k) (inclusion k (powerSeriesUnitsLieEquiv ξ)) :=
  isAlgebraic_of_forall_exists fun x ↦
    ⟨x ⊗ₜ 1 + (one k : Heisenberg k) ⊗ₜ residueFunction x,
      fun u ↦ by simp [eval_residueFunction, adjoint_apply], fun ξ ↦ by
        simp [toForm_residueFunction, PointDerivation.toForm_one]⟩

/-- The adjoint action respects the bracket. -/
theorem adjoint_lie (u : k⟦X⟧ˣ) (x y : Heisenberg k) :
    adjoint k u ⁅x, y⁆ = ⁅adjoint k u x, adjoint k u y⁆ := by
  have h₁ (x : Heisenberg k) : ⁅(one k : Heisenberg k), x⁆ = 0 := by
    rw [← lie_skew, (LieModule.mem_maxTrivSubmodule _ _ _ _).1 (one k).2, neg_zero]
  have h₂ (x : Heisenberg k) : ⁅x, (one k : Heisenberg k)⁆ = 0 :=
    (LieModule.mem_maxTrivSubmodule _ _ _ _).1 (one k).2 x
  have h₃ : residue u ⁅x, y⁆ = 0 := by
    rw [residue_apply, coords_lie, zero_mul, HahnSeries.coeff_zero]
  simp [adjoint_apply, h₁, h₂, h₃]

/-- The adjoint action is trivial on power series. -/
theorem adjoint_inclusion (u : k⟦X⟧ˣ) (p : k⟦X⟧) : adjoint k u (inclusion k p) = inclusion k p := by
  rw [adjoint_apply, residue_apply, coords_inclusion, ← map_mul, coeff_coe, if_pos (by omega),
    zero_smul, add_zero]

end ComplementaryLemmas.HeisenbergPair
