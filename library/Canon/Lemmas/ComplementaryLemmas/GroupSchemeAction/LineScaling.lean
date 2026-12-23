/-
The multiplicative group acting on the affine line.
-/
import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Derivative
import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Torus
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Derivative

/-!
# The multiplicative group acting on the affine line

The scalings `f ↦ f(tX)` of the affine line over the rationals form an algebraic action of the
multiplicative group, with derivative `X d/dX`.  Twisted by the character `t ↦ tᵐ` they are algebraic
with derivative `X d/dX + m`.
-/

noncomputable section

open HopfAlgebra Polynomial TensorProduct

namespace LieAlgebra.GKAction

/-- Scaling `f ↦ f(tX)` by `t ∈ G_m(ℚ)`. -/
def lineScale : ℚˣ →* (ℚ[X] ≃ₐ[ℚ] ℚ[X]) where
  toFun t := algEquivOfCompEqX (C (t : ℚ) * X) (C ((t⁻¹ : ℚˣ) : ℚ) * X)
    (by rw [mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul, Units.mul_inv, C_1, one_mul])
    (by rw [mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul, Units.inv_mul, C_1, one_mul])
  map_one' := AlgEquiv.ext fun f ↦ by simp
  map_mul' s t := AlgEquiv.ext fun f ↦ by
    simp only [AlgEquiv.mul_apply, algEquivOfCompEqX_apply, ← comp_eq_aeval, comp_assoc, mul_comp,
      C_comp, X_comp, Units.val_mul, C_mul]
    congr 1
    ring

/-- The values of a scaling. -/
theorem lineScale_apply (t : ℚˣ) (f : ℚ[X]) : lineScale t f = f.comp (C (t : ℚ) * X) := by
  rw [comp_eq_aeval]; rfl

/-- The scaling of a power of the coordinate. -/
theorem lineScale_X_pow (t : ℚˣ) (n : ℕ) : lineScale t (X ^ n) = ((t : ℚ) ^ n) • X ^ n := by
  rw [lineScale_apply, X_pow_comp, mul_pow, ← C_pow, smul_eq_C_mul]

/-- The operator `X d/dX + m`. -/
def eulerOp (m : ℤ) : ℚ[X] →ₗ[ℚ] ℚ[X] :=
  LinearMap.mulLeft ℚ X ∘ₗ derivative + (m : ℚ) • LinearMap.id

/-- The values of `eulerOp`. -/
theorem eulerOp_apply (m : ℤ) (f : ℚ[X]) : eulerOp m f = X * derivative f + (m : ℚ) • f :=
  rfl

/-- The powers of the coordinate are eigenvectors of `eulerOp`. -/
theorem eulerOp_X_pow (m : ℤ) (n : ℕ) : eulerOp m (X ^ n) = ((m + n : ℤ) : ℚ) • X ^ n := by
  rw [eulerOp_apply]
  cases n with
  | zero => simp
  | succ n =>
    rw [derivative_X_pow, Nat.add_sub_cancel]
    simp only [smul_eq_C_mul, Int.cast_add, Int.cast_natCast, C_add, map_natCast, map_intCast]
    ring

/-- The action `f ↦ tᵐ f(tX)` of the multiplicative group. -/
def scaleTwist (m : ℤ) : Representation ℚ ℚˣ ℚ[X] where
  toFun t := ((t ^ m : ℚˣ) : ℚ) • (lineScale t : ℚ[X] →ₗ[ℚ] ℚ[X])
  map_one' := LinearMap.ext fun f ↦ by simp
  map_mul' s t := LinearMap.ext fun f ↦ by
    simp [mul_zpow, smul_smul, mul_comm]

/-- The values of `scaleTwist`. -/
theorem scaleTwist_apply (m : ℤ) (t : ℚˣ) (f : ℚ[X]) :
    scaleTwist m t f = ((t ^ m : ℚˣ) : ℚ) • lineScale t f :=
  rfl

end LieAlgebra.GKAction

namespace ComplementaryLemmas.RegularFunctions

open LieAlgebra.GKAction

/-- The twisted scalings of the line are algebraic, with derivative `X d/dX + m`. -/
theorem isAlgebraic_scaleTwist (m : ℤ) : (units ℚ).IsAlgebraic (scaleTwist m)
    fun ξ ↦ unitsLieEquiv ℚ ξ • eulerOp m := by
  refine isAlgebraic_of_span (s := Set.range fun n : ℕ ↦ (X ^ n : ℚ[X])) ?_ ?_
  · have h := (Polynomial.basisMonomials ℚ).span_eq
    rw [Polynomial.coe_basisMonomials] at h
    simpa only [monomial_one_right_eq_X_pow] using h
  · rintro _ ⟨n, rfl⟩
    refine ⟨(X ^ n) ⊗ₜ ((unitsCoordinate ℚ ^ (m + n : ℤ) : (units ℚ).Ringˣ) : (units ℚ).Ring),
      fun t ↦ ?_, fun ξ ↦ ?_⟩
    · rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, AlgHom.toLinearMap_apply,
        eval_unitsCoordinate_zpow, scaleTwist_apply, lineScale_X_pow, smul_smul, zpow_add]
      simp
    · rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, toForm_units_zpow, LinearMap.smul_apply,
        eulerOp_X_pow, smul_smul, mul_comm]
      rfl

/-- The scalings of the line form an algebraic action, with derivative `X d/dX`. -/
theorem isAlgebraic_lineScale : (units ℚ).IsAlgebraic
    ((AlgEquiv.toLinearMapHom ℚ ℚ[X]).comp lineScale) fun ξ ↦ unitsLieEquiv ℚ ξ • eulerOp 0 := by
  have h : scaleTwist 0 = (AlgEquiv.toLinearMapHom ℚ ℚ[X]).comp lineScale :=
    MonoidHom.ext fun t ↦ LinearMap.ext fun f ↦ by rw [scaleTwist_apply]; simp
  exact h ▸ isAlgebraic_scaleTwist 0

end ComplementaryLemmas.RegularFunctions
