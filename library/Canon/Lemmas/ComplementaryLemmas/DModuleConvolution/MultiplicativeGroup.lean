import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Vector fields on the multiplicative group

The functions on the multiplicative group over the rationals are the Laurent polynomials. Its
translations give the multiples of the field `t ∂_t`, which acts on functions by `tⁿ ↦ n tⁿ`.

## Main definitions

* `ComplementaryLemmas.DModuleConvolution.Laurent`: the functions;
* `euler`, `field`, `operator`: the field `t ∂_t`, and its multiples as derivations and as operators.
-/

noncomputable section

open TensorProduct

namespace ComplementaryLemmas.DModuleConvolution

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The functions on the multiplicative group. -/
abbrev Laurent := MonoidAlgebra ℚ (Multiplicative ℤ)

/-- The monomial `c tⁿ`. -/
abbrev monomial (n : ℤ) (c : ℚ) : Laurent := MonoidAlgebra.single (Multiplicative.ofAdd n) c

/-- The map `tⁿ ↦ n tⁿ`. -/
def eulerMap : Laurent →ₗ[ℚ] Laurent :=
  (MonoidAlgebra.coeffLinearEquiv ℚ).symm.toLinearMap ∘ₗ
    Finsupp.lsum ℚ (fun n : Multiplicative ℤ => ((n.toAdd : ℤ) : ℚ) • Finsupp.lsingle n) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap

theorem eulerMap_single (n : Multiplicative ℤ) (c : ℚ) :
    eulerMap (MonoidAlgebra.single n c) = MonoidAlgebra.single n ((n.toAdd : ℚ) * c) := by
  simp [eulerMap, MonoidAlgebra.coeffLinearEquiv]

theorem eulerMap_mul (a b : Laurent) : eulerMap (a * b) = a • eulerMap b + b • eulerMap a := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [add_mul, map_add, hx, hy, add_smul, smul_add]; abel
  | single n c =>
    induction b using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [mul_add, map_add, hx, hy, add_smul, smul_add]; abel
    | single m d =>
      simp only [MonoidAlgebra.single_mul_single, eulerMap_single, smul_eq_mul, mul_comm m n,
        ← MonoidAlgebra.single_add, toAdd_mul]
      congr 1
      push_cast
      ring

/-- The field `t ∂_t`. -/
def euler : Derivation ℚ Laurent Laurent := Derivation.mk' eulerMap eulerMap_mul

/-- The multiples of `c t ∂_t`, as derivations. -/
def field (c : ℚ) : ℚ →ₗ⁅ℚ⁆ Derivation ℚ Laurent Laurent where
  toFun x := (c * x) • euler
  map_add' x y := by rw [mul_add, add_smul]
  map_smul' r x := by rw [RingHom.id_apply, smul_smul, smul_eq_mul, mul_left_comm]
  map_lie' {x y} := by
    refine Derivation.ext fun a => ?_
    rw [Derivation.commutator_apply]
    simp [Ring.lie_def, mul_comm x y, smul_smul, mul_comm (c * x)]

/-- The multiples of `c t ∂_t`, as operators on functions. -/
def operator (c : ℚ) : ℚ →ₗ⁅ℚ⁆ Module.End ℚ Laurent where
  toFun x := (c * x) • eulerMap
  map_add' x y := by rw [mul_add, add_smul]
  map_smul' r x := by rw [RingHom.id_apply, smul_smul, smul_eq_mul, mul_left_comm]
  map_lie' {x y} := by
    rw [Ring.lie_def, Ring.lie_def, mul_comm x y, sub_self, mul_zero, zero_smul, smul_mul_smul,
      smul_mul_smul, mul_comm (c * x), sub_self]

theorem operator_apply (c x : ℚ) (f : Laurent) : operator c x f = (c * x) • eulerMap f := rfl

/-- The Leibniz rule for the operators of the field. -/
theorem operator_lmul (c x : ℚ) (f : Laurent) :
    operator c x * Algebra.lmul ℚ Laurent f - Algebra.lmul ℚ Laurent f * operator c x =
      Algebra.lmul ℚ Laurent (field c x f) := by
  refine LinearMap.ext fun u => ?_
  simp only [LinearMap.sub_apply, Module.End.mul_apply, Algebra.coe_lmul_eq_mul,
    LinearMap.mul_apply', operator_apply, field, LieHom.coe_mk, Derivation.smul_apply, euler,
    Derivation.coe_mk', eulerMap_mul, smul_eq_mul, smul_add, mul_comm u]
  rw [mul_smul_comm, add_sub_cancel_left, smul_mul_assoc]

end ComplementaryLemmas.DModuleConvolution
