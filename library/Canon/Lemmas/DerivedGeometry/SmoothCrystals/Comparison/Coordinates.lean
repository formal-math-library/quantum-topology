import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.Tower
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Coordinates

/-!
# Sections of crystals on the thickenings in coordinates

For a point `z` the thickening `A ⊗ Pⁿ` carries a crystal by its second point, and the inclusion
of `A` transports the values at `z` to it. In coordinates the value `1 ⊗ m` of an element `m` of a
module over the operators is `∑ e ^ α • transport (1 ⊗ D_α m)`: a linear map on the values at `z`
is determined on the thickening by its values at `1 ⊗ D_α m` as Taylor coefficients.

## Main results

* `DerivedGeometry.SmoothCrystals.ClassicalPoint.one_tmul_eq_sum_transport`.
-/

noncomputable section

universe u w

open CategoryTheory TensorProduct

namespace DerivedGeometry.SmoothCrystals.ClassicalPoint

attribute [local instance] DerivedGeometry.SmoothCrystals.fintypeBoundedExponent

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
variable {σ : Type w} [Finite σ] [Algebra (MvPolynomial σ k) R]
  [IsScalarTower k (MvPolynomial σ k) R] [Algebra.FormallyEtale (MvPolynomial σ k) R]

variable (σ) in
/-- A monomial in the differences, in a thickening. -/
def thickeningMonomial (z : ClassicalPoint k R) (n : ℕ) (d : σ →₀ ℕ) : (z.thickening n).alg :=
  ((1 : z.alg) ⊗ₜ[R] PrincipalParts.differenceMonomial k σ R n d :
    z.alg ⊗[R] PrincipalParts k R n)

/-- The second point of a thickening in coordinates. -/
theorem sum_thickeningMonomial_mul (z : ClassicalPoint k R) (n : ℕ) (r : R) :
    ∑ d : BoundedExponent σ n, z.thickeningMonomial σ n d.1 *
        (z.toThickening n).toAlgHom (z.pt ((coordinateOperator k σ R d.1).1 r)) =
      (z.thickening n).pt r := by
  have e : ∀ (a : R) (p : PrincipalParts k R n),
      ((1 : z.alg) ⊗ₜ[R] p) * (z.pt a ⊗ₜ[R] (1 : PrincipalParts k R n)) =
        (1 : z.alg) ⊗ₜ[R] (a • p) := fun a p => by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, TensorProduct.tmul_smul,
        TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
      rfl
  exact (Finset.sum_congr rfl fun d _ => e _ _).trans
    ((TensorProduct.tmul_sum (1 : z.alg) _ _).symm.trans (congrArg (fun p => (1 : z.alg) ⊗ₜ[R] p)
      (PrincipalParts.sum_coordinateOperator_smul n r)))

variable [Algebra.FiniteType k R]
  [∀ n, Module.Finite R (PrincipalParts k R n)] [∀ n, Module.Projective R (PrincipalParts k R n)]
variable (M : Type u) [AddCommGroup M] [Module R M] [Module (differentialOperators k R) M]
  (hM : ∀ (r : R) (m : M), (mulOperator r : differentialOperators k R) • m = r • m)

/-- **Taylor expansion of the crystal.** The value `1 ⊗ m` on a thickening is the sum of the
monomials times the transports of the values `1 ⊗ D_α m`. -/
theorem one_tmul_eq_sum_transport (z : ClassicalPoint k R) (n : ℕ) (m : M) :
    (1 : (z.thickening n).alg) ⊗ₜ[R] m = ∑ d : BoundedExponent σ n,
      z.thickeningMonomial σ n d.1 • transport M hM (z.toThickening n).toAlgHom
        (z.toThickening n).finiteOrder
        ((1 : z.alg) ⊗ₜ[R] (toDifferentialOperator k R (coordinateOperator k σ R d.1) • m)) := by
  choose y hy hy' using fun d : BoundedExponent σ n =>
    exists_transport_lTensor_actionMap M hM (z.toThickening n).toAlgHom
      (z.toThickening n).finiteOrder m ((1 : z.alg) ⊗ₜ[R] coordinateOperator k σ R d.1)
  let one : operators k R R := ⟨1, (mem_operators k R R).2 ⟨0, fun _ _ => rfl⟩⟩
  have key : (1 : (z.thickening n).alg) ⊗ₜ[R] one =
      ∑ d : BoundedExponent σ n, z.thickeningMonomial σ n d.1 • y d := by
    refine (contract_bijective k R (z.thickening n).alg).1 (LinearMap.ext fun r => ?_)
    rw [map_sum, LinearMap.sum_apply, contractOn_tmul]
    refine Eq.trans ?_ (Finset.sum_congr rfl fun d _ => (contract_smul _ _ _).symm)
    refine Eq.trans ?_ (Finset.sum_congr rfl fun d _ => congrArg (_ * ·) (hy d r).symm)
    refine Eq.trans ?_ ((sum_thickeningMonomial_mul z n r).symm.trans
      (Finset.sum_congr rfl fun d _ => ?_))
    · exact (Algebra.algebraMap_eq_smul_one _).symm
    · rw [contractOn_tmul, ← Algebra.algebraMap_eq_smul_one]
      rfl
  have hsum := congrArg (LinearMap.baseChange (z.thickening n).alg (actionMap M hM m)) key
  rw [map_sum, LinearMap.baseChange_tmul, actionMap_apply,
    show toDifferentialOperator k R one = 1 from rfl, one_smul] at hsum
  refine hsum.trans (Finset.sum_congr rfl fun d _ => ?_)
  rw [map_smul]
  exact congrArg (_ • ·) ((hy' d).symm.trans (by rw [LinearMap.lTensor_tmul, actionMap_apply]))

end DerivedGeometry.SmoothCrystals.ClassicalPoint
