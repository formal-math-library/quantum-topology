import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.ExteriorPower.Pairing
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Kaehler.Basic

/-!
# Euler derivations of group algebras and values of 2-forms on derivations

For an additive map `θ` from a commutative monoid `G` to a commutative ring `R`, the Euler
derivation of the monoid algebra `R[G]` sends the monomial `x^v` to `θ(v) x^v`. A differential
2-form of an algebra has a value on each pair of derivations of the algebra; the value of
`x^a dx^v ∧ x^b dx^w` on two Euler derivations is `(θ₁(v) θ₂(w) - θ₂(v) θ₁(w)) x^(a + v + b + w)`.
-/

noncomputable section

namespace AddMonoidAlgebra

variable {R G : Type*} [CommRing R] [AddCommMonoid G]

/-- The linear endomorphism of the monoid algebra `R[G]` that multiplies the monomial `x^v`
by `θ(v)`. -/
def eulerLinear (θ : G →+ R) : AddMonoidAlgebra R G →ₗ[R] AddMonoidAlgebra R G :=
  (AddMonoidAlgebra.basis G R).constr R fun v => AddMonoidAlgebra.single v (θ v)

/-- The map `eulerLinear θ` multiplies a term of exponent `v` by `θ(v)`. -/
theorem eulerLinear_single (θ : G →+ R) (v : G) (r : R) :
    eulerLinear θ (single v r) = single v (θ v * r) := by
  have hv : single v r = r • AddMonoidAlgebra.basis G R v := by
    rw [AddMonoidAlgebra.basis_apply, AddMonoidAlgebra.smul_single', mul_one]
  rw [hv, eulerLinear, map_smul, Module.Basis.constr_basis, AddMonoidAlgebra.smul_single',
    mul_comm]

/-- The Euler derivation of the monoid algebra `R[G]` attached to an additive map `θ` from `G`
to `R`: it sends the monomial `x^v` to `θ(v) x^v`. -/
def eulerDerivation (θ : G →+ R) : Derivation R (AddMonoidAlgebra R G) (AddMonoidAlgebra R G) where
  toLinearMap := eulerLinear θ
  map_one_eq_zero' := by
    rw [AddMonoidAlgebra.one_def, eulerLinear_single, map_zero, zero_mul, single_zero]
  leibniz' a b := by
    induction a using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [add_mul, map_add, hx, hy, map_add, add_smul, smul_add]; abel
    | single u r =>
      induction b using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy => rw [mul_add, map_add, hx, hy, map_add, add_smul, smul_add]; abel
      | single v t =>
        rw [single_mul_single, eulerLinear_single, eulerLinear_single, eulerLinear_single,
          smul_eq_mul, smul_eq_mul, single_mul_single, single_mul_single, add_comm v u,
          ← single_add, map_add]
        congr 1
        ring

/-- The Euler derivation multiplies a term of exponent `v` by `θ(v)`. -/
theorem eulerDerivation_single (θ : G →+ R) (v : G) (r : R) :
    eulerDerivation θ (single v r) = single v (θ v * r) :=
  eulerLinear_single θ v r

end AddMonoidAlgebra

namespace KaehlerDifferential

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- The value of a differential 2-form of the `R`-algebra `S` on two derivations of `S`, as a
linear form on the second exterior power of the module of differentials: the value of
`ω ∧ η` on `(D₁, D₂)` is `ω(D₁) η(D₂) - ω(D₂) η(D₁)`. -/
def evalTwo (D₁ D₂ : Derivation R S S) : ⋀[S]^2 Ω[S⁄R] →ₗ[S] S :=
  exteriorPower.alternatingMapToDual S Ω[S⁄R] 2
    ![D₁.liftKaehlerDifferential, D₂.liftKaehlerDifferential]

/-- The value of `ω ∧ η` on the derivations `D₁`, `D₂` is `ω(D₁) η(D₂) - ω(D₂) η(D₁)`. -/
theorem evalTwo_ιMulti (D₁ D₂ : Derivation R S S) (ω η : Ω[S⁄R]) :
    evalTwo D₁ D₂ (exteriorPower.ιMulti S 2 ![ω, η]) =
      D₁.liftKaehlerDifferential ω * D₂.liftKaehlerDifferential η -
        D₂.liftKaehlerDifferential ω * D₁.liftKaehlerDifferential η := by
  rw [evalTwo, exteriorPower.alternatingMapToDual_apply_ιMulti, Matrix.det_fin_two]
  simp

end KaehlerDifferential

namespace AddMonoidAlgebra

variable {R G : Type*} [CommRing R] [AddCommMonoid G]

/-- The form `x^a dx^v` has the value `θ(v) x^(a + v)` on the Euler derivation attached to
`θ`. -/
theorem eulerDerivation_single_smul_D (θ : G →+ R) (a v : G) :
    (eulerDerivation θ).liftKaehlerDifferential
        (single a (1 : R) • KaehlerDifferential.D R (AddMonoidAlgebra R G) (single v 1)) =
      single (a + v) (θ v) := by
  rw [map_smul, Derivation.liftKaehlerDifferential_comp_D, eulerDerivation_single, smul_eq_mul,
    single_mul_single, mul_one, one_mul]

/-- The value of `x^a dx^v ∧ x^b dx^w` on the Euler derivations attached to `θ₁` and `θ₂` is
`(θ₁(v) θ₂(w) - θ₂(v) θ₁(w)) x^(a + v + b + w)`. -/
theorem evalTwo_single_smul_D (θ₁ θ₂ : G →+ R) (a v b w : G) :
    KaehlerDifferential.evalTwo (eulerDerivation θ₁) (eulerDerivation θ₂)
        (exteriorPower.ιMulti (AddMonoidAlgebra R G) 2
          ![single a (1 : R) • KaehlerDifferential.D R (AddMonoidAlgebra R G) (single v 1),
            single b (1 : R) • KaehlerDifferential.D R (AddMonoidAlgebra R G) (single w 1)]) =
      single (a + v + (b + w)) (θ₁ v * θ₂ w - θ₂ v * θ₁ w) := by
  rw [KaehlerDifferential.evalTwo_ιMulti, eulerDerivation_single_smul_D,
    eulerDerivation_single_smul_D, eulerDerivation_single_smul_D, eulerDerivation_single_smul_D,
    single_mul_single, single_mul_single, single_sub]

/-- The value on the Euler derivations attached to `θ₁` and `θ₂` of a 2-form
`∑ c_ij x^(a_i) dx^(v_i) ∧ x^(a_j) dx^(v_j)`. -/
theorem evalTwo_sum_single_smul_D {ι : Type*} [Fintype ι] (θ₁ θ₂ : G →+ R) (c : ι → ι → R)
    (a v : ι → G) :
    KaehlerDifferential.evalTwo (eulerDerivation θ₁) (eulerDerivation θ₂)
        (∑ i, ∑ j, algebraMap R (AddMonoidAlgebra R G) (c i j) •
          exteriorPower.ιMulti (AddMonoidAlgebra R G) 2
            ![single (a i) (1 : R) • KaehlerDifferential.D R (AddMonoidAlgebra R G)
                (single (v i) 1),
              single (a j) (1 : R) • KaehlerDifferential.D R (AddMonoidAlgebra R G)
                (single (v j) 1)]) =
      ∑ i, ∑ j, single (a i + v i + (a j + v j))
        (c i j * (θ₁ (v i) * θ₂ (v j) - θ₂ (v i) * θ₁ (v j))) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, evalTwo_single_smul_D, smul_eq_mul, coe_algebraMap, Function.comp_apply,
    Algebra.algebraMap_self, RingHom.id_apply, single_mul_single, zero_add]

end AddMonoidAlgebra
