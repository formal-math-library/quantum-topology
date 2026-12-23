import Canon.Lemmas.Cluster.TorusModel
import Canon.Lemmas.QuantumTorus.Presentation
import Canon.RingTheory.SkewFieldOfFractions
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.RingQuot
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# The skew field of a quantum torus given by generators and relations

The quantum torus of an antisymmetric integer matrix `A` at a unit `u` of the ground ring `R` is
often given by generators and relations: it is the quotient of the ring of non-commutative Laurent
polynomials in variables `x i` by the relations `x i * x j = u ^ A i j • (x j * x i)`. For `u = v²`
this algebra is isomorphic to `Skein.QuantumTorus R v` of the form with Gram matrix `A`, the
variables being the basis vectors of the standard basis. Hence `Skein.QuantumTorus.FractionField`
is a skew field of fractions of the algebra given by generators and relations.

## Main definitions and results

* `Checks.QuantumTorusFractions.PresentedTorus u A`: the algebra given by generators and
  relations.
* `Checks.QuantumTorusFractions.exists_algEquiv`: it is the quantum torus.
* `Checks.QuantumTorusFractions.exists_isSkewFieldOfFractions`: the skew field of fractions of the
  quantum torus is one of the algebra given by generators and relations.
-/

namespace Checks.QuantumTorusFractions

open Skein Cluster

variable {R I : Type*} [CommRing R]

/-- The variable `x i` of the ring of non-commutative Laurent polynomials, which is the group
algebra of the free group. -/
noncomputable def laurentVar (R : Type*) [CommRing R] {I : Type*} (i : I) :
    MonoidAlgebra R (FreeGroup I) :=
  MonoidAlgebra.of R (FreeGroup I) (FreeGroup.of i)

/-- The relations `x i * x j = u ^ A i j • (x j * x i)` between the variables. -/
inductive Relation (u : Rˣ) (A : Matrix I I ℤ) :
    MonoidAlgebra R (FreeGroup I) → MonoidAlgebra R (FreeGroup I) → Prop
  | comm (i j : I) : Relation u A (laurentVar R i * laurentVar R j)
      (((u ^ A i j : Rˣ) : R) • (laurentVar R j * laurentVar R i))

/-- The algebra with invertible generators `x i` and the relations
`x i * x j = u ^ A i j • (x j * x i)`. -/
abbrev PresentedTorus (u : Rˣ) (A : Matrix I I ℤ) : Type _ :=
  RingQuot (Relation u A)

/-- The generator `x i` of the presented algebra, as a unit. -/
noncomputable def gen (u : Rˣ) (A : Matrix I I ℤ) (i : I) : (PresentedTorus u A)ˣ :=
  Units.map ((RingQuot.mkAlgHom R (Relation u A) : _ →* PresentedTorus u A).comp
    (MonoidAlgebra.of R (FreeGroup I))) (toUnits (FreeGroup.of i))

/-- The generator is the class of the variable. -/
theorem coe_gen (u : Rˣ) (A : Matrix I I ℤ) (i : I) :
    (gen u A i : PresentedTorus u A) = RingQuot.mkAlgHom R (Relation u A) (laurentVar R i) :=
  rfl

/-- The generators satisfy the relations. -/
theorem gen_mul_gen (u : Rˣ) (A : Matrix I I ℤ) (i j : I) :
    (gen u A i : PresentedTorus u A) * gen u A j =
      ((u ^ A i j : Rˣ) : R) • ((gen u A j : PresentedTorus u A) * gen u A i) := by
  rw [coe_gen, coe_gen, ← map_mul, RingQuot.mkAlgHom_rel R (Relation.comm i j), map_smul, map_mul]

/-- Two algebra maps out of the presented algebra that agree on the generators are equal. -/
theorem algHom_ext_gen {B : Type*} [Ring B] [Algebra R B] {u : Rˣ} {A : Matrix I I ℤ}
    {φ ψ : PresentedTorus u A →ₐ[R] B}
    (h : ∀ i, φ (gen u A i : PresentedTorus u A) = ψ (gen u A i : PresentedTorus u A)) :
    φ = ψ := by
  exact RingQuot.ringQuot_ext' R _ _
    ((MonoidAlgebra.lift R B (FreeGroup I)).symm.injective (FreeGroup.ext_hom _ _ h))

/-- The quantum torus with basis `e k` is presented by the basis vectors of the standard basis and
the relations `x i * x j = u ^ A i j • (x j * x i)` with `u = v ^ 2`. -/
theorem exists_algEquiv [Fintype I] [DecidableEq I] (v : Rˣ) (A : Matrix I I ℤ)
    (hA : A.transpose = -A) :
    ∃ φ : PresentedTorus (v ^ 2) A ≃ₐ[R] QuantumTorus R v (TorusModel.form A),
      ∀ i, φ (gen (v ^ 2) A i : PresentedTorus (v ^ 2) A) =
        QuantumTorus.e v (TorusModel.form A) (Pi.single i 1) := by
  have hskew : ∀ a b, TorusModel.form A b a = -TorusModel.form A a b := fun a b => by
    rw [TorusModel.form_apply, TorusModel.form_apply, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, hA, Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]
  have hpow : ∀ i j, (v ^ 2) ^ A i j =
      v ^ (2 * TorusModel.form A (Pi.single i 1) (Pi.single j 1)) := fun i j => by
    rw [TorusModel.form_single, zpow_mul]
    norm_cast
  obtain ⟨ψ, hψ⟩ := QuantumTorus.exists_algHom_single v (TorusModel.form A) hskew
    (gen (v ^ 2) A) fun i j => by rw [gen_mul_gen, hpow]
  let f : MonoidAlgebra R (FreeGroup I) →ₐ[R] QuantumTorus R v (TorusModel.form A) :=
    MonoidAlgebra.lift R _ _ ((Units.coeHom _).comp
      (FreeGroup.lift fun i => QuantumTorus.eUnit v (TorusModel.form A) (Pi.single i 1)))
  have hf : ∀ i, f (laurentVar R i) = QuantumTorus.e v (TorusModel.form A) (Pi.single i 1) := by
    intro i
    simp [f, laurentVar, QuantumTorus.coe_eUnit]
  have hrel : ∀ ⦃x y⦄, Relation (v ^ 2) A x y → f x = f y := by
    rintro _ _ ⟨i, j⟩
    rw [map_smul, map_mul, map_mul, hf, hf, QuantumTorus.e_mul_e_comm, hpow,
      hskew (Pi.single i 1), sub_neg_eq_add, two_mul]
  let φ := RingQuot.liftAlgHom R ⟨f, hrel⟩
  have hφ : ∀ i, φ (gen (v ^ 2) A i : PresentedTorus (v ^ 2) A) =
      QuantumTorus.e v (TorusModel.form A) (Pi.single i 1) := fun i => by
    rw [coe_gen, RingQuot.liftAlgHom_mkAlgHom_apply, hf]
  refine ⟨AlgEquiv.ofAlgHom φ ψ (QuantumTorus.algHom_ext_single _ _ fun i => ?_)
    (algHom_ext_gen fun i => ?_), hφ⟩
  · rw [AlgHom.comp_apply, hψ, hφ, AlgHom.id_apply]
  · rw [AlgHom.comp_apply, hφ, hψ, AlgHom.id_apply]

/-- `Skein.QuantumTorus.FractionField` is a skew field of fractions of the algebra given by
generators and relations, each generator going to the monomial of a standard basis vector. -/
theorem exists_isSkewFieldOfFractions [IsDomain R] [Fintype I] [DecidableEq I] (v : Rˣ)
    (A : Matrix I I ℤ) (hA : A.transpose = -A) :
    ∃ φ : PresentedTorus (v ^ 2) A →ₐ[R] QuantumTorus.FractionField R v (TorusModel.form A),
      (∀ i, φ (gen (v ^ 2) A i : PresentedTorus (v ^ 2) A) =
        TorusModel.monomial v A (Pi.single i 1)) ∧ IsSkewFieldOfFractions φ.toRingHom := by
  obtain ⟨φ, hφ⟩ := exists_algEquiv v A hA
  refine ⟨(QuantumTorus.toFractionField v (TorusModel.form A)).comp φ.toAlgHom,
    fun i => congrArg (QuantumTorus.toFractionField v (TorusModel.form A)) (hφ i),
    QuantumTorus.toFractionField_injective.comp φ.injective, fun x => ?_⟩
  obtain ⟨P, Q, hQ, rfl⟩ := QuantumTorus.FractionField.exists_eq_mul_inv x
  refine ⟨φ.symm P, φ.symm Q, (map_ne_zero_iff _ φ.symm.injective).2 hQ, ?_⟩
  simp

end Checks.QuantumTorusFractions
