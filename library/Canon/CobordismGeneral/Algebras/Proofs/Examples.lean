import Canon.CobordismGeneral.Algebras.Proofs.SeparableMorita
import Canon.Lemmas.Frobenius.GroundRing
import Canon.Frobenius.Witnesses.Examples
import Mathlib.Algebra.DualNumber
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Algebras that are and are not Morita equivalent to finite separable ones

`k × k` is finite-dimensional and separable, hence Morita equivalent to such an algebra by the
identity. A polynomial algebra is not finite-dimensional and the algebra of dual numbers is not
separable, so neither is Morita equivalent to a finite-dimensional separable algebra.

## Main results

* `CobordismGeneral.Algebras.exists_equivalence_prod`
* `CobordismGeneral.Algebras.not_exists_equivalence_polynomial`
* `CobordismGeneral.Algebras.not_exists_equivalence_dualNumber`
-/

universe u

open CategoryTheory Bicategory Polynomial Morita

namespace CobordismGeneral.Algebras

variable (k : Type u) [Field k]

/-- `k × k` is Morita equivalent to a finite-dimensional separable algebra, namely itself. -/
theorem exists_equivalence_prod :
    ∃ B : Alg2.{u} k, Module.Finite k B.carrier ∧ Frobenius.IsSeparableAlgebra k B.carrier ∧
      Nonempty (Bicategory.Equivalence (Alg2.of k (k × k)) B) :=
  ⟨_, inferInstanceAs (Module.Finite k (k × k)), Frobenius.isSeparableAlgebra_prod k,
    ⟨Bicategory.Equivalence.id _⟩⟩

/-- The polynomial algebra is not Morita equivalent to a finite-dimensional separable algebra. -/
theorem not_exists_equivalence_polynomial :
    ¬ ∃ B : Alg2.{u} k, Module.Finite k B.carrier ∧ Frobenius.IsSeparableAlgebra k B.carrier ∧
      Nonempty (Bicategory.Equivalence (Alg2.of k k[X]) B) :=
  fun ⟨_, _, hB, ⟨e⟩⟩ =>
    Polynomial.not_finite (R := k) (finite_separable_of_equivalence e hB).1

/-- The algebra of dual numbers is not Morita equivalent to a finite-dimensional separable
algebra. -/
theorem not_exists_equivalence_dualNumber :
    ¬ ∃ B : Alg2.{u} k, Module.Finite k B.carrier ∧ Frobenius.IsSeparableAlgebra k B.carrier ∧
      Nonempty (Bicategory.Equivalence (Alg2.of k (DualNumber k)) B) :=
  fun ⟨_, _, hB, ⟨e⟩⟩ => Frobenius.DualNumberWitness.not_isSeparableAlgebra_dualNumber
    (finite_separable_of_equivalence e hB).2

end CobordismGeneral.Algebras
