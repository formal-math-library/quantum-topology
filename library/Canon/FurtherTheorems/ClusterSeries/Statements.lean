import Canon.StandardForms.ClusterType
import Canon.StandardForms.ClusterType.SignSkewSymmetric

/-!
# The Cartan–Killing type determines the series

* `FurtherTheorems.ClusterSeries.isStronglyIsomorphicSeries_of_sameCartanKillingType`: two series of
  cluster algebras of finite type with one Cartan–Killing type are strongly isomorphic.
-/

open Cluster StandardForms.ClusterType
open ClusterAlgebra (CoefficientSemifield)

universe u v w

namespace FurtherTheorems.ClusterSeries

/-- **Series of one Cartan–Killing type are strongly isomorphic.** Let `B` and `B'` be
sign-skew-symmetric matrices whose Cartan counterparts are Cartan matrices of finite type of the
same Cartan–Killing type. Over every semifield `P` the two series of cluster algebras are strongly
isomorphic, by a bijection `e` of coefficient tuples: the cluster algebra with exchange matrix `B`
and coefficients `y` is strongly isomorphic to the one with exchange matrix `B'` and coefficients
`e y`. In particular all sign-skew-symmetric matrices with one Cartan counterpart `A` of finite
type have strongly isomorphic series.

Catalogue: qt-thm-w-part-fomin-zelevinsky-laurent-finite-type-2 -/
theorem isStronglyIsomorphicSeries_of_sameCartanKillingType (P : Type u)
    [CoefficientSemifield P] :
    (∀ {n n' : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (B' : Matrix (Fin n') (Fin n') ℤ),
      IsSignSkewSymmetric B → IsSignSkewSymmetric B' →
      B.cartanCounterpart.IsFiniteTypeCartan → B'.cartanCounterpart.IsFiniteTypeCartan →
      B.cartanCounterpart.SameCartanKillingType B'.cartanCounterpart →
        IsStronglyIsomorphicSeries P B B' ∧
        ∃ e : (Fin n → P) ≃ (Fin n' → P), ∀ {F : Type v} [Field F] [Algebra (MonoidAlgebra ℤ P) F]
          {F' : Type w} [Field F'] [Algebra (MonoidAlgebra ℤ P) F'] (S : SemifieldSeed P F (Fin n))
          (S' : SemifieldSeed P F' (Fin n')), S.B = B → S'.B = B' → S'.y = e S.y →
            IsStronglyIsomorphic S S') ∧
    ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ), A.IsFiniteTypeCartan →
      ∀ B B' : Matrix (Fin n) (Fin n) ℤ, IsSignSkewSymmetric B → IsSignSkewSymmetric B' →
        B.cartanCounterpart = A → B'.cartanCounterpart = A → IsStronglyIsomorphicSeries P B B' :=
  sorry

end FurtherTheorems.ClusterSeries
