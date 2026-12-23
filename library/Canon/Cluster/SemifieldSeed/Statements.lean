import Canon.Cluster.CartanCounterpart
import Canon.Cluster.SemifieldSeed

/-!
# The Laurent phenomenon and the finite type classification of cluster algebras

Statements of the Laurent phenomenon of Fomin and Zelevinsky for cluster algebras with
coefficients in a semifield, of their finite type criterion, and of the Cartan–Killing type of a
cluster algebra of finite type.
-/

namespace Cluster

open ClusterAlgebra

universe u v

/-- **The Laurent phenomenon.** Let `S₀` be a seed of rank `n` in a field `F` with coefficients in
a semifield `P`, and `S` a seed reached from it by mutations. Every cluster variable of the
cluster algebra of `S₀` is a Laurent polynomial, with coefficients in the group ring `ℤP`, in the
cluster of `S`.

Catalogue: qt-thm-w-laurent-phenomenon-for-cluster-algebras-fominzel
First proved or stated (we believe): Fomin, Zelevinsky (2002), Cluster algebras I: Foundations. -/
theorem clusterVariables_subset_laurentRing {P : Type u} [CoefficientSemifield P] {F : Type v}
    [Field F] [Algebra (MonoidAlgebra ℤ P) F] {n : ℕ}
    (S₀ S : SemifieldSeed P F (Fin n)) (hS : S₀.Reachable S) :
    S₀.clusterVariables ⊆ (S.laurentRing : Set F) := sorry

/-- **The finite type criterion.** The set of cluster variables of the cluster algebra of the seed
`S₀` is finite if and only if some seed reachable from `S₀` has an exchange matrix whose Cartan
counterpart is a Cartan matrix of finite type.

Catalogue: qt-thm-w-finite-type-criterion-for-cluster-algebras-via-t
First proved or stated (we believe): Fomin, Zelevinsky (2003), Cluster algebras II: Finite type classification. -/
theorem finite_clusterVariables_iff_exists_isFiniteTypeCartan {P : Type u}
    [CoefficientSemifield P] {F : Type v} [Field F] [Algebra (MonoidAlgebra ℤ P) F] {n : ℕ}
    (S₀ : SemifieldSeed P F (Fin n)) :
    S₀.clusterVariables.Finite ↔
      ∃ S, S₀.Reachable S ∧ S.B.cartanCounterpart.IsFiniteTypeCartan := sorry

/-- **The Cartan–Killing type of a cluster algebra of finite type.** A cluster algebra of finite
type has a seed whose exchange matrix has a Cartan counterpart of finite type, and any two such
seeds give Cartan matrices of the same Cartan–Killing type. Every Cartan matrix `C` of finite
type is the counterpart of some skew-symmetrizable matrix, and, for every such matrix `B`, every
cluster algebra with `B` as the exchange matrix of one of its seeds, over any semifield of
coefficients, is of finite type and of the type of `C`.  Cluster algebras whose initial seeds
have the same exchange matrix, whatever their coefficients, are simultaneously of finite or of
infinite type.

Catalogue: qt-thm-w-cartankilling-type-of-a-finite-type-cluster-alge
First proved or stated (we believe): Fomin, Zelevinsky (2003), Cluster algebras II: Finite type classification. -/
theorem cartanKillingType_wellDefined_and_surjective :
    (∀ {P : Type u} [CoefficientSemifield P] {F : Type v} [Field F]
      [Algebra (MonoidAlgebra ℤ P) F] {n : ℕ} (S₀ : SemifieldSeed P F (Fin n)),
      S₀.IsFiniteType →
        (∃ S, S₀.Reachable S ∧ S.B.cartanCounterpart.IsFiniteTypeCartan) ∧
          ∀ S S', S₀.Reachable S → S₀.Reachable S' →
            S.B.cartanCounterpart.IsFiniteTypeCartan → S'.B.cartanCounterpart.IsFiniteTypeCartan →
              S.B.cartanCounterpart.SameCartanKillingType S'.B.cartanCounterpart) ∧
    (∀ (n : ℕ) (C : Matrix (Fin n) (Fin n) ℤ), C.IsFiniteTypeCartan →
      (∃ B : Matrix (Fin n) (Fin n) ℤ, B.IsSkewSymmetrizable ∧ B.cartanCounterpart = C) ∧
      ∀ B : Matrix (Fin n) (Fin n) ℤ, B.IsSkewSymmetrizable → B.cartanCounterpart = C →
        ∀ {P : Type u} [CoefficientSemifield P] {F : Type v} [Field F]
          [Algebra (MonoidAlgebra ℤ P) F] (S₀ S : SemifieldSeed P F (Fin n)),
          S₀.Reachable S → S.B = B →
            S₀.IsFiniteType ∧ ∀ T, S₀.Reachable T → T.B.cartanCounterpart.IsFiniteTypeCartan →
              T.B.cartanCounterpart.SameCartanKillingType C) ∧
    ∀ (n : ℕ) {P : Type u} [CoefficientSemifield P] {F : Type v} [Field F]
      [Algebra (MonoidAlgebra ℤ P) F] {P' : Type u} [CoefficientSemifield P'] {F' : Type v}
      [Field F'] [Algebra (MonoidAlgebra ℤ P') F'] (S₀ : SemifieldSeed P F (Fin n))
      (S₀' : SemifieldSeed P' F' (Fin n)), S₀.B = S₀'.B →
        (S₀.IsFiniteType ↔ S₀'.IsFiniteType) := sorry

end Cluster
