import Canon.Cluster.CartanCounterpart
import Canon.Cluster.ExchangeMatrix
import Canon.Cluster.ReachableClusters
import Canon.RingTheory.ClusterAlgebra.Geometric
import Mathlib.RingTheory.AlgebraicIndependent.Defs

/-!
# The type of a cluster algebra of finite type

By the classification of Fomin and Zelevinsky a cluster algebra with finitely many cluster
variables has a seed whose exchange matrix has a Cartan matrix of finite type as counterpart, and
this matrix, up to renumbering, is the type of the algebra.

## Main definitions

* `Cluster.SkewSymmetrizableSeed.HasFiniteClusterType`: the cluster algebra of a labelled seed is
  of finite type, with a given type.
-/

namespace Cluster.SkewSymmetrizableSeed

variable {F : Type*} [Field F] {m : ℕ} {ex : Finset (Fin m)} {J : Type*}

/-- The labelled seed `S` defines a cluster algebra **of finite cluster type `A`**: its extended
cluster is algebraically independent and the principal part of its matrix is skew-symmetrizable,
it has finitely many cluster variables, and the Cartan counterpart of the principal part of the
matrix of some seed reached from it is, up to renumbering, the Cartan matrix `A` of finite type.

See more: fomin-zelevinsky-cluster-algebras-ii p.6
See more: hernandez-leclerc-cluster-algebras-quantum p.7
Convention: the type is given by a Cartan matrix, one for each Cartan–Killing class; frozen labels are allowed. Independence is over `ℤ`, as the indeterminates of the source's field of rational functions are, which forces characteristic zero; where `S` is not a seed the predicate is false. -/
def HasFiniteClusterType [Finite J] [DecidableEq J] (S : (Fin m → F) × Matrix (Fin m) ex ℤ)
    (A : Matrix J J ℤ) : Prop :=
  AlgebraicIndependent ℤ S.1 ∧ (Cluster.principalPart S.2).IsSkewSymmetrizable ∧
    A.IsFiniteTypeCartan ∧ (clusterVariables S).Finite ∧
    ∃ T, LabelledReachable S T ∧
      (Cluster.principalPart T.2).cartanCounterpart.SameCartanKillingType A

end Cluster.SkewSymmetrizableSeed
