import Canon.Cluster.FieldSeedMutationAt
import Canon.RingTheory.Poisson.DeformationQuantization
import Mathlib.Logic.Relation

/-!
# Log-canonical Poisson brackets and cluster algebras

A Poisson bracket is log-canonical in a family `x` when the bracket of any two of its members is a
constant multiple of their product.  Gekhtman, Shapiro and Vainshtein call a Poisson bracket on
the field of a cluster algebra of geometric type compatible with the cluster algebra when it is
log-canonical in every extended cluster.

## Main definitions

* `PoissonAlgebra.IsLogCanonicalWith`: the bracket is log-canonical with given coefficients.
* `PoissonAlgebra.IsLogCanonical`: the bracket is log-canonical with some coefficients.
* `Cluster.SkewSymmetrizableSeed.LabelledReachable`: a finite sequence of mutations leads from
  one labelled pair of a family and an exchange matrix to another.
* `PoissonAlgebra.IsClusterCompatible`: the bracket is log-canonical in every extended cluster.
-/

namespace PoissonAlgebra

variable {k A ι : Type*} [CommRing k] [CommRing A] [Algebra k A]

/-- The Poisson bracket `P` is **log-canonical** in the family `x` with the coefficient matrix
`Ω`: the matrix `Ω` is skew-symmetric and `{x i, x j} = Ω i j • (x i * x j)` for all `i`, `j`.

See more: berenstein-zelevinsky-quantum-cluster p.11
Convention: stated for every family in an algebra over any commutative ring; `Ω` is the only such matrix when the members are nonzero in a field over a field, as in a cluster. -/
def IsLogCanonicalWith (P : PoissonAlgebra k A) (x : ι → A) (Ω : Matrix ι ι k) : Prop :=
  Ω.transpose = -Ω ∧ ∀ i j, P.bracket (x i) (x j) = Ω i j • (x i * x j)

/-- The Poisson bracket `P` is **log-canonical** in the family `x`: it is log-canonical with some
skew-symmetric matrix of constants.

See more: berenstein-zelevinsky-quantum-cluster p.11
Convention: the constants are elements of the ground ring and form a skew-symmetric matrix, which antisymmetry forces for a cluster in characteristic zero. -/
def IsLogCanonical (P : PoissonAlgebra k A) (x : ι → A) : Prop :=
  ∃ Ω, P.IsLogCanonicalWith x Ω

end PoissonAlgebra

namespace Cluster.SkewSymmetrizableSeed

variable {F : Type*} [Field F] {m : ℕ} {ex : Finset (Fin m)}

/-- A finite sequence of mutations at exchangeable labels, possibly empty, leads from the
labelled pair `S` of a family and an exchange matrix to the pair `T`. When `S` is a seed, the
families of the pairs reachable from it are the extended clusters of its cluster algebra.

See more: berenstein-zelevinsky-quantum-cluster p.4
Convention: the labels are kept along the sequence, and the field is any field, so that seeds over `ℂ` are allowed as well as seeds over `ℚ`. -/
def LabelledReachable (S T : (Fin m → F) × Matrix (Fin m) ex ℤ) : Prop :=
  Relation.ReflTransGen (fun U V => ∃ k, V = mutationAt k U.1 U.2) S T

end Cluster.SkewSymmetrizableSeed

namespace PoissonAlgebra

variable {k F : Type*} [CommRing k] [Field F] [Algebra k F] {m : ℕ} {ex : Finset (Fin m)}

/-- The Poisson bracket `P` is **compatible** with the cluster algebra of geometric type of the
initial extended cluster `x` and exchange matrix `B`: it is log-canonical in the extended cluster
of every seed reached from `(x, B)` by mutations.

See more: berenstein-zelevinsky-quantum-cluster p.11
Convention: each extended cluster has its own coefficient matrix; stated for every family and every integer matrix, the sources' case being that of a seed. -/
def IsClusterCompatible (P : PoissonAlgebra k F) (x : Fin m → F) (B : Matrix (Fin m) ex ℤ) :
    Prop :=
  ∀ T, Cluster.SkewSymmetrizableSeed.LabelledReachable (x, B) T → P.IsLogCanonical T.1

end PoissonAlgebra
