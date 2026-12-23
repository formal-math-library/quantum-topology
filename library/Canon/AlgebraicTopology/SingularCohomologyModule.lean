import Canon.AlgebraicTopology.SingularCohomology

/-!
# Singular cohomology with coefficients in a module

The singular cohomology modules `H^q(X; M)` of a topological space `X` with coefficients in a
module `M` over a commutative ring.
-/

universe u v w

namespace AlgebraicTopology

/-- The `q`-th singular cohomology `H^q(X; M)` of a topological space `X` with coefficients in a
module `M` over a commutative ring `R`: the `R`-module of singular `q`-cocycles of `X` with values
in `M` modulo the singular `q`-coboundaries. The singular `q`-cochains are the `R`-linear maps
from the singular chains `S_q(X; R)` to `M`, given by their values on the singular `q`-simplices,
and the coboundary `δ` is the dual of the boundary of chains, `(δ f) c = f (∂ c)`. It is
`AlgebraicTopology.singularCohomologyB` with its module structure.
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.26.
See more: Miller, Lectures on Algebraic Topology, Notation 26.4, Definition 26.5; Powell, Algebraic
Topology IV; Gathmann, Algebraic Topology of Smooth Manifolds, Construction 8.10
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.28.
See more: Miller, Lectures on Algebraic Topology, Notation 26.4, Definition 26.5; Møller, From singular
chains to Alexander Duality, Definition 4.1; Anschütz, Lecture notes on étale cohomology, Definition
2.14
Convention: the degree `q` is a natural number; in negative degrees the chains, the cochains and the cohomology are zero. -/
abbrev singularCohomologyModule (R : Type w) [CommRing R] (X : Type u) [TopologicalSpace X]
    (M : Type v) [AddCommGroup M] [Module R M] (q : ℕ) : Type (max u v) :=
  singularCohomologyB R X M q

end AlgebraicTopology
