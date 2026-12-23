import Canon.Lemmas.GeometricCanonicalBasis.FlagRepresentable

/-!
# The variety of representations of a graph with a stable flag

For a sequence `ν` of dimension vectors the pairs of a representation of an oriented graph on a
graded vector space and a flag of type `ν` that it stabilises form a scheme over the space of all
representations.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {I Ω : Type u} [Finite I] (out inn : Ω → I) (k : Type u) [Field k] {m : ℕ} (d : I → ℕ)
  (ν : Fin m → I → ℕ)

/-- The variety of the pairs of a representation of an oriented graph on the graded vector space
with parts `k ^ d i` and a flag of graded subspaces of type `ν` that it stabilises: the scheme that
represents the functor of families of such pairs. The quotient with number `r` of the flag has the
dimension `ν r i` at the vertex `i`. In a flag of type `(i, a)` it is concentrated at the vertex
`i r` and has the dimension `a r` there: this is the case `ν r = Pi.single (i r) (a r)`. The variety
is empty unless the `ν r` add up to `d`.

See more: kashiwara-saito-geometric-crystal p.16 -/
noncomputable def flagScheme : Scheme.{u} :=
  (stableFlagFunctor out inn k d ν).reprX

/-- A morphism from `T` to the variety of representations with a stable flag is the same as a family
of such pairs over `T`. -/
noncomputable def flagSchemeRepresentableBy :
    (stableFlagFunctor out inn k d ν).RepresentableBy (flagScheme out inn k d ν) :=
  (stableFlagFunctor out inn k d ν).representableBy

/-- The projection from the variety of representations with a stable flag to the space of all
representations.

See more: kashiwara-saito-geometric-crystal p.16 -/
noncomputable def flagMap : flagScheme out inn k d ν ⟶ repSpace out inn k d :=
  ((flagSchemeRepresentableBy out inn k d ν).homEquiv (𝟙 _)).rep

end ComparisonTheorems.GeometricCanonicalBasis
