import Canon.Lemmas.GeometricCanonicalBasis.SequenceRepresentable

/-!
# The variety of exact sequences of representations of a graph

The exact sequences `0 → W → V → T → 0` of representations of an oriented graph, on graded vector
spaces with parts `k ^ w i`, `k ^ (t i + w i)` and `k ^ t i`, form a scheme.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {I Ω : Type u} (out inn : Ω → I) [Finite I] (k : Type u) [Field k] (t w : I → ℕ)

/-- The variety of the exact sequences `0 → W → V → T → 0` of representations of an oriented graph,
where `W`, `V` and `T` have the parts `k ^ w i`, `k ^ (t i + w i)` and `k ^ t i`: the scheme that
represents the functor of families of such sequences.

See more: kashiwara-saito-geometric-crystal p.17 -/
noncomputable def sequenceScheme : Scheme.{u} :=
  (repSequenceFunctor out inn k t w).reprX

end ComparisonTheorems.GeometricCanonicalBasis
