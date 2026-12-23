/-
The state sum of Crane, Kauffman and Yetter on a triangulation of an oriented 4-manifold.
-/
import Canon.CraneYetter.FifteenJ
import Canon.StateSum.ManifoldInvariant
import Canon.TensorCat.Modular

/-!
# The Crane–Yetter state sum

For a semisimple ribbon category with chosen simple objects and chosen bases of the coupling
spaces, Crane, Kauffman and Yetter give every colouring of a triangulation with ordered
vertices of an oriented 4-manifold a weight, a product over the simplices, and sum the
weights over all colourings. This sum is the state sum of the triangulation, and it is what
is defined here.

A colouring `c` gives a label `c(σ)` to every triangle `σ` and a label `c(τ)` to every
tetrahedron `τ`, and to every tetrahedron with vertices `a < b < c < d` a vector `c⁺(τ)` of
the basis of the morphisms `S c{b,c,d} ⊗ S c{a,b,d} ⟶ S c(τ)` and a vector `c⁻(τ)` of the
basis of the morphisms `S c{a,c,d} ⊗ S c{a,b,c} ⟶ S c(τ)`. Its weight is

`N^(n₀ - n₁) ∏_σ dim S(c(σ)) ∏_τ dim S(c(τ))⁻¹ ∏_ξ ‖c, ξ‖`,

where `n₀` and `n₁` are the numbers of vertices and of edges, `dim` is the trace of the
identity, `N` is the sum of the squares of the dimensions of the chosen simple objects, and
`‖c, ξ‖` is the generalised 15j symbol of the 4-simplex `ξ` (`CraneYetter.fifteenJ`), the
scalar of a closed network with one strand for each of the ten triangles of `ξ`, taken in
mirror image when the increasing order of the vertices of `ξ` disagrees with the orientation.

The sum is formed from a triangulation, an order of its vertices, simple objects and bases.
Theorem 3.2 of Crane, Kauffman and Yetter says that its value depends on none of them, so
that it is an invariant of the oriented piecewise-linear manifold, the Crane–Yetter
invariant. That theorem is not proved here and is no part of the definition: the state sum
is given as a relation between a triangulation of an oriented manifold and a scalar, which
holds for every value that the sum takes with some simple objects and bases. A statement
about the invariant of a manifold speaks of all the state sums of its triangulations; for a
smooth manifold these are its triangulations of class `C¹`.

A manifold with a triangulation that has a state sum is compact, of dimension four and
closed: the signed sum of the 4-simplices of an oriented triangulation is a cycle, and it
must be a fundamental cycle.

## Main definitions

* `CraneYetter.IsStateSum.stateSum k θ S B oT`: the state sum of a triangulation with the
  signs `oT` on its 4-simplices, its vertices ordered by their numbering, for the objects `S`
  and the bases `B`.
* `CraneYetter.IsStateSum k θ M o T z`: the scalar `z` is a state sum of the triangulation
  `T` of the oriented manifold `(M, o)` for the pre-modular category with twist `θ`, with
  some simple objects and bases.
-/

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex
open scoped Manifold

universe w v u w'

namespace CraneYetter

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

variable {X : Type w'} [TopologicalSpace X] {T : TriangulationB X}

/-- The state sum `∑_c N^(n₀ - n₁) ∏_σ dim c(σ) ∏_τ dim c(τ)⁻¹ ∏_ξ ‖c, ξ‖` of Crane,
Kauffman and Yetter, for a braided category with duals and a twist `θ`, a family `S` of
objects on a set of labels, bases `B` of the spaces of morphisms `S a ⊗ S b ⟶ S c`, and a
triangulation `T` with signs `oT` on its 4-simplices, its vertices ordered by their
numbering. The sum runs over the colourings `c` of the complex of `T`; `σ` runs over its
triangles, `τ` over its tetrahedra and `ξ` over its 4-simplices; `dim` is the dimension of
the object of a label, the trace of its identity; `‖c, ξ‖` is the generalised 15j symbol
`CraneYetter.fifteenJ`, which reads the sign of `ξ` off `oT`; `N` is the sum of `(dim S a)²`
over the labels `a`; and `n₀`, `n₁` are the numbers of vertices and of edges of the
complex. -/
noncomputable def IsStateSum.stateSum (θ : 𝟭 C ≅ 𝟭 C) {I : Type*} (S : I → C)
    {ι : I → I → I → Type*}
    (B : ∀ a b c : I, Module.Basis (ι a b c) k (S a ⊗ S b ⟶ S c))
    (oT : T.Orientation 4) : k :=
  ∑ᶠ c : Colouring T.complex.toPreAbstractSimplicialComplex I ι,
    (∑ᶠ a : I, ribbonScalarDim k θ (S a) ^ 2) ^
        ((Set.ncard {v : Fin T.numVertices | ({v} : Finset _) ∈ T.complex.faces} : ℤ) -
          (Nat.card T.complex.toPreAbstractSimplicialComplex.OrdEdge : ℤ)) *
      (∏ᶠ σ : T.complex.toPreAbstractSimplicialComplex.OrdTriangle,
        ribbonScalarDim k θ (S (c.face σ))) *
      (∏ᶠ τ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron,
        (ribbonScalarDim k θ (S (c.tet τ)))⁻¹) *
      ∏ᶠ ξ : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex, fifteenJ k θ S B oT c ξ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

/-- The scalar `z` is a state sum of Crane, Kauffman and Yetter of the triangulation `T`,
with its vertices ordered by their numbering, of the oriented manifold `(M, o)`, for the
category `C` over `k` with the twist `θ`: a value of the sum `CY_C(M)` of the weights of
the colourings of `T`. That is: `C` with `θ` is pre-modular, and for some simple objects
`S a`, one in each isomorphism class, the unit object in its own, with the scalars as
endomorphisms and non-zero dimensions, some bases `B` of the spaces of morphisms
`S a ⊗ S b ⟶ S c`, and some signs `ε(Δ) = ±1` on the 4-simplices of `T` such that
`∑ ε(Δ) Δ`, each 4-simplex in the increasing order of its vertices, is a fundamental cycle
of `(M, o)`,

`z = ∑_c N^(n₀ - n₁) ∏_σ dim S(c(σ)) ∏_τ dim S(c(τ))⁻¹ ∏_ξ ‖c, ξ‖`,

the state sum (`CraneYetter.IsStateSum.stateSum`) of `T` with these signs, in which the
4-simplices with `ε = 1` are those whose vertex order agrees with the orientation. Here `c`
runs over the colourings, which label the triangles and the tetrahedra by simple objects and
give every tetrahedron two vectors of the bases; `σ`, `τ`, `ξ` run over the triangles,
tetrahedra and 4-simplices; `‖c, ξ‖` is the generalised 15j symbol `CraneYetter.fifteenJ`,
mirrored on the 4-simplices with `ε = -1`; `N = ∑_a (dim S a)²` must not be zero; and `n₀`,
`n₁` count the vertices and the edges.

The relation is stated for one triangulation and holds for the value of the sum with any
admissible simple objects and bases. That all these values, for all triangulations of a
piecewise-linear manifold, are one scalar, the Crane–Yetter invariant of the manifold, is
Theorem 3.2 of the source; it is not part of this definition.

See more: crane-kauffman-yetter-state-sum p.20
Convention: a relation between a triangulation and a scalar, not the invariant: the independence of the choices is left to theorems; no `z` unless `C` is pre-modular with `N ≠ 0` and non-zero dimensions and the signed 4-simplices form a fundamental cycle (so dimension four, compact, closed); the vertices are ordered by their numbering; the defaults `0` of sums, inverses and splittings are not reached. -/
def IsStateSum (θ : 𝟭 C ≅ 𝟭 C) (M : Type w') [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] (o : Manifold.Orientation I M) (T : TriangulationB M)
    (z : k) : Prop :=
  ∃ (S : SimpleClass C → C)
      (B : ∀ a b c : SimpleClass C,
        Module.Basis (Fin (Module.finrank k (S a ⊗ S b ⟶ S c))) k (S a ⊗ S b ⟶ S c))
      (oT : T.Orientation 4),
    IsPremodular k θ ∧
      (∀ a, ∃ _ : Simple (S a), SimpleClass.mk (S a) = a) ∧
      (∃ a, S a = 𝟙_ C) ∧
      (∀ a, Module.finrank k (S a ⟶ S a) = 1) ∧
      (∀ a, ribbonScalarDim k θ (S a) ≠ 0) ∧
      (∑ᶠ a, ribbonScalarDim k θ (S a) ^ 2) ≠ 0 ∧
      Manifold.IsFundamentalCycle o oT.singularChain ∧
      z = IsStateSum.stateSum k θ S B oT

end CraneYetter
