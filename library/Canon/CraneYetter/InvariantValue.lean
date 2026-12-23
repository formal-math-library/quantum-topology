/-
The invariant of Crane, Yetter and Kauffman as a sum over the states of a triangulation.
-/
import Canon.CraneYetter.FifteenJ
import Canon.StateSum.ManifoldInvariant
import Canon.TensorCat.Modular

/-!
# The Crane–Yetter–Kauffman invariant as a sum over states

For a ribbon fusion category with chosen simple objects, the invariant `CY_C(W)` of a closed
oriented 4-manifold `W` is computed from a triangulation with ordered vertices as a sum over
states. A state `(l, b)` labels every triangle by a simple object and picks, for every
tetrahedron, a vector of a chosen basis of its fusion space, the space of morphisms between
the objects on its four faces. The sum is

`D^(n₀ - n₁) ∑_(l, b) ∏_f d(l f) ∏_σ 15j_σ(l, b)`,

where `n₀` and `n₁` count the vertices and the edges, `d` is the dimension of a simple
object, `D` adds up the squares of the dimensions, and the symbol of a 4-simplex `σ` is the
scalar of a closed network with a strand for each of its ten triangles and a coupon for each
of its five tetrahedra. A coupon carries the basis vector of the state when the 4-simplex
induces on the tetrahedron the orientation of its vertex order, and the vector of the dual
basis, for the pairing of the fusion space with the reversed space by the trace, when it
induces the opposite one.

As for the state sum `CraneYetter.IsStateSum` in the form with a label on every tetrahedron,
that the sum depends neither on the triangulation nor on the objects and bases is a theorem
and no part of the definition: the invariant is given as a relation between a triangulation
of an oriented manifold and a scalar.

## Main definitions

* `CraneYetter.IsInvariantValue.dualVector k θ b i`: the vector dual to the `i`-th vector
  of a basis `b` of a space of morphisms `X ⟶ Y`, in the space `Y ⟶ X`, for the trace.
* `CraneYetter.IsInvariantValue.FusionSpace S l τ`: the fusion space of a tetrahedron.
* `CraneYetter.IsInvariantValue.symbol k θ S B l b ξ positive`: the symbol of a 4-simplex
  in a state.
* `CraneYetter.IsInvariantValue.stateSum k θ S B oT`: the sum over the states of a
  triangulation with the signs `oT` on its 4-simplices.
* `CraneYetter.IsInvariantValue k θ M o T z`: the scalar `z` is the value of the sum over
  the states of the triangulation `T` of the oriented manifold `(M, o)`, for some simple
  objects and bases.
-/

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex
open scoped Manifold

universe w v u w'

namespace CraneYetter

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

namespace IsInvariantValue

open Classical in
/-- The vector dual to the `i`-th vector of a basis `b` of the space of morphisms `X ⟶ Y`,
for the pairing `(f, g) ↦ tr (f ≫ g)` of that space with the space of morphisms `Y ⟶ X` by
the trace of a twist `θ`: the morphism `g : Y ⟶ X` with `tr (b i ≫ g) = 1` and
`tr (b j ≫ g) = 0` for the other indices `j`. When no morphism, or more than one, satisfies
these equations it is `0`; when the pairing is perfect, as in a ribbon fusion category whose
simple objects have the scalars as endomorphisms, these vectors form the dual basis of `b`. -/
noncomputable def dualVector (θ : 𝟭 C ≅ 𝟭 C) {X Y : C} {ι : Type*}
    (b : Module.Basis ι k (X ⟶ Y)) (i : ι) : Y ⟶ X :=
  if h : ∃! g : Y ⟶ X,
      ∀ j, endScalar k (ribbonTrace θ (b j ≫ g)) = if j = i then 1 else 0 then
    h.choose
  else 0

variable {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V} {I : Type*}

/-- The fusion space of a tetrahedron `τ` with vertices `a < b < c < d` whose faces carry the
labels `l`: the morphisms from the objects of the faces `{a, b, c}` and `{a, c, d}` to the
objects of the faces `{a, b, d}` and `{b, c, d}`. In the boundary of `τ`, with the
orientation of the vertex order, the first two faces have the sign `-1` and the last two the
sign `1`. The morphisms in the opposite direction form the space of the tetrahedron with
the reversed orientation. -/
abbrev FusionSpace (S : I → C) (l : K.OrdTriangle → I) (τ : K.OrdTetrahedron) : Type v :=
  S (l τ.face3) ⊗ S (l τ.face1) ⟶ S (l τ.face2) ⊗ S (l τ.face0)

open Classical in
/-- The symbol of a 4-simplex `ξ` with vertices `0 < 1 < 2 < 3 < 4` in the state `(l, b)`,
for objects `S a` on the labels and bases `B l τ` of the fusion spaces, taken as positive
when `positive` holds and as negative otherwise: the scalar of the closed network of the
4-simplex (`CraneYetter.fifteenJ.network`), which has the strand of the object of `l f` for
each of the ten triangles `f` and a coupon for each of the five tetrahedra `ξ̂ᵢ` (the face
`ξ̂ᵢ` omits the `i`-th vertex). For a positive 4-simplex the coupons of `ξ̂₄`, `ξ̂₂`, `ξ̂₀`,
on which the 4-simplex induces the orientation of the vertex order, carry the basis vectors
`b` picks, and the coupons of `ξ̂₃`, `ξ̂₁` carry the dual vectors of the basis vectors `b`
picks. For a negative one it is the scalar of the mirror image of the network
(`CraneYetter.fifteenJ.networkMirror`), in which `ξ̂₁`, `ξ̂₃` carry the basis vectors and
`ξ̂₀`, `ξ̂₂`, `ξ̂₄` the dual vectors. The networks take a dual vector in the form of its dual
morphism, between the dual objects, and apply the dual vector itself. The ten strands join
the five coupons as the edges of the complete graph on five vertices, which is not planar:
the strand `123`, from `ξ̂₄` to `ξ̂₀`, crosses over the strand `034`, which joins the two
other coupons `ξ̂₂` and `ξ̂₁`, and over the strand `134` next to it on its way into `ξ̂₀`. -/
noncomputable def symbol (θ : 𝟭 C ≅ 𝟭 C) (S : I → C)
    {ι : (K.OrdTriangle → I) → K.OrdTetrahedron → Type*}
    (B : ∀ l τ, Module.Basis (ι l τ) k (FusionSpace S l τ)) (l : K.OrdTriangle → I)
    (b : ∀ τ, ι l τ) (ξ : K.OrdFourSimplex) (positive : Prop) : k :=
  if positive then
    endScalar k (fifteenJ.network θ (B l ξ.face4 (b ξ.face4)) (B l ξ.face2 (b ξ.face2))
      (B l ξ.face0 (b ξ.face0)) ((dualVector k θ (B l ξ.face3) (b ξ.face3))ᘁ)
      ((dualVector k θ (B l ξ.face1) (b ξ.face1))ᘁ))
  else
    endScalar k (fifteenJ.networkMirror θ (B l ξ.face1 (b ξ.face1)) (B l ξ.face3 (b ξ.face3))
      ((dualVector k θ (B l ξ.face0) (b ξ.face0))ᘁ)
      ((dualVector k θ (B l ξ.face2) (b ξ.face2))ᘁ)
      ((dualVector k θ (B l ξ.face4) (b ξ.face4))ᘁ))

variable {X : Type w'} [TopologicalSpace X] {T : TriangulationB X}

/-- The sum `D^(n₀ - n₁) ∑_(l, b) ∏_f d(l f) ∏_σ 15j_σ(l, b)` over the states of a
triangulation `T` with signs `oT` on its 4-simplices, its vertices ordered by their
numbering, for a braided category with duals and a twist `θ`, a family `S` of objects on a
set of labels and bases `B l τ` of the fusion spaces. A state `(l, b)` gives a label `l f`
to every triangle `f` and a vector `b τ` of the basis `B l τ` to every tetrahedron `τ`; `f`
runs over the triangles and `σ` over the 4-simplices; `d` is the dimension of the object of
a label, the trace of its identity; `D` is the sum of `d(a)²` over the labels `a`; `n₀` and
`n₁` are the numbers of vertices and of edges; and `15j_σ(l, b)` is the symbol
`CraneYetter.IsInvariantValue.symbol` of `σ`, positive when the sign of `σ` in `oT` is `1`. -/
noncomputable def stateSum (θ : 𝟭 C ≅ 𝟭 C) {I : Type*} (S : I → C)
    {ι : (T.complex.toPreAbstractSimplicialComplex.OrdTriangle → I) →
      T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron → Type*}
    (B : ∀ l τ, Module.Basis (ι l τ) k (FusionSpace S l τ)) (oT : T.Orientation 4) : k :=
  (∑ᶠ a : I, ribbonScalarDim k θ (S a) ^ 2) ^
      ((T.numVertices : ℤ) - (Nat.card T.complex.toPreAbstractSimplicialComplex.OrdEdge : ℤ)) *
    ∑ᶠ s : (Σ l : T.complex.toPreAbstractSimplicialComplex.OrdTriangle → I,
        ∀ τ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron, ι l τ),
      (∏ᶠ f : T.complex.toPreAbstractSimplicialComplex.OrdTriangle,
        ribbonScalarDim k θ (S (s.1 f))) *
      ∏ᶠ σ : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex,
        symbol k θ S B s.1 s.2 σ
          (∃ t : T.Simplex 4, (∀ i, t.vertex i = σ.toFun i) ∧ oT.sign t = 1)

end IsInvariantValue

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

/-- The scalar `z` is the Crane–Yetter–Kauffman invariant `CY_C(M)` of the oriented manifold
`(M, o)` as computed from the triangulation `T`, with its vertices ordered by their
numbering, for the category `C` over `k` with the twist `θ`. That is: `C` with `θ` is a
ribbon fusion category, and for some simple objects `S a`, one in each isomorphism class,
with the scalars as endomorphisms, some bases `B l τ` of the fusion spaces of the
tetrahedra `τ` for the labellings `l` of the triangles, and some signs `ε(σ) = ±1` on the
4-simplices of `T` such that `∑ ε(σ) σ`, each 4-simplex in the increasing order of its
vertices, is a fundamental cycle of `(M, o)`,

`z = D^(n₀ - n₁) ∑_(l, b) ∏_f d(l f) ∏_σ 15j_σ(l, b)`,

the sum over the states (`CraneYetter.IsInvariantValue.stateSum`) of `T` with these signs,
in which the 4-simplices with `ε = 1` are those whose vertex order agrees with the
orientation. A state `(l, b)` labels the triangles `f` by simple objects and gives every
tetrahedron a vector of the basis of its fusion space; `d` is the dimension of a simple
object, `D = ∑_a d(a)²` must not be zero, `n₀` and `n₁` count the vertices and the edges,
and `15j_σ(l, b)` is the scalar of the closed network of the 4-simplex `σ` with the basis
vectors of the state on the tetrahedra whose vertex order gives the orientation induced by
`σ` and their dual vectors for the trace on the others, the network being mirrored when
`ε(σ) = -1`.

The relation is stated for one triangulation and holds for the value of the sum with any
admissible simple objects and bases. That these values agree, for all triangulations of a
manifold, is a theorem and not part of this definition. The fusion space of a tetrahedron
`a < b < c < d` is `Hom(abc ⊗ acd, abd ⊗ bcd)`, paired with `Hom(abd ⊗ bcd, abc ⊗ acd)` by
`tr (f ≫ g)`; the graph dual to the boundary of a 4-simplex is the network of the 15j symbol
of Crane, Kauffman and Yetter with one coupon for each tetrahedron, in which the strand
`123` crosses over the strand `034`. The defaults `0` of sums, scalars and dual vectors are
not reached.

See more: standard textbooks
Convention: a relation between a triangulation and a scalar (the independence of the choices is a theorem); any field, the simple objects having the scalars as endomorphisms; a `C¹` manifold with any triangulation, closed and of dimension 4 by the fundamental cycle; vertices ordered by their numbering. -/
def IsInvariantValue (θ : 𝟭 C ≅ 𝟭 C) (M : Type w') [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] (o : Manifold.Orientation I M) (T : TriangulationB M)
    (z : k) : Prop :=
  ∃ (S : SimpleClass C → C)
      (B : ∀ (l : T.complex.toPreAbstractSimplicialComplex.OrdTriangle → SimpleClass C)
        (τ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron),
        Module.Basis (Fin (Module.finrank k (IsInvariantValue.FusionSpace S l τ))) k
          (IsInvariantValue.FusionSpace S l τ))
      (oT : T.Orientation 4),
    IsPremodular k θ ∧
      (∀ a, ∃ _ : Simple (S a), SimpleClass.mk (S a) = a) ∧
      (∀ a, Module.finrank k (S a ⟶ S a) = 1) ∧
      (∑ᶠ a, ribbonScalarDim k θ (S a) ^ 2) ≠ 0 ∧
      Manifold.IsFundamentalCycle o oT.singularChain ∧
      z = IsInvariantValue.stateSum k θ S B oT

end CraneYetter
