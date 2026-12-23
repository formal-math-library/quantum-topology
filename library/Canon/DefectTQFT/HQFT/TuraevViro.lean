import Canon.AlgebraicTopology.HQFT.Basic
import Canon.AlgebraicTopology.HQFT.GradedStateSum
import Canon.DefectTQFT.FusionStateSum
import Canon.EulerStructure.Canonical
import Canon.Lemmas.Triangulation.FundamentalClassMap
import Canon.Lemmas.Triangulation.SignedChain
import Canon.TensorCat.SemisimpleSpherical

/-!
# The Turaev–Viro theory of a spherical fusion category

The theory of Turaev–Viro and Barrett–Westbury gives a triangulated surface the image of the
state sum of a triangulated cylinder over it, inside the space of its colourings, and a
triangulated cobordism the state sum relative to its ends.  A theory is this one when its spaces
sit in the spaces of colourings in that way, compatibly with all its structure.

## Main definitions

* `DefectTQFT.CobordismTriangulation`: a triangulation of a cobordism that extends given ones of
  its two ends.
* `DefectTQFT.CobordismTriangulation.labelledStateSum`: the state sum of a triangulated cobordism
  with labels in a group, for a spherical fusion category graded by it.
* `DefectTQFT.IsTuraevViroTheory`: the theory is the Turaev–Viro theory of a category.
-/

open CategoryTheory MonoidalCategory TensorCat HQFT
open FurtherTheory (IsGradedColours)
open scoped Manifold TensorProduct

universe u w w' v' v₁ u₁

noncomputable section

namespace DefectTQFT

variable {X : Type v'} [TopologicalSpace X] {x : X}

/-- The triangulation `T₀` of `Y` is a subcomplex of the triangulation `T` of `Z` by the map of
vertices `ι`, along the map `f`: `ι` is injective and keeps the order on every edge, simplices go
to simplices, and the point of `Z` with the coordinates of a point `y` of `Y` is `f y`. -/
def IsSubtriangulation {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z] (f : Y → Z)
    (T₀ : TriangulationB Y) (T : TriangulationB Z)
    (ι : Fin T₀.numVertices → Fin T.numVertices) : Prop :=
  Function.Injective ι ∧ (∀ a b, a < b → {a, b} ∈ T₀.faces → ι a < ι b) ∧
    (∀ s ∈ T₀.faces, s.image ι ∈ T.faces) ∧
    ∀ (y : T₀.complex.stdRealization) (y' : T.complex.stdRealization),
      (∀ a, (y' : Fin T.numVertices → ℝ) (ι a) = (y : Fin T₀.numVertices → ℝ) a) →
        T.toHomeomorph y' = f (T₀.toHomeomorph y)

namespace IsSubtriangulation

variable {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z] {f : Y → Z}
  {T₀ : TriangulationB Y} {T : TriangulationB Z} {ι : Fin T₀.numVertices → Fin T.numVertices}
  (h : IsSubtriangulation f T₀ T ι)

include h

theorem injective : Function.Injective ι :=
  h.1

theorem lt : ∀ a b, a < b → {a, b} ∈ T₀.faces → ι a < ι b :=
  h.2.1

theorem mem : ∀ s ∈ T₀.faces, s.image ι ∈ T.faces :=
  h.2.2.1

theorem apply : ∀ (y : T₀.complex.stdRealization) (y' : T.complex.stdRealization),
    (∀ a, (y' : Fin T.numVertices → ℝ) (ι a) = (y : Fin T₀.numVertices → ℝ) a) →
      T.toHomeomorph y' = f (T₀.toHomeomorph y) :=
  h.2.2.2

/-- The edge of the triangulation that an edge of the subcomplex is. -/
def edge (e : T₀.complex.toPreAbstractSimplicialComplex.OrdEdge) :
    T.complex.toPreAbstractSimplicialComplex.OrdEdge :=
  ⟨(ι e.1.1, ι e.1.2), h.lt _ _ e.2.1 e.2.2, by
    simpa [Finset.image_insert, Finset.image_singleton] using h.mem _ e.2.2⟩

end IsSubtriangulation

/-- A triangulation of the cobordism `W` that extends the triangulations `T₀` of its incoming and
`T₁` of its outgoing base: a triangulation of the space, with the signs of the tetrahedra given by
the orientation, in which the two bases are subcomplexes with the given triangulations.  Where the
smooth structure matters, a theory asks besides that it be of class `C¹`.  Its state sum is the one
on the dual skeleton: `DefectTQFT.CobordismTriangulation.labelledStateSum_eq_skeletonSum`.  It is
the matrix of Balsam and Kirillov's operator for every polytope decomposition that their moves
inside the cobordism make of the triangulation:
`DefectTQFT.CobordismTriangulation.exists_isOperator_iff_toMatrix_eq`.

See more: kirillov-balsam-turaev-viro-extended-tqft p.18
Convention: polytope decompositions are triangulations, with numbered vertices whose order on each edge of a base is that of the base; any topological triangulation is allowed here. -/
structure CobordismTriangulation (W : XCobordism.{u} X x 2) (T₀ : TriangulationB W.xBase₀.M)
    (T₁ : TriangulationB W.xBase₁.M) where
  /-- The triangulation. -/
  T : TriangulationB W.W
  /-- The signs of the tetrahedra. -/
  sign : T.Simplex 3 → ℤˣ
  isFundamentalCycle :
    Manifold.IsFundamentalCycle W.orientation.toOrientation (T.signedChain sign)
  /-- The vertices of the incoming base. -/
  ι₀ : Fin T₀.numVertices → Fin T.numVertices
  /-- The vertices of the outgoing base. -/
  ι₁ : Fin T₁.numVertices → Fin T.numVertices
  isSubtriangulation₀ : IsSubtriangulation W.incl₀ T₀ T ι₀
  isSubtriangulation₁ : IsSubtriangulation W.incl₁ T₁ T ι₁

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C]

/-- The label in the group `G` of the edge `i < j` of a triangulated space `M` with a map `g` to
`X`, for a homomorphism `φ` from the fundamental group of `X` to `G` and paths `δ` from the images
of the vertices to the base point: the value of `φ` on the loop back along `δ i`, along the image of
the edge from `i` to `j`, then along `δ j`. -/
def edgeLabel {G : Type w'} [Group G] (φ : FundamentalGroup.Concat X x →* G) {M : Type u}
    [TopologicalSpace M] (T : TriangulationB M) (g : C(M, X)) (δ : ∀ v, Path (g (T.vertex v)) x)
    (e : T.complex.toPreAbstractSimplicialComplex.OrdEdge) : G :=
  φ (FundamentalGroup.Concat.mk (((δ e.1.1).symm.trans
    ((T.edgePath (v := e.1.1) (w := e.1.2) e.2.2).map g.continuous)).trans (δ e.1.2)))

open Classical in
/-- The **state sum** of the triangulated cobordism `F`, with its map to `X`, for a `G`-graded
spherical fusion category with simple objects `S j`, `j ∈ I g`, of degree `g`.  It is the state sum
on the dual skeleton (`DefectTQFT.CobordismTriangulation.labelledStateSum_eq_skeletonSum`).  In
other bases of the state spaces it is multiplied at each end by an invertible matrix that depends on
this end only (`DefectTQFT.CobordismTriangulation.stateSumIn_eq_mul_labelledStateSum`).  Along the
paths `δ` the vertices go to the base point and the edges to loops, whose values under `φ` are their
labels; a colouring gives an edge an object of the inverse degree.  The entry at `(c₁, c₀)` is the
sum, over the colourings of `F` that are `c₀` and `c₁` on the bases, of the product of the
`6j`-symbols of the tetrahedra and of the dimensions of the objects off the outgoing base, divided
by the dimension of the component of degree one for each vertex off it.  Barrett and Westbury orient
the triangle `i < j < l` as `i, l, j`, which exchanges the signs of the tetrahedra.

Convention: skeleton dual to a triangulation, `Ω = ∅`; matrix in bases; Balsam–Kirillov's orientation (faces as the boundary of their tetrahedron), not Turaev–Virelizier's; weights only off the outgoing base; any `φ`; zero unless `C` is semisimple and `S`, `I` represent it; `0⁻¹ = 0` if `dim C₁ = 0`. In full: Turaev–Virelizier have the vertex spheres oriented inwards (p.38), here they are oriented outwards, as in Balsam–Kirillov (the source's `-W`).

See more: kirillov-balsam-turaev-viro-extended-tqft p.17
See more: turaev-virelizier-3-dimensional-homotopy p.35
See more: turaev-virelizier-3-dimensional-homotopy p.40 ; crs-orbifolds-reshetikhin-turaev p.68 -/
def CobordismTriangulation.labelledStateSum {W : XCobordism.{u} X x 2}
    {T₀ : TriangulationB W.xBase₀.M} {T₁ : TriangulationB W.xBase₁.M}
    (F : CobordismTriangulation W T₀ T₁) {G : Type w'} [Group G]
    (φ : FundamentalGroup.Concat X x →* G) (δ : ∀ v, Path (W.charMap (F.T.vertex v)) x)
    {J : Type*} (S : J → {Y : C // IsSimpleObject k Y}) (I : G → Finset J) :
    Matrix
      (Colouring k S T₁.complex.toPreAbstractSimplicialComplex fun e =>
        I (edgeLabel φ F.T W.charMap δ (F.isSubtriangulation₁.edge e))⁻¹)
      (Colouring k S T₀.complex.toPreAbstractSimplicialComplex fun e =>
        I (edgeLabel φ F.T W.charMap δ (F.isSubtriangulation₀.edge e))⁻¹) k :=
  fun c₁ c₀ =>
    if IsGradedColours k S I then
      (colourDim k S (I 1))⁻¹ ^
          (Fintype.card (Fin F.T.numVertices) - Fintype.card (Fin T₁.numVertices)) *
        ∑ c : Colouring k S F.T.complex.toPreAbstractSimplicialComplex
            fun e => I (edgeLabel φ F.T W.charMap δ e)⁻¹,
          if Restricts F.ι₀ c c₀ ∧ Restricts F.ι₁ c c₁ then
            (∏ᶠ σ : F.T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron,
              (StateSum.categoryModel k C).tetrahedronWeight
                (fun a b d => Module.finBasis k ((StateSum.categoryModel k C).H a b d))
                (F.T.signedOrderings fun t => -F.sign t) (fun e => S (c.1 e).1) c.2 σ) *
              ∏ᶠ e : F.T.complex.toPreAbstractSimplicialComplex.OrdEdge,
                if ∃ e₁ : T₁.complex.toPreAbstractSimplicialComplex.OrdEdge,
                    e.1 = (F.ι₁ e₁.1.1, F.ι₁ e₁.1.2) then 1
                else StateSum.sphericalTrace k (S (c.1 e).1 : C) (𝟙 _)
          else 0
    else 0

variable {n : ℕ} (S : Fin n → {Y : C // IsSimpleObject k Y})

/-- The colourings of a triangulated surface by the objects of the family `S`: one of them on
every edge and, on every triangle, an index of a basis of its state space. -/
abbrev SurfaceColouring {M : Type u} [TopologicalSpace M] (T : TriangulationB M) : Type :=
  Colouring k S T.complex.toPreAbstractSimplicialComplex fun _ => (Finset.univ : Finset (Fin n))

/-- The state sum of a triangulated cobordism for a category without a grading: that of the
cobordism over a point, for the trivial group. -/
def CobordismTriangulation.stateSum {W : XCobordism.{u} X x 2} {T₀ : TriangulationB W.xBase₀.M}
    {T₁ : TriangulationB W.xBase₁.M} (F : CobordismTriangulation W T₀ T₁) :
    Matrix (SurfaceColouring S T₁) (SurfaceColouring S T₀) k :=
  let F' : CobordismTriangulation (W.map (ContinuousMap.const X PUnit.unit.{1}) rfl) T₀ T₁ :=
    { F with }
  F'.labelledStateSum (1 : _ →* Unit) (fun _ => .refl _) S fun _ => Finset.univ

/-- The theory `H` is the **Turaev–Viro (Barrett–Westbury) theory** of the category, a finite
semisimple spherical category of non-zero dimension, computed with the family `S`, one simple
object of each isomorphism class.

A triangulated surface has the space of functions on its colourings, and a triangulated cobordism
a linear map between these spaces, its state sum.  So `H` is this theory if for every surface `M`
and every triangulation of it the space of `M` is embedded in these functions, such that

* the image is that of the state sum of every triangulated cylinder;
* the map of a cobordism is the state sum of every triangulation of it;
* the action of a diffeomorphism carries the colourings along;
* on a disjoint union it is the tensor product and on the empty surface the identification with
  the ground field.

If the category has direct sums and its unit is in the family, there is exactly one such theory up
to isomorphism (`DefectTQFT.exists_range_stateSum_isTuraevViroTheory`).  The state sums are the
matrices of Balsam and Kirillov's operators, with their half weights, for all polytope
decompositions that their moves inside the cobordism make of the triangulation
(`DefectTQFT.CobordismTriangulation.exists_isOperator_iff_toMatrix_eq`).

See more: kirillov-balsam-turaev-viro-extended-tqft p.18
See more: kirillov-balsam-turaev-viro-extended-tqft p.17
Convention: PL manifolds and polytope decompositions are smooth ones and C¹ triangulations; `H` may have any target, ignored; faces of a tetrahedron are oriented as its boundary, as on p.16; the half weights of the boundary are moved to the incoming end. -/
def IsTuraevViroTheory (H : HQFT.{u} X x 2 k) : Prop :=
  IsFiniteSemisimpleSpherical k C ∧ PivotalCategoryB.categoryDim k (fun i => (S i : C)) ≠ 0 ∧
  (∀ Y : C, IsSimpleObject k Y → ∃! i, Nonempty (Y ≅ (S i : C))) ∧
  ∃ emb : ∀ (M : XManifold.{u} X x 2) (T : TriangulationB M.M), T.IsOfClass (𝓡 2) 1 →
      (H.space M →ₗ[k] (SurfaceColouring S T → k)),
    (∀ M T hT, Function.Injective (emb M T hT)) ∧
    (∀ (M : XManifold.{u} X x 2) (T : TriangulationB M.M) (hT : T.IsOfClass (𝓡 2) 1)
      (W : XCobordism.{u} X x 2) (Cy : M.Cylinder W)
      (F : CobordismTriangulation W (T.mapHomeomorph Cy.base₀.toDiffeomorph.toHomeomorph)
        (T.mapHomeomorph Cy.base₁.toDiffeomorph.toHomeomorph)), F.T.IsOfClass (𝓡∂ 3) 1 →
      LinearMap.range (emb M T hT) =
        LinearMap.range (Matrix.mulVecLin (F.stateSum S :
          Matrix (SurfaceColouring S T) (SurfaceColouring S T) k))) ∧
    (∀ (W : XCobordism.{u} X x 2) (T₀ : TriangulationB W.xBase₀.M)
      (T₁ : TriangulationB W.xBase₁.M) (h₀ : T₀.IsOfClass (𝓡 2) 1) (h₁ : T₁.IsOfClass (𝓡 2) 1)
      (F : CobordismTriangulation W T₀ T₁), F.T.IsOfClass (𝓡∂ 3) 1 → ∀ y : H.space W.xBase₀,
      emb _ T₁ h₁ (H.τ W y) = (F.stateSum S).mulVec (emb _ T₀ h₀ y)) ∧
    (∀ (M N : XManifold.{u} X x 2) (f : M.XHomeomorph N) (T : TriangulationB M.M)
      (h : T.IsOfClass (𝓡 2) 1)
      (h' : (T.mapHomeomorph f.toDiffeomorph.toHomeomorph).IsOfClass (𝓡 2) 1) (y : H.space M),
      emb N _ h' (H.act f y) = emb M T h y) ∧
    (∀ (M N L : XManifold.{u} X x 2) (D : M.DisjointUnion N L) (T : TriangulationB M.M)
      (T' : TriangulationB N.M) (U : TriangulationB L.M) (h : T.IsOfClass (𝓡 2) 1)
      (h' : T'.IsOfClass (𝓡 2) 1) (hU : U.IsOfClass (𝓡 2) 1) (i : Fin T.numVertices → _)
      (j : Fin T'.numVertices → _),
      IsSubtriangulation D.i T U i → IsSubtriangulation D.j T' U j →
      ∀ (a : SurfaceColouring S T) (b : SurfaceColouring S T') (c : SurfaceColouring S U),
        Restricts i c a → Restricts j c b → ∀ (y : H.space M) (z : H.space N),
          emb L U hU ((H.tensorIso D).symm (y ⊗ₜ z)) c = emb M T h y a * emb N T' h' z b) ∧
    ∀ (M : XManifold.{u} X x 2) (T : TriangulationB M.M) (hT : T.IsOfClass (𝓡 2) 1)
      (hM : IsEmpty M.M) (y : H.space M) (c : SurfaceColouring S T),
      emb M T hT y c = H.unitIso M hM y

end DefectTQFT

end
