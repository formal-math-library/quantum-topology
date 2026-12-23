import Canon.DefectTQFT.HQFT.TuraevViro
import Canon.TensorCat.GFusion
import Canon.Topology.EilenbergMacLane

/-!
# The state sum theory of a graded category

The state sum HQFT of a spherical fusion category graded by a group, on triangulations with labels
in the group: its spaces consist of functions on the colourings of triangulated surfaces, the images
of the state sums of cylinders, and the maps of cobordisms are state sums.  The labels come from the
map to the target by paths from the images of the vertices to the base point.

## Main definitions

* `DefectTQFT.CobordismTriangulation.gradedStateSum`: the state sum of a triangulated cobordism,
  relative to its two ends.
* `DefectTQFT.stateSpace`: the space of a triangulated surface.
* `DefectTQFT.IsStateSumTheory`: the theory is isomorphic to the state sum HQFT of a graded
  category.
-/

open CategoryTheory MonoidalCategory TensorCat HQFT
open scoped Manifold TensorProduct

universe u w w' v' v₁ u₁

noncomputable section

namespace DefectTQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] {n : G → ℕ}
  (S : ∀ a, Fin (n a) → {Y : C // IsSimpleObject k Y})

/-- The objects allowed on the edges: on the edge `i < j` with label `a` those of degree `a⁻¹`, the
degree of the edge run from `j` to `i`, as in `HQFT.gradedStateSum`. -/
def allowed (n : G → ℕ) {E : Type*} (α : E → G) (e : E) : Finset (Σ a, Fin (n a)) :=
  (Finset.univ : Finset (Fin (n (α e)⁻¹))).map ⟨Sigma.mk (α e)⁻¹, sigma_mk_injective⟩

/-- The colourings of a triangulated surface with labels `α`: on every edge an object of its degree
and on every triangle an index of a basis of its state space. -/
abbrev GradedColouring {M : Type u} [TopologicalSpace M] (T : TriangulationB M)
    (α : T.complex.toPreAbstractSimplicialComplex.OrdEdge → G) : Type w' :=
  Colouring k (fun j : Σ a, Fin (n a) => S j.1 j.2) T.complex.toPreAbstractSimplicialComplex
    (allowed n α)

open Classical in
/-- The state sum of a triangulated cobordism with paths `ε` from the images of its vertices to `x`,
where `α₀` and `α₁` are the labels of its bases; it is zero for other `α₀` and `α₁`.  The objects on
an edge have the inverse of its label as degree, the dimension is that of the neutral component and
the orientation that of Balsam and Kirillov. -/
def CobordismTriangulation.gradedStateSum (φ : FundamentalGroup.Concat X x ≃* G)
    {W : XCobordism.{u} X x 2} {T₀ : TriangulationB W.xBase₀.M} {T₁ : TriangulationB W.xBase₁.M}
    (F : CobordismTriangulation W T₀ T₁) (ε : ∀ v, Path (W.charMap (F.T.vertex v)) x)
    (α₀ : T₀.complex.toPreAbstractSimplicialComplex.OrdEdge → G)
    (α₁ : T₁.complex.toPreAbstractSimplicialComplex.OrdEdge → G) :
    Matrix (GradedColouring S T₁ α₁) (GradedColouring S T₀ α₀) k :=
  if h : edgeLabel (φ : _ →* G) F.T W.charMap ε ∘ F.isSubtriangulation₀.edge = α₀ ∧
      edgeLabel (φ : _ →* G) F.T W.charMap ε ∘ F.isSubtriangulation₁.edge = α₁ then
    h.1 ▸ h.2 ▸ F.labelledStateSum (φ : FundamentalGroup.Concat X x →* G) ε
      (fun j : Σ a, Fin (n a) => S j.1 j.2)
      fun a => (Finset.univ : Finset (Fin (n a))).map ⟨Sigma.mk a, sigma_mk_injective⟩
  else 0

/-- Along the map of indices `ι` the paths `δ'` to `x` extend the paths `δ`: they start at the
same points and are homotopic with fixed ends. -/
def PathsExtend {U V : Type*} (ι : U → V) {a : U → X} {b : V → X} (δ : ∀ u, Path (a u) x)
    (δ' : ∀ v, Path (b v) x) : Prop :=
  ∀ u, ∃ h : a u = b (ι u), ((δ' (ι u)).cast h rfl).Homotopic (δ u)

/-- The space of the state sum theory on the X-surface `M` with a triangulation `T` and paths `δ`
from the images of its vertices to `x`, a space of functions on the colourings: the image of the
state sum of a cylinder over `M`.  This image is the same for all `C¹` triangulations of cylinders
that extend `T` and `δ` at both ends; the definition is the sum of the images. -/
def stateSpace (φ : FundamentalGroup.Concat X x ≃* G) (M : XManifold.{u} X x 2)
    (T : TriangulationB M.M) (δ : ∀ v, Path (M.charMap (T.vertex v)) x) :
    Submodule k (GradedColouring S T (edgeLabel (φ : _ →* G) T M.charMap δ) → k) :=
  ⨆ (W : XCobordism.{u} X x 2) (Cy : M.Cylinder W)
    (F : CobordismTriangulation W (T.mapHomeomorph Cy.base₀.toDiffeomorph.toHomeomorph)
      (T.mapHomeomorph Cy.base₁.toDiffeomorph.toHomeomorph))
    (ε : ∀ v, Path (W.charMap (F.T.vertex v)) x) (_ : F.T.IsOfClass (𝓡∂ 3) 1)
    (_ : PathsExtend F.ι₀ δ ε) (_ : PathsExtend F.ι₁ δ ε),
    LinearMap.range (F.gradedStateSum S φ ε (edgeLabel (φ : _ →* G) T M.charMap δ)
      (edgeLabel (φ : _ →* G) T M.charMap δ)).mulVecLin

/-- The theory `H`, with target a `K(G, 1)`, is isomorphic to the **state sum HQFT** `|·|_C` of the
`G`-fusion category `C`, `dim C₁ ≠ 0`, computed with representatives `S a` of the simples of each
degree `a`.  The state sum theory lives on triangulations with a path to `x` from the image of every
vertex, along which the map is deformed; the edges then have labels in `G`.  Its spaces are the
`DefectTQFT.stateSpace` and the map of a cobordism is the state sum of any C¹ triangulation that
extends those of its bases.  An isomorphism consists of linear bijections `e` from the spaces of `H`
to these spaces, such that

* the map of a diffeomorphism carries colourings along;
* on a disjoint union a vector `y ⊗ z` gives the product of the functions of `y` and of `z`, and on
  the empty surface `e` is the identification with the ground field;
* the map of a cobordism is its state sum.

For two triangulations of a surface the bijections differ by the state sum of a cylinder.

A tetrahedron has the orientation of `W` and gives a vector in the spaces of its four faces,
oriented as its boundary, as in Balsam–Kirillov; so a closed `W` has its state sum invariant
`HQFT.IsGradedStateSum` as value.  In Barrett–Westbury's model the triangle `i < j < l` coloured
`a`, `b`, `c` on `jl`, `il`, `ij` carries `Hom(b, a ⊗ c)`, the space of the triangle oriented as
`i, l, j`: a tetrahedron is a negative one of the model if the order of its vertices is the
orientation of `W`.  Turaev and Virelizier orient the spheres round the vertices of a skeleton
inwards, so their sum is this one for `-W`; as the braiding of `DefectTQFT.IsGCentreConstruction` is
inverse to theirs as well, the comparison with the surgery theory of the `G`-centre stays theirs.
Over a trivial group the state sums are those of `DefectTQFT.IsTuraevViroTheory`.

See more: turaev-virelizier-3-dimensional-homotopy p.2
See more: turaev-virelizier-3-dimensional-homotopy p.3
See more: kirillov-balsam-turaev-viro-extended-tqft p.18
Convention: C¹ triangulations, not skeletons; Balsam–Kirillov's orientation, not Turaev–Virelizier's: positive in Barrett–Westbury = negative in W; exact maps, paths at vertices for homotopy; on `i < j` colours of degree `j` to `i`; boundary weights at incoming ends; independence of the projector is a theorem. -/
def IsStateSumTheory (γ : Grading G C) (φ : FundamentalGroup.Concat X x ≃* G)
    (H : HQFT.{u} X x 2 k) : Prop :=
  IsEilenbergMacLaneOneB G X ∧ γ.IsGFusion k ∧
  PivotalCategoryB.categoryDim k (fun i => (S 1 i : C)) ≠ 0 ∧
  (∀ a, γ.IsRepresentativeSimples k a fun i => (S a i : C)) ∧
  ∃ e : ∀ (M : XManifold.{u} X x 2) (T : TriangulationB M.M), T.IsOfClass (𝓡 2) 1 →
      ∀ δ : ∀ v, Path (M.charMap (T.vertex v)) x, H.space M ≃ₗ[k] stateSpace S φ M T δ,
    (∀ (M N : XManifold.{u} X x 2) (f : M.XHomeomorph N) (T : TriangulationB M.M)
      (T' : TriangulationB N.M) (h : T.IsOfClass (𝓡 2) 1) (h' : T'.IsOfClass (𝓡 2) 1)
      (δ : ∀ v, Path (M.charMap (T.vertex v)) x) (δ' : ∀ v, Path (N.charMap (T'.vertex v)) x) (i),
      IsSubtriangulation f.toDiffeomorph T T' i → PathsExtend i δ δ' →
      ∀ a c, Restricts i c a → ∀ y : H.space M,
        (e N T' h' δ' (H.act f y)).1 c = (e M T h δ y).1 a) ∧
    (∀ (M N L : XManifold.{u} X x 2) (D : M.DisjointUnion N L) (T : TriangulationB M.M)
      (T' : TriangulationB N.M) (U : TriangulationB L.M) (h : T.IsOfClass (𝓡 2) 1)
      (h' : T'.IsOfClass (𝓡 2) 1) (hU : U.IsOfClass (𝓡 2) 1)
      (δ : ∀ v, Path (M.charMap (T.vertex v)) x) (δ' : ∀ v, Path (N.charMap (T'.vertex v)) x)
      (ε : ∀ v, Path (L.charMap (U.vertex v)) x) (i j),
      IsSubtriangulation D.i T U i → IsSubtriangulation D.j T' U j →
      PathsExtend i δ ε → PathsExtend j δ' ε →
      ∀ a b c, Restricts i c a → Restricts j c b → ∀ (y : H.space M) (z : H.space N),
        (e L U hU ε ((H.tensorIso D).symm (y ⊗ₜ z))).1 c =
          (e M T h δ y).1 a * (e N T' h' δ' z).1 b) ∧
    (∀ (M : XManifold.{u} X x 2) (T : TriangulationB M.M) (h : T.IsOfClass (𝓡 2) 1)
      (δ : ∀ v, Path (M.charMap (T.vertex v)) x) (hM : IsEmpty M.M) (y : H.space M) (c),
      (e M T h δ y).1 c = H.unitIso M hM y) ∧
    ∀ (W : XCobordism.{u} X x 2) (T₀ : TriangulationB W.xBase₀.M)
      (T₁ : TriangulationB W.xBase₁.M) (h₀ : T₀.IsOfClass (𝓡 2) 1) (h₁ : T₁.IsOfClass (𝓡 2) 1)
      (δ₀ : ∀ v, Path (W.xBase₀.charMap (T₀.vertex v)) x)
      (δ₁ : ∀ v, Path (W.xBase₁.charMap (T₁.vertex v)) x)
      (F : CobordismTriangulation W T₀ T₁) (ε : ∀ v, Path (W.charMap (F.T.vertex v)) x),
      F.T.IsOfClass (𝓡∂ 3) 1 → PathsExtend F.ι₀ δ₀ ε → PathsExtend F.ι₁ δ₁ ε →
      ∀ y : H.space W.xBase₀,
        (e _ T₁ h₁ δ₁ (H.τ W y)).1 =
          (F.gradedStateSum S φ ε _ _).mulVec (e _ T₀ h₀ δ₀ y).1

end DefectTQFT

end
