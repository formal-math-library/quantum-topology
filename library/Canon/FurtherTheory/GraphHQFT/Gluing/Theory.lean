/-
Graph HQFTs.
-/
import Canon.FurtherTheory.GraphHQFT.Gluing
import Canon.FurtherTheory.GraphHQFT.Gluing.Closed
import Canon.FurtherTheory.GraphHQFT.Gluing.Cylinder
import Canon.FurtherTheory.GraphHQFT.Gluing.IsoOnto
import Canon.FurtherTheory.GraphHQFT.Gluing.SameMorphism
import Canon.Topology.EilenbergMacLane.Pointed

/-!
# Graph HQFTs

A graph HQFT is a homotopy quantum field theory for surfaces with coloured marked points and
cobordisms that contain coloured `G`-graphs.

## Main definitions

* `FurtherTheory.GraphHQFT`: graph HQFTs over a crossed category.
* `FurtherTheory.GraphHQFT.value`: the number of a coloured graph in a closed manifold.
* `FurtherTheory.GraphHQFT.IsNondegenerate`: non-degenerate graph HQFTs.
* `FurtherTheory.GraphHQFT.Iso`: isomorphisms of graph HQFTs.
* `FurtherTheory.GraphHQFT.Extends`: graph extensions of an HQFT.
-/

open Set CategoryTheory MonoidalCategory TensorCat HQFT
open scoped Manifold ContDiff TensorProduct

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C]

/-- A **graph HQFT** over the crossed category `S` with target the `K(G, 1)` space `(X, x)`: a
symmetric monoidal functor from the category of coloured `G`-surfaces and coloured `G`-cobordisms to
vector spaces.

It has a vector space for every coloured surface and a linear map for every coloured cobordism.
Cobordisms that represent the same morphism give the same map, a cylinder gives the identity and a
composite cobordism the composite map.  The space of a disjoint union is identified with the tensor
product, and that of an empty surface with the field.  These identifications are compatible with
cobordisms, with the symmetry, with the associativity and with the unit of disjoint unions and
tensor products.

See more: turaev-virelizier-3-dimensional-homotopy p.25
See more: turaev-virelizier-3-dimensional-homotopy p.24
Convention: over a field; the crossed category is braided, which is not used; cobordisms in place of morphisms; composites and disjoint unions are all cobordisms and surfaces with the structure of one, as for `HQFT`. -/
structure _root_.FurtherTheory.GraphHQFT (S : BraidedGCrossed k G C)
    (T : PointedEilenbergMacLaneOne G X x) where
  /-- The space of a coloured surface. -/
  space : ColouredSurface S T.fundamentalGroupEquiv → ModuleCat.{w} k
  /-- The linear map of a coloured cobordism. -/
  map {M N : ColouredSurface S T.fundamentalGroupEquiv} :
    ColouredCobordism M N → (space M →ₗ[k] space N)
  map_same {M N : ColouredSurface S T.fundamentalGroupEquiv} {P Q : ColouredCobordism M N} :
    P.SameMorphism Q → map P = map Q
  map_cylinder {M : ColouredSurface S T.fundamentalGroupEquiv} {W : ColouredCobordism M M} :
    W.Cylinder → map W = .id
  map_composite {L M N : ColouredSurface S T.fundamentalGroupEquiv} {P : ColouredCobordism L M}
    {R : ColouredCobordism M N} {Q : ColouredCobordism L N} :
    P.Composite R Q → map Q = map R ∘ₗ map P
  /-- The identification of the space of a disjoint union with the tensor product. -/
  unionIso {M N L : ColouredSurface S T.fundamentalGroupEquiv} :
    M.DisjointUnion N L → (space L ≃ₗ[k] space M ⊗[k] space N)
  map_union {L L' L'' M M' M'' : ColouredSurface S T.fundamentalGroupEquiv}
    {D₀ : L.DisjointUnion L' L''} {D₁ : M.DisjointUnion M' M''} {P : ColouredCobordism L M}
    {P' : ColouredCobordism L' M'} {Q : ColouredCobordism L'' M''} :
    ColouredCobordism.DisjointUnion D₀ D₁ P P' Q →
      (unionIso D₁).toLinearMap ∘ₗ map Q =
        TensorProduct.map (map P) (map P') ∘ₗ (unionIso D₀).toLinearMap
  unionIso_symm {M N L : ColouredSurface S T.fundamentalGroupEquiv} (D : M.DisjointUnion N L) :
    unionIso D.symm = unionIso D ≪≫ₗ TensorProduct.comm k (space M) (space N)
  unionIso_assoc {L M N LM MN LMN : ColouredSurface S T.fundamentalGroupEquiv}
    (D₁ : L.DisjointUnion M LM) (D₂ : LM.DisjointUnion N LMN) (E₁ : M.DisjointUnion N MN)
    (E₂ : L.DisjointUnion MN LMN) (hL hM hN) :
    D₁.i.trans D₂.i hL = E₂.i → D₁.j.trans D₂.i hM = E₁.i.trans E₂.j rfl →
      D₂.j = E₁.j.trans E₂.j hN →
      unionIso D₂ ≪≫ₗ TensorProduct.congr (unionIso D₁) (.refl k (space N)) ≪≫ₗ
          TensorProduct.assoc k (space L) (space M) (space N) =
        unionIso E₂ ≪≫ₗ TensorProduct.congr (.refl k (space L)) (unionIso E₁)
  /-- The identification of the space of an empty surface with the field. -/
  unitIso (M : ColouredSurface S T.fundamentalGroupEquiv) : IsEmpty M.M → (space M ≃ₗ[k] k)
  unionIso_unit {M N : ColouredSurface S T.fundamentalGroupEquiv} (D : M.DisjointUnion N M)
    (hN : IsEmpty N.M) (hM) : D.i = .refl M hM →
      unionIso D ≪≫ₗ TensorProduct.congr (.refl k (space M)) (unitIso N hN) ≪≫ₗ
        TensorProduct.rid k (space M) = .refl k (space M)

variable {S : BraidedGCrossed k G C} {T : PointedEilenbergMacLaneOne G X x}

/-- The number `Z(M, Ω)` that a graph HQFT `Z` gives for a coloured graph `P` in a closed manifold:
the map of `P`, as a cobordism from the empty surface to itself, is the multiplication by it.

See more: turaev-virelizier-3-dimensional-homotopy p.25 -/
def value (Z : FurtherTheory.GraphHQFT S T) (P : ColouredXGraph S T.fundamentalGroupEquiv)
    (h : (𝓡∂ (2 + 1)).boundary P.space.W = ∅) : k :=
  Z.unitIso (.empty S _) inferInstance
    (Z.map (P.toCobordism h) ((Z.unitIso (.empty S _) inferInstance).symm 1))

/-- A graph HQFT `Z` is **non-degenerate** if the space of every coloured surface `M` is spanned by
the images of the maps of all coloured cobordisms from the empty surface to `M`.

See more: turaev-virelizier-3-dimensional-homotopy p.26 -/
def IsNondegenerate (Z : FurtherTheory.GraphHQFT S T) : Prop :=
  ∀ M, ⨆ W : ColouredCobordism (.empty S _) M, LinearMap.range (Z.map W) = ⊤

/-- An **isomorphism** of graph HQFTs: a linear isomorphism of the spaces of every coloured surface,
compatible with the maps of the coloured cobordisms, with disjoint unions and with the empty
surface.

See more: turaev-virelizier-3-dimensional-homotopy p.26 -/
structure Iso (Z Z' : FurtherTheory.GraphHQFT S T) where
  /-- The isomorphism of the spaces of a coloured surface. -/
  app (M) : Z.space M ≃ₗ[k] Z'.space M
  app_map {M N} (W : ColouredCobordism M N) :
    (app N).toLinearMap ∘ₗ Z.map W = Z'.map W ∘ₗ (app M).toLinearMap
  app_tensor {M N L : ColouredSurface S T.fundamentalGroupEquiv} (D : M.DisjointUnion N L) :
    app L ≪≫ₗ Z'.unionIso D = Z.unionIso D ≪≫ₗ TensorProduct.congr (app M) (app N)
  app_unit (M) (h : IsEmpty M.M) : app M ≪≫ₗ Z'.unitIso M h = Z.unitIso M h

/-- The graph HQFT `Z` is a **graph extension** of the HQFT `H`: on surfaces without marked points
and cobordisms without graph it is `H`, as a symmetric monoidal functor.

See more: turaev-virelizier-3-dimensional-homotopy p.26
Convention: an `HQFT` acts by X-homeomorphisms, which identify surfaces with the ends of cobordisms. -/
def Extends (Z : FurtherTheory.GraphHQFT S T) (H : HQFT.{0} X x 2 k) : Prop :=
  ∃ h : ∀ M, Z.space (.ofXManifold S _ M) = H.space M,
    let e M := (eqToIso (h M)).toLinearEquiv
    (∀ (W : XCobordism.{0} X x 2) {M N : XManifold.{0} X x 2} (f : M.XHomeomorph W.xBase₀)
      (g : N.XHomeomorph W.xBase₁) (y : Z.space (.ofXManifold S _ M)),
      H.act g (e N (Z.map (.ofXCobordism S _ W f g) y)) = H.τ W (H.act f (e M y))) ∧
    (∀ {M N L : XManifold.{0} X x 2} (D : M.DisjointUnion N L),
      Z.unionIso (.ofXManifold D) ≪≫ₗ TensorProduct.congr (e M) (e N) = e L ≪≫ₗ H.tensorIso D) ∧
    ∀ M hM, Z.unitIso (.ofXManifold S _ M) hM = e M ≪≫ₗ H.unitIso M hM

end FurtherTheory.GraphHQFT
