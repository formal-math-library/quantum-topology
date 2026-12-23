/-
Homotopy quantum field theories with gluing anomaly on extended X-surfaces.
-/
import Canon.AlgebraicTopology.HQFT.Basic
import Canon.AlgebraicTopology.HQFT.GradedStateSum
import Canon.Bordism.Extended

/-!
# Homotopy quantum field theories with gluing anomaly

A surgery construction gives a 3-dimensional homotopy quantum field theory only on manifolds with
extension data: Lagrangian subspaces for surfaces and integer weights for cobordisms, the weight
of a composite being corrected by a Maslov index.

## Main definitions

* `DefectTQFT.ExtendedXSurface`: X-surfaces with a Lagrangian subspace.
* `DefectTQFT.WeightedXCobordism`: X-cobordisms with Lagrangian subspaces of their bases and a
  weight; `DefectTQFT.WeightedXCobordism.IsGluing`, their composition.
* `DefectTQFT.ExtendedHQFT`: 3-dimensional HQFTs with gluing anomaly.
* `DefectTQFT.ExtendedHQFT.ofHQFT`: an HQFT, with the extension data forgotten.
* `DefectTQFT.ExtendedHQFT.value`: the value on a closed manifold.
* `DefectTQFT.ExtendedHQFT.IsIsomorphic`: isomorphic theories.
-/

open scoped Manifold ContDiff TensorProduct
open Set AlgebraicTopology HQFT

universe v w

noncomputable section

namespace DefectTQFT

variable {X : Type v} [TopologicalSpace X] {x : X}

/-- The closed oriented surface under an X-surface, forgetting the base points and the map. -/
def toClosedSurface (M : XManifold.{0} X x 2) : BordismB.ClosedOrientedManifold 2 where
  carrier := M.M
  orientation := M.orientation.toOrientation

variable (X x) in
/-- An **extended X-surface**: a pointed closed oriented surface with a map to `X` that sends
the base points to `x`, together with a Lagrangian subspace of its first real cohomology for the
intersection form.

See more: turaev-virelizier-3-dimensional-homotopy p.3
See more: schommer-pries-invertible-tft p.61
See more: ohtsuki-problems-invariants p.124
Convention: the Lagrangian subspace is in the first real cohomology, Poincaré dual to homology, as in `BordismB.ExtendedSurface`; any pointed space `(X, x)` is a target, `K(G, 1)` being asked where used; manifolds are smooth and small (`Type`). -/
structure ExtendedXSurface where
  /-- The X-surface. -/
  toXManifold : XManifold.{0} X x 2
  /-- The Lagrangian subspace. -/
  lagrangian : Submodule ℝ (singularCohomologyB ℝ toXManifold.M ℝ 1)
  /-- It is Lagrangian for the intersection form. -/
  isLagrangian : (toClosedSurface toXManifold).IsLagrangianB lagrangian

namespace ExtendedXSurface

/-- An X-homeomorphism of extended X-surfaces that carries the one Lagrangian subspace onto the
other.

See more: schommer-pries-invertible-tft p.61
See more: turaev-virelizier-3-dimensional-homotopy p.3
See more: turaev-hqft-dimension-2-group-algebras p.3
Convention: smooth diffeomorphisms of the surfaces over `X` that keep base points, as for `HQFT`. -/
structure Iso (M N : ExtendedXSurface X x) where
  /-- The X-homeomorphism. -/
  toXHomeomorph : M.toXManifold.XHomeomorph N.toXManifold
  /-- It respects the Lagrangian subspaces. -/
  map_lagrangian : N.lagrangian.map (singularCohomologyB.map ℝ ℝ 1
    ⟨toXHomeomorph.toDiffeomorph, toXHomeomorph.toDiffeomorph.continuous⟩) = M.lagrangian

/-- The extended X-surface `L` is the disjoint union of `M` and `N`: it is their disjoint union
as an X-surface, and its Lagrangian subspace is the direct sum of theirs, the classes whose
restrictions to the two pieces lie in the two subspaces.

See more: schommer-pries-invertible-tft p.61
See more: turaev-virelizier-3-dimensional-homotopy p.3
Convention: the monoidal product of the two, as a relation; the direct sum is written with restrictions. -/
structure DisjointUnion (M N L : ExtendedXSurface X x) where
  /-- The underlying disjoint union of X-surfaces. -/
  toDisjointUnion : M.toXManifold.DisjointUnion N.toXManifold L.toXManifold
  /-- The Lagrangian subspace is the direct sum. -/
  lagrangian_eq : L.lagrangian =
    M.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1
        ⟨toDisjointUnion.i, toDisjointUnion.isLocalDiffeomorph_i.contMDiff.continuous⟩) ⊓
      N.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1
        ⟨toDisjointUnion.j, toDisjointUnion.isLocalDiffeomorph_j.contMDiff.continuous⟩)

end ExtendedXSurface

variable (X x) in
/-- A **weighted X-cobordism** between extended X-surfaces: a compact oriented 3-manifold with a
map to `X`, Lagrangian subspaces of the first real cohomology of its two bases, and an integer, its
weight.

See more: schommer-pries-invertible-tft p.61
See more: turaev-virelizier-3-dimensional-homotopy p.3
See more: ohtsuki-problems-invariants p.124
Convention: the Lagrangian subspaces of the bases, carried in the source by the two surfaces, are recorded with the cobordism, whose bases are parametrised submanifolds; smooth and small manifolds. -/
structure WeightedXCobordism where
  /-- The X-cobordism. -/
  toXCobordism : XCobordism.{0} X x 2
  /-- The Lagrangian subspace of the incoming base. -/
  lagrangian₀ : Submodule ℝ (singularCohomologyB ℝ toXCobordism.xBase₀.M ℝ 1)
  /-- It is Lagrangian. -/
  isLagrangian₀ : (toClosedSurface toXCobordism.xBase₀).IsLagrangianB lagrangian₀
  /-- The Lagrangian subspace of the outgoing base. -/
  lagrangian₁ : Submodule ℝ (singularCohomologyB ℝ toXCobordism.xBase₁.M ℝ 1)
  /-- It is Lagrangian. -/
  isLagrangian₁ : (toClosedSurface toXCobordism.xBase₁).IsLagrangianB lagrangian₁
  /-- The weight. -/
  weight : ℤ

namespace WeightedXCobordism

/-- The incoming extended X-surface of a weighted X-cobordism. -/
def base₀ (W : WeightedXCobordism X x) : ExtendedXSurface X x :=
  ⟨W.toXCobordism.xBase₀, W.lagrangian₀, W.isLagrangian₀⟩

/-- The outgoing extended X-surface of a weighted X-cobordism. -/
def base₁ (W : WeightedXCobordism X x) : ExtendedXSurface X x :=
  ⟨W.toXCobordism.xBase₁, W.lagrangian₁, W.isLagrangian₁⟩

/-- The subspace of the incoming base carried through the cobordism to the outgoing base: the
restrictions to the outgoing base of the classes of the cobordism that restrict into it. -/
def pushLagrangian (W : WeightedXCobordism X x) :
    Submodule ℝ (singularCohomologyB ℝ W.toXCobordism.xBase₁.M ℝ 1) :=
  (W.lagrangian₀.comap (singularCohomologyB.map ℝ ℝ 1
      (⟨W.toXCobordism.incl₀, W.toXCobordism.isClosedEmbedding₀.continuous⟩ :
        C(W.toXCobordism.xBase₀.M, W.toXCobordism.W)))).map
    (singularCohomologyB.map ℝ ℝ 1
      (⟨W.toXCobordism.incl₁, W.toXCobordism.isClosedEmbedding₁.continuous⟩ :
        C(W.toXCobordism.xBase₁.M, W.toXCobordism.W)))

/-- The subspace of the outgoing base carried back through the cobordism to the incoming base. -/
def pullLagrangian (W : WeightedXCobordism X x) :
    Submodule ℝ (singularCohomologyB ℝ W.toXCobordism.xBase₀.M ℝ 1) :=
  (W.lagrangian₁.comap (singularCohomologyB.map ℝ ℝ 1
      (⟨W.toXCobordism.incl₁, W.toXCobordism.isClosedEmbedding₁.continuous⟩ :
        C(W.toXCobordism.xBase₁.M, W.toXCobordism.W)))).map
    (singularCohomologyB.map ℝ ℝ 1
      (⟨W.toXCobordism.incl₀, W.toXCobordism.isClosedEmbedding₀.continuous⟩ :
        C(W.toXCobordism.xBase₀.M, W.toXCobordism.W)))

/-- The weighted X-cobordism `W` is the composite of `W₀` and `W₁` along `f`, glued by the data
`g`: the maps `f`, `g.base₀` and `g.base₁` respect the Lagrangian subspaces and the weight of `W`
is `n₀ + n₁ - μ(L₋, L, L₊)`, where `L` is the Lagrangian subspace of the common surface, `L₋`
the incoming subspace of `W₀` carried through `W₀` and `L₊` the outgoing subspace of `W₁` carried
back through `W₁`, and `μ` is the Maslov index for the intersection form of the common surface.

See more: schommer-pries-invertible-tft p.61
See more: bcgp-non-semisimple-tqft p.12
Convention: composition as a relation; the correction is minus the Maslov index of the three subspaces in this order, as for `BordismB.ExtendedBordismB.IsGluing`, in Poincaré dual cohomology classes. -/
def IsGluing (W₀ W₁ W : WeightedXCobordism X x) (f : W₀.base₁.Iso W₁.base₀)
    (g : XCobordism.Gluing W₀.toXCobordism W₁.toXCobordism W.toXCobordism f.toXHomeomorph) :
    Prop :=
  W.lagrangian₀.map (singularCohomologyB.map ℝ ℝ 1
      ⟨g.base₀.toDiffeomorph, g.base₀.toDiffeomorph.continuous⟩) = W₀.lagrangian₀ ∧
    W.lagrangian₁.map (singularCohomologyB.map ℝ ℝ 1
      ⟨g.base₁.toDiffeomorph, g.base₁.toDiffeomorph.continuous⟩) = W₁.lagrangian₁ ∧
    ∃ β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ W₀.toXCobordism.xBase₁.M ℝ 1),
      (toClosedSurface W₀.toXCobordism.xBase₁).IsCupPairing (p := 1) (q := 1) ℝ β ∧
      W.weight = W₀.weight + W₁.weight -
        β.maslovIndexB W₀.pushLagrangian W₀.lagrangian₁
          (W₁.pullLagrangian.map (singularCohomologyB.map ℝ ℝ 1
            ⟨f.toXHomeomorph.toDiffeomorph, f.toXHomeomorph.toDiffeomorph.continuous⟩))

/-- The bases of two weighted X-cobordisms correspond under an X-homeomorphism of the cobordisms
which respects the Lagrangian subspaces, and the weights are equal.

See more: schommer-pries-invertible-tft p.61
See more: turaev-virelizier-3-dimensional-homotopy p.3
See more: turaev-hqft-dimension-2-group-algebras p.3
Convention: an X-homeomorphism of X-cobordisms, so it induces X-homeomorphisms of the bases, which need not be identities; it is to respect the extension data; by the naturality axiom theories commute with these. -/
structure Iso (W W' : WeightedXCobordism X x) where
  /-- The X-homeomorphism of the cobordisms. -/
  toXHomeomorph : W.toXCobordism.XHomeomorph W'.toXCobordism
  /-- It respects the incoming Lagrangian subspaces. -/
  map_lagrangian₀ : W'.lagrangian₀.map (singularCohomologyB.map ℝ ℝ 1
    ⟨toXHomeomorph.base₀.toDiffeomorph, toXHomeomorph.base₀.toDiffeomorph.continuous⟩) =
      W.lagrangian₀
  /-- It respects the outgoing Lagrangian subspaces. -/
  map_lagrangian₁ : W'.lagrangian₁.map (singularCohomologyB.map ℝ ℝ 1
    ⟨toXHomeomorph.base₁.toDiffeomorph, toXHomeomorph.base₁.toDiffeomorph.continuous⟩) =
      W.lagrangian₁
  /-- The weights are equal. -/
  weight_eq : W.weight = W'.weight

/-- The isomorphism of the incoming extended X-surfaces. -/
def Iso.base₀ {W W' : WeightedXCobordism X x} (F : W.Iso W') : W.base₀.Iso W'.base₀ :=
  ⟨F.toXHomeomorph.base₀, F.map_lagrangian₀⟩

/-- The isomorphism of the outgoing extended X-surfaces. -/
def Iso.base₁ {W W' : WeightedXCobordism X x} (F : W.Iso W') : W.base₁.Iso W'.base₁ :=
  ⟨F.toXHomeomorph.base₁, F.map_lagrangian₁⟩

end WeightedXCobordism

/-- A **3-dimensional HQFT with gluing anomaly** with target `(X, x)` over the commutative ring `k`: a
finitely generated module for every extended X-surface, an isomorphism for every X-homeomorphism
that respects the Lagrangian subspaces and a linear map for every weighted X-cobordism, with
identifications for disjoint unions and the empty surface, such that homeomorphic cobordisms,
disjoint unions (weights and subspaces add), composites (weights corrected by the Maslov index),
cylinders of weight zero and homotopies of the map relative to the boundary are respected.

See more: ohtsuki-problems-invariants p.124
See more: turaev-virelizier-3-dimensional-homotopy p.3
Convention: a symmetric monoidal functor on extended X-surfaces and weighted X-cobordisms, by generators and laws as `HQFT`; any pointed target, `K(G, 1)` being asked where used; smooth manifolds; homotopies relative to the boundary. -/
structure ExtendedHQFT (X : Type v) [TopologicalSpace X] (x : X) (k : Type w) [CommRing k]
    where
  /-- The space of an extended X-surface. -/
  space : ExtendedXSurface X x → ModuleCat.{w} k
  /-- The isomorphism of an isomorphism of extended X-surfaces. -/
  act : ∀ {M N : ExtendedXSurface X x}, M.Iso N → (space M ≃ₗ[k] space N)
  /-- The operator of a weighted X-cobordism. -/
  τ : ∀ W : WeightedXCobordism X x, space W.base₀ →ₗ[k] space W.base₁
  finite : ∀ M, Module.Finite k (space M)
  act_comp : ∀ {M N L : ExtendedXSurface X x} (f : M.Iso N) (g : N.Iso L) (h : M.Iso L),
    (∀ m, h.toXHomeomorph.toDiffeomorph m =
      g.toXHomeomorph.toDiffeomorph (f.toXHomeomorph.toDiffeomorph m)) →
    act h = (act f).trans (act g)
  act_isotopic : ∀ {M N : ExtendedXSurface X x} (f g : M.Iso N),
    f.toXHomeomorph.Isotopic g.toXHomeomorph → act f = act g
  /-- The identification of the space of a disjoint union with the tensor product. -/
  tensorIso : ∀ {M N L : ExtendedXSurface X x}, M.DisjointUnion N L →
    (space L ≃ₗ[k] space M ⊗[k] space N)
  tensorIso_natural : ∀ {M N L M' N' L' : ExtendedXSurface X x} (D : M.DisjointUnion N L)
    (D' : M'.DisjointUnion N' L') (f : M.Iso M') (g : N.Iso N') (h : L.Iso L'),
    (∀ m, h.toXHomeomorph.toDiffeomorph (D.toDisjointUnion.i m) =
      D'.toDisjointUnion.i (f.toXHomeomorph.toDiffeomorph m)) →
    (∀ m, h.toXHomeomorph.toDiffeomorph (D.toDisjointUnion.j m) =
      D'.toDisjointUnion.j (g.toXHomeomorph.toDiffeomorph m)) →
    (tensorIso D').toLinearMap ∘ₗ (act h).toLinearMap =
      TensorProduct.map (act f).toLinearMap (act g).toLinearMap ∘ₗ (tensorIso D).toLinearMap
  tensorIso_swap : ∀ {M N L : ExtendedXSurface X x} (D : M.DisjointUnion N L)
    (D' : N.DisjointUnion M L), (∀ m, D'.toDisjointUnion.i m = D.toDisjointUnion.j m) →
    (∀ m, D'.toDisjointUnion.j m = D.toDisjointUnion.i m) →
    (tensorIso D').toLinearMap =
      (TensorProduct.comm k (space M) (space N)).toLinearMap ∘ₗ (tensorIso D).toLinearMap
  tensorIso_assoc : ∀ {M N P MN NP L : ExtendedXSurface X x} (D₁ : M.DisjointUnion N MN)
    (D₂ : MN.DisjointUnion P L) (E₁ : N.DisjointUnion P NP) (E₂ : M.DisjointUnion NP L),
    (∀ m, D₂.toDisjointUnion.i (D₁.toDisjointUnion.i m) = E₂.toDisjointUnion.i m) →
    (∀ m, D₂.toDisjointUnion.i (D₁.toDisjointUnion.j m) =
      E₂.toDisjointUnion.j (E₁.toDisjointUnion.i m)) →
    (∀ m, D₂.toDisjointUnion.j m = E₂.toDisjointUnion.j (E₁.toDisjointUnion.j m)) →
    (TensorProduct.assoc k (space M) (space N) (space P)).toLinearMap ∘ₗ
        TensorProduct.map (tensorIso D₁).toLinearMap LinearMap.id ∘ₗ
          (tensorIso D₂).toLinearMap =
      TensorProduct.map LinearMap.id (tensorIso E₁).toLinearMap ∘ₗ (tensorIso E₂).toLinearMap
  /-- The identification of the space of an empty surface with the ground ring. -/
  unitIso : ∀ M : ExtendedXSurface X x, IsEmpty M.toXManifold.M → (space M ≃ₗ[k] k)
  tensorIso_unit_right : ∀ {M N L : ExtendedXSurface X x} (D : M.DisjointUnion N L)
    (hN : IsEmpty N.toXManifold.M) (e : M.Iso L),
    (∀ m, e.toXHomeomorph.toDiffeomorph m = D.toDisjointUnion.i m) →
    (TensorProduct.rid k (space M)).toLinearMap ∘ₗ
        TensorProduct.map LinearMap.id (unitIso N hN).toLinearMap ∘ₗ (tensorIso D).toLinearMap =
      (act e).symm.toLinearMap
  tensorIso_unit_left : ∀ {M N L : ExtendedXSurface X x} (D : M.DisjointUnion N L)
    (hM : IsEmpty M.toXManifold.M) (e : N.Iso L),
    (∀ m, e.toXHomeomorph.toDiffeomorph m = D.toDisjointUnion.j m) →
    (TensorProduct.lid k (space N)).toLinearMap ∘ₗ
        TensorProduct.map (unitIso M hM).toLinearMap LinearMap.id ∘ₗ (tensorIso D).toLinearMap =
      (act e).symm.toLinearMap
  τ_natural : ∀ {W W' : WeightedXCobordism X x} (F : W.Iso W'),
    τ W' ∘ₗ (act F.base₀).toLinearMap = (act F.base₁).toLinearMap ∘ₗ τ W
  τ_disjointUnion : ∀ {W₁ W₂ W : WeightedXCobordism X x}
    (D : W₁.toXCobordism.DisjointUnion W₂.toXCobordism W.toXCobordism)
    (D₀ : W₁.base₀.DisjointUnion W₂.base₀ W.base₀) (D₁ : W₁.base₁.DisjointUnion W₂.base₁ W.base₁),
    D₀.toDisjointUnion = D.base₀ → D₁.toDisjointUnion = D.base₁ →
    W.weight = W₁.weight + W₂.weight →
    (tensorIso D₁).toLinearMap ∘ₗ τ W =
      TensorProduct.map (τ W₁) (τ W₂) ∘ₗ (tensorIso D₀).toLinearMap
  τ_gluing : ∀ {W₀ W₁ W : WeightedXCobordism X x} (f : W₀.base₁.Iso W₁.base₀)
    (g : HQFT.XCobordism.Gluing W₀.toXCobordism W₁.toXCobordism W.toXCobordism f.toXHomeomorph)
    (e₀ : W₀.base₀.Iso W.base₀) (e₁ : W₁.base₁.Iso W.base₁),
    e₀.toXHomeomorph = g.base₀ → e₁.toXHomeomorph = g.base₁ →
    WeightedXCobordism.IsGluing W₀ W₁ W f g →
    τ W ∘ₗ (act e₀).toLinearMap = (act e₁).toLinearMap ∘ₗ τ W₁ ∘ₗ (act f).toLinearMap ∘ₗ τ W₀
  τ_cylinder : ∀ {M : ExtendedXSurface X x} {W : WeightedXCobordism X x}
    (C : M.toXManifold.Cylinder W.toXCobordism) (e₀ : M.Iso W.base₀) (e₁ : M.Iso W.base₁),
    e₀.toXHomeomorph = C.base₀ → e₁.toXHomeomorph = C.base₁ → W.weight = 0 →
    τ W ∘ₗ (act e₀).toLinearMap = (act e₁).toLinearMap
  τ_homotopy : ∀ (W : WeightedXCobordism X x) (g : C(W.toXCobordism.W, X))
    (h₀ : ∀ p ∈ W.toXCobordism.base₀.basepoints, g (W.toXCobordism.incl₀ p) = x)
    (h₁ : ∀ p ∈ W.toXCobordism.base₁.basepoints, g (W.toXCobordism.incl₁ p) = x),
    W.toXCobordism.charMap.HomotopicRel g ((𝓡∂ 3).boundary W.toXCobordism.W) →
    ∀ (e₀ : W.base₀.Iso (WeightedXCobordism.mk
          (HQFT.XCobordism.mk W.toXCobordism.toCobordism g h₀ h₁) W.lagrangian₀ W.isLagrangian₀
          W.lagrangian₁ W.isLagrangian₁ W.weight).base₀)
      (e₁ : W.base₁.Iso (WeightedXCobordism.mk
          (HQFT.XCobordism.mk W.toXCobordism.toCobordism g h₀ h₁) W.lagrangian₀ W.isLagrangian₀
          W.lagrangian₁ W.isLagrangian₁ W.weight).base₁),
    (∀ m, e₀.toXHomeomorph.toDiffeomorph m = m) → (∀ m, e₁.toXHomeomorph.toDiffeomorph m = m) →
    τ (WeightedXCobordism.mk (HQFT.XCobordism.mk W.toXCobordism.toCobordism g h₀ h₁)
          W.lagrangian₀ W.isLagrangian₀ W.lagrangian₁ W.isLagrangian₁ W.weight) ∘ₗ
        (act e₀).toLinearMap =
      (act e₁).toLinearMap ∘ₗ τ W

namespace ExtendedHQFT

variable {X : Type v} [TopologicalSpace X] {x : X} {k : Type w} [CommRing k]

/-- An HQFT as an HQFT with gluing anomaly: the Lagrangian subspaces and the weights are
forgotten.

See more: ohtsuki-problems-invariants p.124
Convention: that one may do without the additional structure of the extension means that the extended theory is isomorphic to one of this form. -/
def ofHQFT (H : HQFT.{0} X x 2 k) : ExtendedHQFT X x k where
  space M := H.space M.toXManifold
  act f := H.act f.toXHomeomorph
  τ W := H.τ W.toXCobordism
  finite M := H.finite M.toXManifold
  act_comp f g h e := H.act_comp f.toXHomeomorph g.toXHomeomorph h.toXHomeomorph e
  act_isotopic f g e := H.act_isotopic f.toXHomeomorph g.toXHomeomorph e
  tensorIso D := H.tensorIso D.toDisjointUnion
  tensorIso_natural D D' f g h e e' :=
    H.tensorIso_natural D.toDisjointUnion D'.toDisjointUnion f.toXHomeomorph g.toXHomeomorph
      h.toXHomeomorph e e'
  tensorIso_swap D D' e e' := H.tensorIso_swap D.toDisjointUnion D'.toDisjointUnion e e'
  tensorIso_assoc D₁ D₂ E₁ E₂ a b c :=
    H.tensorIso_assoc D₁.toDisjointUnion D₂.toDisjointUnion E₁.toDisjointUnion E₂.toDisjointUnion
      a b c
  unitIso M h := H.unitIso M.toXManifold h
  tensorIso_unit_right D hN e he :=
    H.tensorIso_unit_right D.toDisjointUnion hN e.toXHomeomorph he
  tensorIso_unit_left D hM e he :=
    H.tensorIso_unit_left D.toDisjointUnion hM e.toXHomeomorph he
  τ_natural F := H.τ_natural F.toXHomeomorph
  τ_disjointUnion D D₀ D₁ h₀ h₁ _ := by
    rw [h₀, h₁]
    exact H.τ_disjointUnion D
  τ_gluing f g e₀ e₁ h₀ h₁ _ := by
    rw [h₀, h₁]
    exact H.τ_gluing f.toXHomeomorph g
  τ_cylinder C e₀ e₁ h₀ h₁ _ := by
    rw [h₀, h₁]
    exact H.τ_cylinder C
  τ_homotopy W g h₀ h₁ hg e₀ e₁ he₀ he₁ :=
    H.τ_homotopy W.toXCobordism g h₀ h₁ hg e₀.toXHomeomorph e₁.toXHomeomorph he₀ he₁

/-- The **value** of an HQFT with gluing anomaly on a weighted X-cobordism from the empty surface
to the empty surface, that is, on a closed manifold with a map and a weight: the scalar by which
it acts, the spaces of empty surfaces being the ground ring.

See more: turaev-virelizier-3-dimensional-homotopy p.10
See more: turaev-virelizier-3-dimensional-homotopy p.3 -/
def value (E : ExtendedHQFT X x k) (W : WeightedXCobordism X x)
    (h₀ : IsEmpty W.toXCobordism.xBase₀.M) (h₁ : IsEmpty W.toXCobordism.xBase₁.M) : k :=
  E.unitIso W.base₁ h₁ (E.τ W ((E.unitIso W.base₀ h₀).symm 1))

/-- Two HQFTs with gluing anomaly are isomorphic: there are isomorphisms of the spaces, natural
for the actions of isomorphisms and for the operators of weighted cobordisms, and compatible
with the identifications for disjoint unions and the empty surface.

See more: turaev-virelizier-3-dimensional-homotopy p.10
Convention: a monoidal natural isomorphism of the functors, stated for theories with gluing anomaly. -/
def IsIsomorphic (E E' : ExtendedHQFT X x k) : Prop :=
  ∃ ρ : ∀ M, E.space M ≃ₗ[k] E'.space M,
    (∀ {M N : ExtendedXSurface X x} (f : M.Iso N),
      (ρ N).toLinearMap ∘ₗ (E.act f).toLinearMap = (E'.act f).toLinearMap ∘ₗ (ρ M).toLinearMap) ∧
    (∀ W, (ρ W.base₁).toLinearMap ∘ₗ E.τ W = E'.τ W ∘ₗ (ρ W.base₀).toLinearMap) ∧
    (∀ {M N L : ExtendedXSurface X x} (D : M.DisjointUnion N L),
      (E'.tensorIso D).toLinearMap ∘ₗ (ρ L).toLinearMap =
        TensorProduct.map (ρ M).toLinearMap (ρ N).toLinearMap ∘ₗ (E.tensorIso D).toLinearMap) ∧
    ∀ M (h : IsEmpty M.toXManifold.M),
      (E'.unitIso M h).toLinearMap ∘ₗ (ρ M).toLinearMap = (E.unitIso M h).toLinearMap

end ExtendedHQFT

end DefectTQFT

end
