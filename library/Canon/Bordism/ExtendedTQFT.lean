/-
Topological quantum field theories on extended surfaces and extended bordisms.
-/
import Canon.Bordism.Extended
import Canon.Bordism.SumDiffeomorph
import Canon.Skein.FramedLink
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Topological quantum field theories on extended bordisms

The extended surfaces and the classes of extended bordisms form a symmetric monoidal category:
bordisms are composed by gluing, the identities are the cylinders, the tensor product is the
disjoint union, the unit is the empty surface, and the associativity, unit and symmetry
isomorphisms are the mapping cylinders of the canonical diffeomorphisms of disjoint unions.  A
topological quantum field theory with anomaly, such as the theories of Reshetikhin and Turaev
and of Blanchet, Habegger, Masbaum and Vogel, is a symmetric monoidal functor from this category
to complex vector spaces.

These theories are defined on a larger category with the same objects, whose morphisms are the
classes of extended bordisms with a framed link inside: the extended bordisms themselves are the
morphisms with the empty link.

Here such functors are given on representatives: linear maps for the extended bordisms
themselves, and for the framed links in them, which are the same for diffeomorphic ones and
respect the relation `BordismB.ExtendedBordismB.IsGluing`.

## Main definitions

* `BordismB.ExtendedTQFTB V`: the structure of a topological quantum field theory on the family of
  complex vector spaces `V S`, for the extended surfaces `S`.
* `BordismB.ExtendedLinkTQFT V`: the structure of a topological quantum field theory with framed
  links on the spaces `V S`, a theory together with its maps for the extended bordisms with
  framed links inside.
-/

open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace BordismB

/-- A **topological quantum field theory on extended surfaces** with the state spaces `V S`: a
symmetric monoidal functor, with the spaces `V S` on objects, from the category of extended
surfaces and extended bordisms, with the disjoint union, to the category of complex vector
spaces, with the tensor product.  It consists of

* a linear map `map W : V S → V S'` for every extended bordism `W` from `S` to `S'`, which
  depends only on the class of `W` up to diffeomorphism, such that a gluing of `W₁` and `W₂` has
  the map `map W₂ ∘ map W₁` and the cylinder over an extended surface has the identity;
* isomorphisms `tensor S S' : V S ⊗ V S' ≃ V (S ⊔ S')` and `unit : V ∅ ≃ ℂ`, which are natural for
  disjoint unions of extended bordisms and compatible with the associativity, unit and symmetry
  isomorphisms of the two categories, those of extended surfaces being the mapping cylinders of
  `(S ⊔ S') ⊔ S'' ≃ S ⊔ (S' ⊔ S'')`, `∅ ⊔ S ≃ S`, `S ⊔ ∅ ≃ S` and `S ⊔ S' ≃ S' ⊔ S`.

See more: carqueville-runkel-introductory-lectures-tqft p.8
See more: schommer-pries-invertible-tft p.61
Convention: the first source's functor, on the second source's category of extended surfaces and extended bordisms, to complex vector spaces; it is given on representatives: equal maps for diffeomorphic extended bordisms, `ExtendedBordismB.IsGluing` for composition. -/
structure ExtendedTQFTB (V : ExtendedSurface → Type*) [∀ S, AddCommGroup (V S)]
    [∀ S, Module ℂ (V S)] where
  /-- The linear map of an extended bordism. -/
  map : ∀ {S S' : ExtendedSurface}, ExtendedBordismB S S' → (V S →ₗ[ℂ] V S')
  /-- The isomorphism for a disjoint union of two extended surfaces. -/
  tensor : ∀ S S' : ExtendedSurface, V S ⊗[ℂ] V S' ≃ₗ[ℂ] V (S.sum S')
  /-- The isomorphism for the empty extended surface. -/
  unit : V ExtendedSurface.empty ≃ₗ[ℂ] ℂ
  /-- Diffeomorphic extended bordisms have the same map: the diffeomorphism preserves the
  orientation and agrees with the collars near the two ends, and the weights are equal. -/
  map_congr : ∀ {S S' : ExtendedSurface} (W W' : ExtendedBordismB S S')
    (ψ : W.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W'.toBordismB.carrier),
    W.toBordismB.orientation.Preserves W'.toBordismB.orientation ψ →
    (∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × S.surface.carrier, p.1.1 0 < ε →
      ψ (W.toBordismB.inCollar p) = W'.toBordismB.inCollar p) →
    (∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × S'.surface.carrier, p.1.1 0 < ε →
      ψ (W.toBordismB.outCollar p) = W'.toBordismB.outCollar p) →
    W.weight = W'.weight → map W = map W'
  /-- Gluing goes to composition. -/
  map_gluing : ∀ {S S' S'' : ExtendedSurface} (W₁ : ExtendedBordismB S S')
    (W₂ : ExtendedBordismB S' S'') (X : ExtendedBordismB S S'')
    (j₁ : W₁.toBordismB.carrier → X.toBordismB.carrier)
    (j₂ : W₂.toBordismB.carrier → X.toBordismB.carrier), W₁.IsGluing W₂ X j₁ j₂ →
    map X = map W₂ ∘ₗ map W₁
  /-- The cylinder over an extended surface goes to the identity. -/
  map_cylinder : ∀ S : ExtendedSurface,
    map (ExtendedBordismB.cylinder S.surface S.isLagrangian S.isLagrangian) = LinearMap.id
  /-- The isomorphisms for disjoint unions are natural. -/
  map_sum : ∀ {S S' T T' : ExtendedSurface} (W : ExtendedBordismB S T)
    (W' : ExtendedBordismB S' T') (x : V S) (y : V S'),
    map (W.sum W') (tensor S S' (x ⊗ₜ[ℂ] y)) = tensor T T' (map W x ⊗ₜ[ℂ] map W' y)
  /-- Compatibility with the associativity isomorphisms. -/
  map_associator : ∀ (S S' S'' : ExtendedSurface) (x : V S) (y : V S') (z : V S''),
    map (ExtendedBordismB.mappingCylinder (S := (S.sum S').sum S'') (S' := S.sum (S'.sum S''))
        (ClosedOrientedManifold.sumAssoc S.surface S'.surface S''.surface)
        (ClosedOrientedManifold.preserves_sumAssoc S.surface S'.surface S''.surface))
      (tensor (S.sum S') S'' (tensor S S' (x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z)) =
    tensor S (S'.sum S'') (x ⊗ₜ[ℂ] tensor S' S'' (y ⊗ₜ[ℂ] z))
  /-- Compatibility with the left unit isomorphisms. -/
  map_leftUnitor : ∀ (S : ExtendedSurface) (v : V ExtendedSurface.empty) (x : V S),
    map (ExtendedBordismB.mappingCylinder (S := ExtendedSurface.empty.sum S) (S' := S)
        (ClosedOrientedManifold.emptySum S.surface)
        (ClosedOrientedManifold.preserves_emptySum S.surface))
      (tensor ExtendedSurface.empty S (v ⊗ₜ[ℂ] x)) = unit v • x
  /-- Compatibility with the right unit isomorphisms. -/
  map_rightUnitor : ∀ (S : ExtendedSurface) (x : V S) (v : V ExtendedSurface.empty),
    map (ExtendedBordismB.mappingCylinder (S := S.sum ExtendedSurface.empty) (S' := S)
        (ClosedOrientedManifold.sumEmpty S.surface)
        (ClosedOrientedManifold.preserves_sumEmpty S.surface))
      (tensor S ExtendedSurface.empty (x ⊗ₜ[ℂ] v)) = unit v • x
  /-- Compatibility with the symmetries. -/
  map_braiding : ∀ (S S' : ExtendedSurface) (x : V S) (y : V S'),
    map (ExtendedBordismB.mappingCylinder (S := S.sum S') (S' := S'.sum S)
        (ClosedOrientedManifold.sumComm S.surface S'.surface)
        (ClosedOrientedManifold.preserves_sumComm S.surface S'.surface))
      (tensor S S' (x ⊗ₜ[ℂ] y)) = tensor S' S (y ⊗ₜ[ℂ] x)

/-- A **topological quantum field theory with framed links** on the extended surfaces, with the
state spaces `V S`: a symmetric monoidal functor to complex vector spaces, with the tensor
product, from the category whose objects are the extended surfaces and whose morphisms are the
extended bordisms with a framed link in them, with the disjoint union; on objects it is
`S ↦ V S`.  Framed links lie in the interior of a bordism: a gluing and a disjoint union of two
bordisms carry the union of the two links, the cylinders carry the empty link, and the bordisms
with the empty link are the morphisms of the category without links.  On these the functor is a
theory `BordismB.ExtendedTQFTB V`, whose isomorphisms `tensor` and `unit` it keeps.  The further
datum is a linear map `linkMap W L : V S → V S'` for every extended bordism `W` from `S` to `S'`
and every framed link `L` in `W`, with four laws:

* `linkMap W ∅` is the map of `W`;
* `(W, L)` and `(W', L')` have one map if a diffeomorphism of `W` onto `W'`, of the kind that
  gives `W` and `W'` one map in the theory without links, carries `L` onto `L'`;
* if `X` is a gluing of `W₁` and `W₂` and `L` is the union of the images of `L₁` and `L₂`, then
  `linkMap X L = linkMap W₂ L₂ ∘ linkMap W₁ L₁`;
* the isomorphisms `tensor` are natural for disjoint unions: the map of `W ⊔ W'` with the union
  of `L` and `L'` is the tensor product of `linkMap W L` and `linkMap W' L'`.

See more: carqueville-runkel-introductory-lectures-tqft p.8
See more: carqueville-runkel-introductory-lectures-tqft p.10
See more: detcherry-kalfagianni-yang-tv-volume p.7
Convention: the first source's functor for bordisms with embedded submanifolds, a variant it names: framed links in Walker's extended bordisms, as for the theories `Z_r` of the last source; no marked points on surfaces, no colours on links; given on representatives as `BordismB.ExtendedTQFTB`. -/
structure ExtendedLinkTQFT (V : ExtendedSurface → Type*) [∀ S, AddCommGroup (V S)]
    [∀ S, Module ℂ (V S)] extends ExtendedTQFTB V where
  /-- The linear map of an extended bordism with a framed link in it. -/
  linkMap : ∀ {S S' : ExtendedSurface} (W : ExtendedBordismB S S'),
    Skein.FramedLink (𝓡∂ (2 + 1)) W.toBordismB.carrier → (V S →ₗ[ℂ] V S')
  /-- At the empty link the map is that of the extended bordism. -/
  linkMap_empty : ∀ {S S' : ExtendedSurface} (W : ExtendedBordismB S S'), linkMap W ∅ = map W
  /-- Diffeomorphic extended bordisms with links have the same map: the diffeomorphism preserves
  the orientation, agrees with the collars near the two ends and carries link to link, and the
  weights are equal. -/
  linkMap_congr : ∀ {S S' : ExtendedSurface} (W W' : ExtendedBordismB S S')
    (L : Skein.FramedLink (𝓡∂ (2 + 1)) W.toBordismB.carrier)
    (L' : Skein.FramedLink (𝓡∂ (2 + 1)) W'.toBordismB.carrier)
    (ψ : W.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W'.toBordismB.carrier),
    W.toBordismB.orientation.Preserves W'.toBordismB.orientation ψ →
    (∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × S.surface.carrier, p.1.1 0 < ε →
      ψ (W.toBordismB.inCollar p) = W'.toBordismB.inCollar p) →
    (∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × S'.surface.carrier, p.1.1 0 < ε →
      ψ (W.toBordismB.outCollar p) = W'.toBordismB.outCollar p) →
    W.weight = W'.weight →
    (L' : Set W'.toBordismB.carrier) = ψ '' (L : Set W.toBordismB.carrier) →
    linkMap W L = linkMap W' L'
  /-- Gluing goes to composition: the link of the gluing is the union of the two links. -/
  linkMap_gluing : ∀ {S S' S'' : ExtendedSurface} (W₁ : ExtendedBordismB S S')
    (L₁ : Skein.FramedLink (𝓡∂ (2 + 1)) W₁.toBordismB.carrier) (W₂ : ExtendedBordismB S' S'')
    (L₂ : Skein.FramedLink (𝓡∂ (2 + 1)) W₂.toBordismB.carrier) (X : ExtendedBordismB S S'')
    (L : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier)
    (j₁ : W₁.toBordismB.carrier → X.toBordismB.carrier)
    (j₂ : W₂.toBordismB.carrier → X.toBordismB.carrier), W₁.IsGluing W₂ X j₁ j₂ →
    (L : Set X.toBordismB.carrier) =
      j₁ '' (L₁ : Set W₁.toBordismB.carrier) ∪ j₂ '' (L₂ : Set W₂.toBordismB.carrier) →
    linkMap X L = linkMap W₂ L₂ ∘ₗ linkMap W₁ L₁
  /-- The isomorphisms for disjoint unions are natural: the link of the disjoint union is the
  union of the two links. -/
  linkMap_sum : ∀ {S S' T T' : ExtendedSurface} (W : ExtendedBordismB S T)
    (L : Skein.FramedLink (𝓡∂ (2 + 1)) W.toBordismB.carrier) (W' : ExtendedBordismB S' T')
    (L' : Skein.FramedLink (𝓡∂ (2 + 1)) W'.toBordismB.carrier)
    (L'' : Skein.FramedLink (𝓡∂ (2 + 1)) (W.sum W').toBordismB.carrier),
    (L'' : Set (W.sum W').toBordismB.carrier) =
      Sum.inl '' (L : Set W.toBordismB.carrier) ∪ Sum.inr '' (L' : Set W'.toBordismB.carrier) →
    ∀ (x : V S) (y : V S'),
      linkMap (W.sum W') L'' (tensor S S' (x ⊗ₜ[ℂ] y)) =
        tensor T T' (linkMap W L x ⊗ₜ[ℂ] linkMap W' L' y)

end BordismB
