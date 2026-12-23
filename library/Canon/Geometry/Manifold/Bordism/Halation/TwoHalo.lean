import Canon.Geometry.Manifold.Bordism.Halation.Germ

/-!
# 2-halos as chains of pro-manifolds

A 2-halo over a manifold `X` of dimension at most `2`, in the form in which it is printed: a chain
of inclusions of pro-manifolds `X ⊆ X̂₁ ⊆ X̂₂` whose inclusions of `X` are cooriented halations of
dimensions `1` and `2`, or one cooriented halation of dimension `2` when `X` is a surface.

The coorientation belongs to the halation and not to an embedding that presents it. It is
therefore a class of cooriented presentations: two presentations of one halation differ by a map
of pro-manifolds between the two systems of neighbourhoods, this map is the germ along `X` of a
smooth map between neighbourhoods, and the derivative of that map compares the normal spaces.

## Main definitions

* `ProManifold.TwoHalo.Coorientation f`: the coorientations of an inclusion of pro-manifolds
  `f : X ⟶ X̂`; there is none unless `f` is a halation.
* `ProManifold.TwoHalo.IsInclusion i₁ i₂`: the map `i₂ : X̂₁ ⟶ X̂₂` is an inclusion of the halation
  `i₁` into the halation `i₁ ≫ i₂`, the germ along `X` of an embedding of a neighbourhood.
* `ProManifold.TwoHalo X`: the 2-halos over `X`.
* `ProManifold.HaloedManifold`: a manifold with a 2-halo.
-/

open CategoryTheory Limits Opposite Manifold Module TopologicalSpace
open scoped ContDiff Topology

noncomputable section

namespace ProManifold

variable {X : SmoothManifoldCat} {P : ProManifold}

/-- The *cooriented presentations* of an inclusion of pro-manifolds `f : X ⟶ X̂`: an embedding of
`X` into the interior of a manifold `Y`, an isomorphism over `X` of `f` with the halation of that
embedding, and a coorientation of the embedding. -/
abbrev TwoHalo.CoorientedPresentation (f : ProManifold.of X ⟶ P) : Type 1 :=
  Σ (Y : SmoothManifoldCat) (e : X.InteriorEmbedding Y) (_ : Under.mk f ≅ Under.mk e.toNbhd),
    e.Coorientation

/-- Two cooriented presentations of `f` *present the same coorientation*: a smooth map between
neighbourhoods that induces the change of presentation carries the coorientation of the first to
that of the second. -/
def TwoHalo.SameCoorientation (f : ProManifold.of X ⟶ P)
    (p q : TwoHalo.CoorientedPresentation f) : Prop :=
  ∃ (U : p.2.1.NbhdIndex) (g : p.1.ofOpens U.1 ⟶ q.1),
    p.2.1.IsInducedBy q.2.1 (p.2.2.1.inv.right ≫ q.2.2.1.hom.right) U g ∧
      p.2.1.CarriesCoorientation q.2.1 U g p.2.2.2 q.2.2.2

/-- A *coorientation* of the inclusion of pro-manifolds `f : X ⟶ X̂`, which has one only if it is
a halation: a coorientation of an embedding that presents `f`, two cooriented presentations giving
the same coorientation when the change of presentation carries one to the other. It belongs to the
halation: no presentation is part of it. -/
def TwoHalo.Coorientation (f : ProManifold.of X ⟶ P) : Type 1 :=
  Quot (TwoHalo.SameCoorientation f)

/-- The map of pro-manifolds `i₂ : X̂₁ ⟶ X̂₂` is an *inclusion* of the halation `i₁ : X ⟶ X̂₁`
into the halation `i₁ ≫ i₂ : X ⟶ X̂₂`: for some embeddings of `X` into the interiors of manifolds
`Y₁` and `Y₂` that present the two halations, it is induced by an embedding of a neighbourhood of
`X` in `Y₁` into the interior of `Y₂`. -/
def TwoHalo.IsInclusion {X₁ X₂ : ProManifold} (i₁ : ProManifold.of X ⟶ X₁) (i₂ : X₁ ⟶ X₂) :
    Prop :=
  ∃ (Y₁ Y₂ : SmoothManifoldCat) (e₁ : X.InteriorEmbedding Y₁) (e₂ : X.InteriorEmbedding Y₂)
    (φ₁ : Under.mk i₁ ≅ Under.mk e₁.toNbhd) (φ₂ : Under.mk (i₁ ≫ i₂) ≅ Under.mk e₂.toNbhd)
    (U : e₁.NbhdIndex) (j : (Y₁.ofOpens U.1).InteriorEmbedding Y₂),
    e₁.IsInducedBy e₂ (φ₁.inv.right ≫ i₂ ≫ φ₂.hom.right) U j.toHom

/-- A *2-halo* over a manifold `X` of dimension `k ≤ 2`. For `k < 2` it is a chain of inclusions
of pro-manifolds `X ⊆ X̂₁ ⊆ X̂₂` in which `X ⊆ X̂₁` is a halation of dimension `1` and `X ⊆ X̂₂` a
halation of dimension `2`, each with a coorientation. For `k = 2` it is one inclusion `X ⊆ X̂₂`
that is a halation of dimension `2`, with a coorientation. For `k > 2` there is none. The
inclusion `X̂₁ ⊆ X̂₂` is the germ of an embedding, the source's 1-manifold inside the surface
(p.47): a collapsed germ is none.

See more: pstragowski-dualizable-objects-bicategories p.46
See more: pstragowski-dualizable-objects-bicategories p.46
Convention: the inclusion `X̂₁ ⊆ X̂₂` is a map of pro-manifolds under `X` that, for some embeddings presenting the two halations, is the germ along `X` of an embedding of a neighbourhood of `X`. `X` need not be compact. A halation of codimension `0` has exactly one coorientation, the source's unique one. -/
inductive TwoHalo (X : SmoothManifoldCat) : Type 1
  | ofLt (h : finrank ℝ X.E < 2) (X₁ X₂ : ProManifold) (i₁ : ProManifold.of X ⟶ X₁)
      (i₂ : X₁ ⟶ X₂) (h₁ : IsHalationOfDim i₁ 1) (h₂ : IsHalationOfDim (i₁ ≫ i₂) 2)
      (hi : TwoHalo.IsInclusion i₁ i₂)
      (c₁ : TwoHalo.Coorientation i₁) (c₂ : TwoHalo.Coorientation (i₁ ≫ i₂))
  | ofEq (h : finrank ℝ X.E = 2) (X₂ : ProManifold) (i₂ : ProManifold.of X ⟶ X₂)
      (h₂ : IsHalationOfDim i₂ 2) (c₂ : TwoHalo.Coorientation i₂)

/-- A *haloed manifold*, also called a 2-haloed manifold: a manifold of dimension at most `2`,
corners allowed, with a 2-halo over it.

See more: pstragowski-dualizable-objects-bicategories p.46
See more: pstragowski-dualizable-objects-bicategories p.47
See more: pstragowski-dualizable-objects-bicategories p.46 ; pstragowski-dualizable-objects-bicategories p.47 -/
structure HaloedManifold where
  /-- The underlying manifold. -/
  X : SmoothManifoldCat
  /-- Its 2-halo. -/
  halo : TwoHalo X

end ProManifold

end
