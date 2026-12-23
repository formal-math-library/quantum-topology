import Canon.AlgebraicTopology.TQFT.Segal.Basic
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The cobordism category of manifolds with a background structure

Fix a dimension `d` and a type of background structure, such as an orientation, so that one may
speak of structured manifolds of dimensions `d` and `d + 1`. The objects of the cobordism category
are the closed structured `d`-manifolds. Its morphisms are the classes of compact structured
`(d + 1)`-manifolds whose boundary is identified with the incoming end and the reversed outgoing
end; they are composed by gluing along the common end, and the identities are the cylinders.

## Main definitions

* `BackgroundStructure d`: a type of background structure with a reversal, in dimension `d`.
* `BackgroundStructure.Cobordism Y₀ Y₁`: a cobordism between closed structured manifolds.
* `BackgroundStructure.CobordismCategory`: the cobordism category of a background structure,
  the identities and the composition of the classes of cobordisms.
-/

open Set Topology Manifold
open scoped Manifold ContDiff

noncomputable section

universe u

/-- A type of background structure in dimension `d`, with its reversal. It gives the structures
on smooth manifolds of dimension `d` and on smooth manifolds with boundary of dimension `d + 1`,
each with its structure-preserving diffeomorphisms, and

* the reversed structure `neg s` of a structure `s` on a `d`-manifold;
* the relation `Restricts b j b'`: the structure `b` of `W` restricts along the map `j : W' → W`
  to the structure `b'` of `W'`; for a diffeomorphism this says that it preserves the structures,
  and along a map with injective derivatives the restricted structure is determined by `b` and
  `j`;
* the relation `IsBoundary b ι s`: the structure `b` of `W` induces the structure `s` on the
  piece of the boundary of `W` parametrised by `ι : Y → W`; this does not depend on the
  parametrisation, and the induced structure is determined by `b` and `ι`;
* the structure `cylinder Y` of the cylinder `Y × [0, 1]` over a closed structured manifold `Y`.

The reversal is an involution that commutes with structure-preserving diffeomorphisms, and it is
tied to the cylinder: the boundary of the cylinder over `Y` is `Y`, at `0`, together with the
reverse of `Y`, at `1`. Orientations are an example, the boundary being oriented so that this
rule holds.

Convention: the page leaves implicit how a structure restricts to a piece and to the boundary; here these are the relations `Restricts` and `IsBoundary`, with laws that make the restricted and the induced structure unique, and the cylinder rule of the page ties the reversal to them.
-/
structure BackgroundStructure (d : ℕ) where
  slice : ExtraStructure.{u} (𝓡 d)
  bulk : ExtraStructure.{u} ((𝓡 d).prod (𝓡∂ 1))
  neg : ∀ {Y : Type u} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin d)) Y]
    [IsManifold (𝓡 d) ∞ Y], slice.Str Y → slice.Str Y
  Restricts : ∀ {W W' : Type u} [TopologicalSpace W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) W]
    [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ W] [TopologicalSpace W']
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) W']
    [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ W'], bulk.Str W → (W' → W) → bulk.Str W' → Prop
  IsBoundary : ∀ {W Y : Type u} [TopologicalSpace W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) W]
    [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ W] [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) Y]
    [IsManifold (𝓡 d) ∞ Y], bulk.Str W → (Y → W) → slice.Str Y → Prop
  cylinder : ∀ Y : ClosedStarManifold slice, bulk.Str (Y.carrier × unitInterval)
  neg_neg : ∀ {Y : Type u} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin d)) Y]
    [IsManifold (𝓡 d) ∞ Y] (s : slice.Str Y), neg (neg s) = s
  preserves_neg : ∀ {Y Y' : Type u} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) Y] [IsManifold (𝓡 d) ∞ Y] [TopologicalSpace Y']
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) Y'] [IsManifold (𝓡 d) ∞ Y'] {s : slice.Str Y}
    {s' : slice.Str Y'} {φ : Diffeomorph (𝓡 d) (𝓡 d) Y Y' ∞},
    slice.Preserves s s' φ → slice.Preserves (neg s) (neg s') φ
  restricts_iff_preserves : ∀ {W W' : Type u} [TopologicalSpace W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) W]
    [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ W] [TopologicalSpace W']
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) W']
    [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ W'] (b : bulk.Str W) (b' : bulk.Str W')
    (φ : Diffeomorph ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) W' W ∞),
    Restricts b φ b' ↔ bulk.Preserves b' b φ
  restricts_unique : ∀ {W W' : Type u} [TopologicalSpace W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) W]
    [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ W] [TopologicalSpace W']
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) W']
    [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ W'] {b : bulk.Str W} {j : W' → W}
    {b' b'' : bulk.Str W'},
    (∀ x, Function.Injective (mfderiv ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) j x)) →
    Restricts b j b' → Restricts b j b'' →
    bulk.Preserves b' b'' (Diffeomorph.refl ((𝓡 d).prod (𝓡∂ 1)) W' ∞)
  isBoundary_comp : ∀ {W Y Y' : Type u} [TopologicalSpace W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) W]
    [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ W] [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) Y]
    [IsManifold (𝓡 d) ∞ Y] [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin d)) Y']
    [IsManifold (𝓡 d) ∞ Y'] {b : bulk.Str W} {ι : Y' → W} {s : slice.Str Y} {s' : slice.Str Y'}
    {φ : Diffeomorph (𝓡 d) (𝓡 d) Y Y' ∞}, ContMDiff (𝓡 d) ((𝓡 d).prod (𝓡∂ 1)) ∞ ι →
    IsBoundary b ι s' → slice.Preserves s s' φ → IsBoundary b (ι ∘ φ) s
  isBoundary_unique : ∀ {W Y : Type u} [TopologicalSpace W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) W]
    [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ W] [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) Y]
    [IsManifold (𝓡 d) ∞ Y] {b : bulk.Str W} {ι : Y → W} {s s' : slice.Str Y},
    IsSmoothEmbedding (𝓡 d) ((𝓡 d).prod (𝓡∂ 1)) ∞ ι →
    range ι ⊆ ((𝓡 d).prod (𝓡∂ 1)).boundary W → IsBoundary b ι s → IsBoundary b ι s' →
    slice.Preserves s s' (Diffeomorph.refl (𝓡 d) Y ∞)
  isBoundary_cylinder_zero : ∀ Y : ClosedStarManifold slice,
    IsBoundary (cylinder Y) (fun y : Y.carrier => (y, (0 : unitInterval))) Y.str
  isBoundary_cylinder_one : ∀ Y : ClosedStarManifold slice,
    IsBoundary (cylinder Y) (fun y : Y.carrier => (y, (1 : unitInterval))) (neg Y.str)

namespace BackgroundStructure

variable {d : ℕ}

/-- A cobordism from the closed structured `d`-manifold `Y₀` to the closed structured
`d`-manifold `Y₁`, for the background structure `B`: a compact Hausdorff structured manifold of
dimension `d + 1` with boundary, and smooth embeddings `inclIn` of `Y₀` and `inclOut` of `Y₁`
into it whose images are disjoint and make up its boundary, such that the structure induced on
the boundary is that of `Y₀` along `inclIn` and the reverse of that of `Y₁` along `inclOut`. So
the boundary is identified, as a structured manifold, with the disjoint union of `Y₀` and of the
reverse of `Y₁`.

See more: juhasz-tqft-via-surgery p.9

Convention: the ends are embeddings of `Y₀` and `Y₁`, inverse to the source's diffeomorphisms from parts of the boundary; a background structure replaces the orientation; the induced boundary structure follows the cylinder (`Y` at `0`, its reverse at `1`), the reverse of the source's boundary orientation.
-/
structure Cobordism (B : BackgroundStructure.{u} d) (Y₀ Y₁ : ClosedStarManifold B.slice)
    extends StarManifold B.bulk where
  [compactSpace : CompactSpace carrier]
  [t2Space : T2Space carrier]
  inclIn : Y₀.carrier → carrier
  inclOut : Y₁.carrier → carrier
  isSmoothEmbedding_inclIn : IsSmoothEmbedding (𝓡 d) ((𝓡 d).prod (𝓡∂ 1)) ∞ inclIn
  isSmoothEmbedding_inclOut : IsSmoothEmbedding (𝓡 d) ((𝓡 d).prod (𝓡∂ 1)) ∞ inclOut
  disjoint_range : Disjoint (range inclIn) (range inclOut)
  range_union : range inclIn ∪ range inclOut = ((𝓡 d).prod (𝓡∂ 1)).boundary carrier
  isBoundary_in : B.IsBoundary str inclIn Y₀.str
  isBoundary_out : B.IsBoundary str inclOut (B.neg Y₁.str)

namespace Cobordism

variable {B : BackgroundStructure.{u} d} {Y₀ Y₁ Y₂ : ClosedStarManifold B.slice}

/-- Two cobordisms from `Y₀` to `Y₁` are equivalent: there is a structure-preserving
diffeomorphism between them which is compatible with the identifications of the boundaries,
carrying the inclusion of `Y₀` to the inclusion of `Y₀` and the inclusion of `Y₁` to the
inclusion of `Y₁`. -/
def Equivalent (M M' : B.Cobordism Y₀ Y₁) : Prop :=
  ∃ φ : Diffeomorph ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) M.carrier M'.carrier ∞,
    B.bulk.Preserves M.str M'.str φ ∧ φ ∘ M.inclIn = M'.inclIn ∧ φ ∘ M.inclOut = M'.inclOut

/-- The cobordism `M` is obtained by gluing `M₁` to `M₂` along their common end `Y₁`: there are
smooth closed embeddings of `M₁` and `M₂` into `M` with injective derivatives, along which the
structure of `M` restricts to those of `M₁` and of `M₂`, whose images cover `M` and meet exactly
in the image of `Y₁`, on which the two agree, and which carry the incoming end of `M₁` and the
outgoing end of `M₂` to those of `M`. -/
def IsGluing (M₁ : B.Cobordism Y₀ Y₁) (M₂ : B.Cobordism Y₁ Y₂) (M : B.Cobordism Y₀ Y₂) : Prop :=
  ∃ (j₁ : M₁.carrier → M.carrier) (j₂ : M₂.carrier → M.carrier),
    ContMDiff ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞ j₁ ∧ IsClosedEmbedding j₁ ∧
      (∀ x, Function.Injective (mfderiv ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) j₁ x)) ∧
    ContMDiff ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞ j₂ ∧ IsClosedEmbedding j₂ ∧
      (∀ x, Function.Injective (mfderiv ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) j₂ x)) ∧
    B.Restricts M.str j₁ M₁.str ∧ B.Restricts M.str j₂ M₂.str ∧ range j₁ ∪ range j₂ = univ ∧
    range j₁ ∩ range j₂ = range (j₁ ∘ M₁.inclOut) ∧ j₁ ∘ M₁.inclOut = j₂ ∘ M₂.inclIn ∧
    j₁ ∘ M₁.inclIn = M.inclIn ∧ j₂ ∘ M₂.inclOut = M.inclOut

/-- The cobordism `M` from `Y` to `Y` is the cylinder over `Y`: there is a structure-preserving
diffeomorphism from the product `Y × [0, 1]`, with the structure of the cylinder, onto `M` which
carries the point `(y, 0)` to the point `y` of the incoming end and the point `(y, 1)` to the
point `y` of the outgoing end. -/
def IsCylinder {Y : ClosedStarManifold B.slice} (M : B.Cobordism Y Y) : Prop :=
  ∃ φ : Diffeomorph ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) (Y.carrier × unitInterval)
      M.carrier ∞,
    B.bulk.Preserves (B.cylinder Y) M.str φ ∧ (∀ y, φ (y, 0) = M.inclIn y) ∧
      ∀ y, φ (y, 1) = M.inclOut y

end Cobordism

/-- The classes of cobordisms from `Y₀` to `Y₁` under equivalence. -/
def CobordismClass (B : BackgroundStructure.{u} d) (Y₀ Y₁ : ClosedStarManifold B.slice) :
    Type (u + 1) :=
  Quot (Cobordism.Equivalent (B := B) (Y₀ := Y₀) (Y₁ := Y₁))

/-- The class of the cobordism `M` under equivalence. -/
def Cobordism.toClass {B : BackgroundStructure.{u} d} {Y₀ Y₁ : ClosedStarManifold B.slice}
    (M : B.Cobordism Y₀ Y₁) : B.CobordismClass Y₀ Y₁ :=
  Quot.mk _ M

/-- The cobordism category of `d`-dimensional manifolds with the background structure `B`. Its
objects are the closed structured `d`-manifolds. Its morphisms from `Y₀` to `Y₁` are the classes
of cobordisms from `Y₀` to `Y₁`, two cobordisms giving the same morphism when they are
equivalent. The structure consists of the identities `id` and of the composition `comp` of
morphisms, in diagrammatic order, such that

* two cobordisms from `Y₀` to `Y₁` and from `Y₁` to `Y₂` can be glued along `Y₁`, and the
  composite of their classes is the class of every cobordism obtained by gluing them;
* the identity of `Y` is the class of every cylinder over `Y`;
* the identities are units for the composition on both sides, and the composition is
  associative.

Gluing is defined only up to equivalence, which is why the composite is a field together with
the law that determines it. Every closed structured manifold has a cylinder, so the identities
are determined as well, and the structure has at most one term. For orientations it has one,
built from the gluing of oriented cobordisms.

See more: juhasz-tqft-via-surgery p.9
See more: kock-frobenius-algebras-2d-tqft-notes p.11

Convention: gluing is only defined up to equivalence, so the composite is a field with the law that it is the class of every gluing, and likewise the identity for cylinders; hence at most one term, and for orientations, the case of the source's lines, exactly one, `BackgroundStructure.orientationCategory`.
-/
structure CobordismCategory (B : BackgroundStructure.{u} d) where
  id : ∀ Y : ClosedStarManifold B.slice, B.CobordismClass Y Y
  comp : ∀ {Y₀ Y₁ Y₂ : ClosedStarManifold B.slice},
    B.CobordismClass Y₀ Y₁ → B.CobordismClass Y₁ Y₂ → B.CobordismClass Y₀ Y₂
  exists_isGluing : ∀ {Y₀ Y₁ Y₂ : ClosedStarManifold B.slice} (M₁ : B.Cobordism Y₀ Y₁)
    (M₂ : B.Cobordism Y₁ Y₂), ∃ M : B.Cobordism Y₀ Y₂, M₁.IsGluing M₂ M
  comp_toClass : ∀ {Y₀ Y₁ Y₂ : ClosedStarManifold B.slice} {M₁ : B.Cobordism Y₀ Y₁}
    {M₂ : B.Cobordism Y₁ Y₂} {M : B.Cobordism Y₀ Y₂}, M₁.IsGluing M₂ M →
    comp M₁.toClass M₂.toClass = M.toClass
  id_eq_toClass : ∀ {Y : ClosedStarManifold B.slice} {M : B.Cobordism Y Y}, M.IsCylinder →
    id Y = M.toClass
  id_comp : ∀ {Y₀ Y₁ : ClosedStarManifold B.slice} (f : B.CobordismClass Y₀ Y₁),
    comp (id Y₀) f = f
  comp_id : ∀ {Y₀ Y₁ : ClosedStarManifold B.slice} (f : B.CobordismClass Y₀ Y₁),
    comp f (id Y₁) = f
  assoc : ∀ {Y₀ Y₁ Y₂ Y₃ : ClosedStarManifold B.slice} (f : B.CobordismClass Y₀ Y₁)
    (g : B.CobordismClass Y₁ Y₂) (h : B.CobordismClass Y₂ Y₃),
    comp (comp f g) h = comp f (comp g h)

end BackgroundStructure
