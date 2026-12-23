/-
Fillings of X-surfaces by manifolds with coloured G-ribbon graphs.
-/
import Canon.AlgebraicTopology.HQFT.Basic
import Canon.FieldTheoryResults.SurgeryHQFT.RibbonGraph

/-!
# Fillings with coloured ribbon graphs

A filling is a compact oriented 3-manifold with a coloured ribbon graph inside and a map on the
complement of the graph; its boundary is an X-surface without marked points, the outgoing end.

## Main definitions

* `FieldTheoryResults.SurgeryHQFT.Filling`: fillings, and `Filling.surface`, their X-surfaces.
* `FieldTheoryResults.SurgeryHQFT.Filling.GraphImage`: a map carries the graph of a filling with its
  colouring into that of another.
-/

open Set CategoryTheory TensorCat DefectTQFT HQFT
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]

/-- A **filling with a coloured `G`-graph**: a morphism of the cobordism category with coloured
`G`-graphs from the empty surface to a surface without marked points.  It is a compact oriented
3-manifold whose boundary is the outgoing end, a ribbon graph in its interior, a map to the target
on the complement of the graph that sends the base points of the boundary to `x`, and a colouring
of the graph.

See more: turaev-virelizier-3-dimensional-homotopy p.20
See more: turaev-virelizier-3-dimensional-homotopy p.25
Convention: a representative, the map being given exactly; the manifold is recorded as a cobordism over a point with empty incoming end; smooth and small manifolds. -/
structure Filling (S : BraidedGCrossed k G C) (φ : FundamentalGroup.Concat X x ≃* G) where
  /-- The manifold with its pointed boundary. -/
  bare : XCobordism.{0} PUnit.{1} PUnit.unit 2
  isEmpty₀ : IsEmpty bare.base₀.M
  /-- The ribbon graph. -/
  graph : RibbonGraph bare.toCobordism
  /-- The map on the complement of the graph. -/
  map : C(↥graph.supportᶜ, X)
  map_basepoint : ∀ p ∈ bare.base₁.basepoints,
    ∀ h : bare.incl₁ p ∈ graph.supportᶜ, map ⟨bare.incl₁ p, h⟩ = x
  /-- The colouring of the graph. -/
  colouring : Colouring S φ graph map

namespace Filling

variable {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- The boundary of a filling misses its graph. -/
theorem incl₁_mem (P : Filling S φ) (m : P.bare.base₁.M) :
    P.bare.incl₁ m ∈ P.graph.supportᶜ := fun h =>
  disjoint_left.1 ((𝓡∂ (2 + 1)).disjoint_interior_boundary (M := P.bare.W))
    (P.graph.support_subset_interior h)
    (P.bare.range_union ▸ Or.inr (mem_range_self m))

/-- The X-surface that a filling fills. -/
def surface (P : Filling S φ) : XManifold.{0} X x 2 :=
  { P.bare.base₁ with
    charMap := P.map.comp
      ⟨fun m => ⟨P.bare.incl₁ m, P.incl₁_mem m⟩,
        P.bare.isClosedEmbedding₁.continuous.subtype_mk _⟩
    charMap_basepoint := fun p hp => P.map_basepoint p hp _ }

/-- An X-homeomorphism from the surface of a filling onto the incoming base of an X-cobordism,
seen over a point in place of the target, along which the two manifolds can be glued. -/
def attachIso (P : Filling S φ) (W : XCobordism.{0} X x 2)
    (f : P.surface.XHomeomorph W.xBase₀) :
    P.bare.xBase₁.XHomeomorph (W.map (ContinuousMap.const X PUnit.unit) rfl).xBase₀ :=
  ⟨f.toDiffeomorph, f.isPreserving, f.image_basepoints, fun _ => Subsingleton.elim _ _⟩

/-- The map `j` carries the graph of `P` with its map and colouring into that of `Q`: coupons
and arcs go to coupons and arcs with the same boxes, connections, tracks, colours and morphisms. -/
structure GraphImage (P Q : Filling S φ) (j : P.bare.W → Q.bare.W) where
  /-- The coupon of `Q` that is the image of a coupon. -/
  index : Fin P.graph.coupons → Fin Q.graph.coupons
  index_injective : Function.Injective index
  size_eq : ∀ c, P.graph.size c = Q.graph.size (index c)
  perm_eq : ∀ a : P.graph.Arc,
    Q.graph.perm ⟨index a.1, Fin.cast (size_eq a.1) a.2⟩ =
      ⟨index (P.graph.perm a).1, Fin.cast (size_eq _) (P.graph.perm a).2⟩
  coupon_eq : ∀ c, ∀ p ∈ box, Q.graph.coupon (index c) p = j (P.graph.coupon c p)
  arc_eq : ∀ a : P.graph.Arc, ∀ p ∈ box,
    Q.graph.arc ⟨index a.1, Fin.cast (size_eq a.1) a.2⟩ p = j (P.graph.arc a p)
  map_eq : ∀ w h h', Q.map ⟨j w, h'⟩ = P.map ⟨w, h⟩
  arcTrack_eq : ∀ (a : P.graph.Arc) s,
    Q.colouring.arcTrack ⟨index a.1, Fin.cast (size_eq a.1) a.2⟩ s = P.colouring.arcTrack a s
  couponTrack_eq : ∀ c s, Q.colouring.couponTrack (index c) s = P.colouring.couponTrack c s
  colour_eq : ∀ a : P.graph.Arc,
    Q.colouring.colour ⟨index a.1, Fin.cast (size_eq a.1) a.2⟩ = P.colouring.colour a
  hom_eq : ∀ c, ∃ h h', Q.colouring.hom (index c) = eqToHom h ≫ P.colouring.hom c ≫ eqToHom h'

end Filling

end FieldTheoryResults.SurgeryHQFT

end
