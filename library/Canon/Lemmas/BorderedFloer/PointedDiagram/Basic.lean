/-
Bordered pointed Heegaard diagrams on a surface with boundary, and surfaces with a disc filled in.
-/
import Canon.BorderedFloer.BorderedDiagram
import Canon.Lemmas.Jordan.Anticlockwise
import Canon.Surface.Basic
import Canon.TopManifold.Boundary

/-!
# Bordered pointed Heegaard diagrams

Lipshitz, Ozsváth and Thurston draw the bordered Heegaard diagrams of a three-manifold with torus
boundary on a compact surface with one boundary circle.  `BorderedFloer.IsBorderedDiagram` draws
them on the closed surface in which a disc fills in that circle.

## Main definitions

* `BorderedFloer.IsBorderedPointedDiagram`: the diagrams on the surface with boundary.
* `BorderedFloer.IsDiscFilling`: the closed surface in which a disc is filled in.
-/

open Set Topology
open scoped unitInterval

namespace BorderedFloer

variable {F : Type*} [TopologicalSpace F] {g : ℕ}

/-- A *bordered pointed Heegaard diagram* with two arcs on the surface `F`, as Lipshitz, Ozsváth and
Thurston define it.  The circle `u` is the boundary of `F`.  It starts at the base point `u 1` and
has the surface on its left, which orients `F`.

See more: lot-bordered-heegaard-floer p.37 -/
structure IsBorderedPointedDiagram (a : Fin g → Circle → F) (b : Fin (g + 1) → Circle → F)
    (c : Fin 2 → I → F) (u : Circle → F) : Prop where
  /-- The surface is compact and orientable, of genus `g + 1` with one boundary circle. -/
  isOfType : Surface.IsOfType F (g + 1) 1 0
  /-- The boundary is `u`. -/
  boundary : IsEmbedding u ∧ range u = TopManifold.boundary 2 F
  /-- The β-circles are disjoint circles in the interior. -/
  upper : (∀ j, IsEmbedding (b j) ∧ Disjoint (range (b j)) (range u)) ∧
    Pairwise fun j j' => Disjoint (range (b j)) (range (b j'))
  /-- The α-circles are disjoint circles in the interior. -/
  lower : (∀ i, IsEmbedding (a i) ∧ Disjoint (range (a i)) (range u)) ∧
    Pairwise fun i i' => Disjoint (range (a i)) (range (a i'))
  /-- The α-arcs are disjoint, miss the α-circles and meet the boundary in their ends. -/
  arcs : (∀ s, IsEmbedding (c s) ∧ (∀ t, c s t ∈ range u ↔ t = 0 ∨ t = 1) ∧
    ∀ i, Disjoint (range (a i)) (range (c s))) ∧ Disjoint (range (c 0)) (range (c 1))
  /-- They are transverse to the boundary: near it they are fibres of a collar. -/
  collar : ∃ κ : Circle × Ico (0 : ℝ) 1 → F, IsOpenEmbedding κ ∧ (∀ w, κ (w, 0) = u w) ∧
    ∀ s w r, κ (w, r) ∈ range (c s) ↔ u w ∈ range (c s)
  /-- The base point is off the arcs. -/
  basepoint : ∀ s, u 1 ∉ range (c s)
  /-- The β-circles cross the α-circles and the arcs transversely. -/
  transverse : ∀ y ∈ ((⋃ i, range (a i)) ∪ ⋃ s, range (c s)) ∩ ⋃ j, range (b j),
    ∃ k, Manifold3.IsCrossingChart univ ((⋃ i, range (a i)) ∪ ⋃ s, range (c s))
      (⋃ j, range (b j)) y k
  /-- The complements of the β-circles and of the α-curves are connected. -/
  connected : IsConnected (⋃ j, range (b j))ᶜ ∧
    IsConnected ((⋃ i, range (a i)) ∪ ⋃ s, range (c s))ᶜ

variable {M : Type*} [TopologicalSpace M]

/-- The map `f` fills in a disc: it carries the surface `F` onto what is left of the closed surface
`S` when the disc of radius one half of the chart `e` is taken out.  The boundary circle `u` runs
round this disc clockwise, so the surface is on its left. -/
structure IsDiscFilling (S : Set M) (e : OpenPartialHomeomorph S ℂ) (u : Circle → F)
    (f : F → M) : Prop where
  /-- The surface is embedded. -/
  isEmbedding : IsEmbedding f
  /-- It lies outside the disc. -/
  range_eq : range f = borderedSurface S e
  /-- Its boundary runs round the disc clockwise. -/
  exists_isTurn : ∃ ψ : Circle ≃ₜ Circle, Jordan.IsTurn ψ ∧
    ∀ w, f (u w) = ((e.symm (((ψ w)⁻¹ : Circle) / 2) : S) : M)

end BorderedFloer
