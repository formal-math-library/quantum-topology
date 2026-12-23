/-
Surgery diagrams for fundamental shadow links.
-/
import Canon.Lemmas.Topology.FundamentalShadowLink.Squeeze
import Canon.Lemmas.Topology.TubeSurgery

/-!
# Surgery diagrams

The source presents a fundamental shadow link by a surgery diagram.  A 4-valent graph is embedded in
the 3-sphere, and a maximal subtree is chosen.  Each vertex becomes six strands, one for each pair
of its four ends, and each edge a 3-braid.  The braids on the edges off the tree are encircled by
meridians with the framing `0`, on which the surgery is done.

## Main definitions

* `Checks.ShadowLinkGraph D`: an embedding of the graph of `D`, with a maximal subtree.
* `Checks.ShadowLinkDiagram D`: a surgery diagram for this graph and the permutations of strands on
  its edges.
* `Checks.ShadowLinkDiagram.link`: the six strands at the vertices with the braids.
* `Checks.ShadowLinkDiagram.meridian`: the circles around the braids off the tree.
* `Checks.ShadowLinkDiagram.Surgery`, `Checks.ShadowLinkDiagram.surgeryLink`: the 3-manifold that
  the surgery gives, with the link in it.
-/

noncomputable section

open Metric Set

open FundamentalShadowLink (Block permBlock slab)

open scoped unitInterval

namespace Checks

variable {g : ℕ}

/-- An embedding in the 3-sphere of the graph of `D` with a maximal subtree, thickened to balls and
tubes.  Edges are named by the first of their two ends. -/
structure ShadowLinkGraph (D : FundamentalShadowLink g) where
  /-- The ends of the edges of a maximal subtree. -/
  tree : Set (Fin g × Fin 4)
  /-- An edge belongs to the tree with both its ends. -/
  partner_mem : ∀ e ∈ tree, D.partner e ∈ tree
  /-- The tree has one edge less than vertices. -/
  ncard_tree : tree.ncard + 2 = 2 * g
  /-- It joins all vertices. -/
  connected : ∀ v w,
    Relation.ReflTransGen (fun x y => ∃ i, (x, i) ∈ tree ∧ (D.partner (x, i)).1 = y) v w
  /-- A ball at each vertex, in the shape of a tetrahedron with truncated corners, which point along
  the edges of the graph. -/
  ball : C(Fin g × Block, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
  injective_ball : Function.Injective ball
  /-- A tube along each edge, a disc times an interval. -/
  tube : C(D.ShadowEdge × closedBall (0 : ℂ) 1 × I, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
  injective_tube : Function.Injective tube
  /-- The coordinates of the disc on a triangle. -/
  disc : stdSimplex ℝ (Fin 3) ≃ₜ closedBall (0 : ℂ) 1
  norm_disc_eq_one_iff : ∀ w, ‖(disc w : ℂ)‖ = 1 ↔ ∃ k, w.1 k = 0
  /-- The corner at the first end of an edge, followed by the others as on the triangle. -/
  start : D.ShadowEdge → Equiv.Perm (Fin 4)
  start_zero : ∀ e, start e 0 = e.1.2
  /-- The corner at the second end, followed by the others. -/
  stop : D.ShadowEdge → Equiv.Perm (Fin 4)
  stop_zero : ∀ e, stop e 0 = (D.partner e.1).2
  /-- A tube starts at the triangle where the corner of the first end is cut off. -/
  tube_zero : ∀ e w, tube (e, disc w, 0) = ball (e.1.1, permBlock (start e) (slab 1 w))
  /-- It stops at the triangle of the second end. -/
  tube_one : ∀ e w,
    tube (e, disc w, 1) = ball ((D.partner e.1).1, permBlock (stop e) (slab 1 w))
  /-- Otherwise it avoids the balls. -/
  eq_of_tube_eq_ball : ∀ e z t x, tube (e, z, t) = ball x → t = 0 ∨ t = 1
  /-- Whether the ball at a vertex is a mirror image of the tetrahedron. -/
  mirror : Fin g → Bool
  /-- The orientations agree along the tubes.  As the sphere is orientable, every embedding has this
  property for a suitable `mirror`. -/
  sign_eq_iff : ∀ e, Equiv.Perm.sign (start e) = Equiv.Perm.sign (stop e) ↔
    mirror e.1.1 ≠ mirror (D.partner e.1).1

namespace ShadowLinkGraph

variable {D : FundamentalShadowLink g} (G : ShadowLinkGraph D)

/-- The balls with the tubes along the tree. -/
def treePart : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  range G.ball ∪ G.tube '' {x | x.1.1 ∈ G.tree}

/-- Its boundary: the faces of the tetrahedra, the triangles at the other edges and the walls of the
tubes. -/
def treeBoundary : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  G.ball '' {x | (∃ k, x.2.1 k = 0) ∨ ∃ i, (x.1, i) ∉ G.tree ∧ x.2.1 i = 2 / 3} ∪
    G.tube '' {x | x.1.1 ∈ G.tree ∧ ‖(x.2.1 : ℂ)‖ = 1}

end ShadowLinkGraph

/-- A surgery diagram for the graph of `D` and the permutations of strands on its edges. -/
structure ShadowLinkDiagram (D : FundamentalShadowLink g) extends ShadowLinkGraph D where
  /-- A reflection in the boundary of `treePart` exchanges this part of the sphere with the rest.
  By Alexander's theorem, every tame tree in the sphere has such a reflection. -/
  reflection : C(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
  reflection_reflection : ∀ s, reflection (reflection s) = s
  mem_or_reflection_mem : ∀ s,
    s ∈ toShadowLinkGraph.treePart ∨ reflection s ∈ toShadowLinkGraph.treePart
  reflection_eq_iff : ∀ s ∈ toShadowLinkGraph.treePart, ∀ s' ∈ toShadowLinkGraph.treePart,
    reflection s = s' ↔ s = s' ∧ s ∈ toShadowLinkGraph.treeBoundary
  /-- The 3-braid in a tube. -/
  braid : D.ShadowEdge → Fin 3 → C(I, closedBall (0 : ℂ) 1)
  injective_braid : ∀ e t, Function.Injective fun k => braid e k t
  /-- The strands leave room for a circle around them. -/
  norm_braid_le : ∀ e k t, ‖(braid e k t : ℂ)‖ ≤ TubeSurgery.waist t
  /-- They start where the strands at the first vertex end. -/
  braid_zero : ∀ e k, braid e k 0 = disc (stdSimplex.vertex k)
  /-- They stop at the strands at the second vertex that `D` prescribes. -/
  braid_one : ∀ e k l, D.gluing e.1 (start e k.succ) = stop e l.succ →
    braid e k 1 = disc (stdSimplex.vertex l)

namespace ShadowLinkDiagram

variable {D : FundamentalShadowLink g} (R : ShadowLinkDiagram D)

/-- The link of the diagram: the edges of the tetrahedra, six strands at each vertex, and the
strands of the braids. -/
def link : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  R.ball '' {x | ∃ i j, i ≠ j ∧ x.2.1 i = 0 ∧ x.2.1 j = 0} ∪
    {x | ∃ e k t, R.tube (e, R.braid e k t, t) = x}

/-- The tubes along the edges off the tree. -/
def outerTube : C({e : D.ShadowEdge // e.1 ∉ R.tree} × closedBall (0 : ℂ) 1 × I,
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  R.tube.comp ⟨fun x => (x.1.1, x.2), by fun_prop⟩

theorem injective_outerTube : Function.Injective R.outerTube := fun x y h => by
  obtain ⟨h1, h2⟩ := Prod.mk.inj (R.injective_tube h)
  exact Prod.ext (Subtype.ext h1) h2

/-- The circles around the braids off the tree, with solid tori as neighbourhoods: at the middle of
a tube the circle has the radius `3/4`. -/
def meridian : C({e : D.ShadowEdge // e.1 ∉ R.tree} × Circle × closedBall (0 : ℂ) 1,
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  TubeSurgery.meridianTube (.id _) R.outerTube

theorem injective_meridian : Function.Injective R.meridian :=
  TubeSurgery.meridianTube_injective Function.injective_id R.injective_outerTube

/-- Each circle has a parallel that bounds a section across its tube.  So the circle goes once
around the braid, and this parallel has the framing `0`. -/
theorem meridian_eq_tube (e : {e : D.ShadowEdge // e.1 ∉ R.tree}) (w : Circle)
    {z ζ : closedBall (0 : ℂ) 1} (hz : (z : ℂ) = 5 / 8 * w) (hζ : (ζ : ℂ) = -1) :
    R.meridian (e, w, ζ) = R.tube (e.1, z, ⟨1 / 2, by norm_num, by norm_num⟩) := by
  refine congrArg (fun y => R.tube (e.1, y)) (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
  · change (TubeSurgery.radius (ζ / 2) : ℂ) * w = z
    rw [hz, hζ]
    norm_num [TubeSurgery.radius]
  · change TubeSurgery.place (ζ / 2) = 1 / 2
    rw [hζ]
    norm_num [TubeSurgery.place]

/-- The 3-manifold of the diagram: surgery on the circles, with the framing `0`. -/
abbrev Surgery : Type :=
  DehnFilling (LinkTubularNeighborhood.surgeryGluing R.meridian R.injective_meridian fun _ => 1)

/-- **The link of the diagram** in this 3-manifold. -/
def surgeryLink : Set R.Surgery :=
  DehnFilling.ofSpace _ '' {x | x.1 ∈ R.link}

end ShadowLinkDiagram

end Checks
