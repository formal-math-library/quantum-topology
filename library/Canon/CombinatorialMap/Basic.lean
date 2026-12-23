import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Combinatorial maps

A cell decomposition of a closed oriented surface is recorded, up to homeomorphism, by a finite
graph together with the cyclic order in which the ends of the edges leave each vertex. The ends
of the edges are called darts. Two permutations of the darts carry all the information: `rot`
turns a dart to the next one around its vertex, and `flip` exchanges the two ends of an edge. The
faces are then the closed paths that turn as far left as possible at each vertex, and the surface
is recovered by gluing a disc along each of them.

## Main definitions

* `CombinatorialMapB D V E F`: a combinatorial map with darts `D`, vertices `V`, edges `E` and
  faces `F`.
* `CombinatorialMapB.dual`: the dual map, whose vertices are the faces of the given one.
* `CombinatorialMapB.HasGenus`: the surface of the map is connected of a given genus.
* `CombinatorialMapB.IsPath`: edge paths between two vertices.
-/

/-- A combinatorial map (a fat graph, or graph with a rotation system) with finite set of darts
`D`, vertices `V`, edges `E` and faces `F`: the combinatorial form of a cell decomposition of a
closed oriented surface. A dart is an end of an edge. The permutation `rot` sends a dart to the
next dart at the same vertex in the cyclic order given by the orientation, and `flip` sends a dart
to the other end of its edge, so it is an involution without fixed points. Each dart `d` has a
vertex `vert d`, an edge `edge d` and a face `face d`; the darts at one vertex form one cycle of
`rot`, the darts of one edge are its two ends, and the darts of one face form one cycle of
`rot⁻¹ * flip`, which runs along the edge of a dart and then takes the sharpest turn to the left.
Loops, multiple edges, vertices of any valence and edges with the same face on both sides are
allowed. Connectedness is not required here.

See more: chekhov-fock-quantum-teichmuller p.2
Convention: the face of a dart lies to its left, so the darts of a face are a cycle of rot⁻¹ * flip; cells are named by the types V, E, F rather than taken to be the cycles themselves, and every cell carries a dart. -/
structure CombinatorialMapB (D V E F : Type*) [Finite D] where
  /-- The next dart at the same vertex. -/
  rot : Equiv.Perm D
  /-- The other end of the same edge. -/
  flip : Equiv.Perm D
  /-- The vertex at which a dart starts. -/
  vert : D → V
  /-- The edge of which a dart is an end. -/
  edge : D → E
  /-- The face to the left of a dart. -/
  face : D → F
  flip_flip : ∀ d, flip (flip d) = d
  flip_ne : ∀ d, flip d ≠ d
  vert_surjective : Function.Surjective vert
  edge_surjective : Function.Surjective edge
  face_surjective : Function.Surjective face
  vert_eq_iff : ∀ d d', vert d = vert d' ↔ rot.SameCycle d d'
  edge_eq_iff : ∀ d d', edge d = edge d' ↔ d' = d ∨ d' = flip d
  face_eq_iff : ∀ d d', face d = face d' ↔ (rot⁻¹ * flip).SameCycle d d'

namespace CombinatorialMapB

variable {D V E F : Type*} [Finite D]

/-- The dual of a combinatorial map, drawn on the same oriented surface: the map with the same
darts and edges whose vertices are the faces of the given map and whose faces are its vertices.
The dart `d` of the dual map leaves the face on the left of `d` and crosses the edge of `d`, so
each edge of the dual map joins the two faces on either side of the edge. Its rotation
`rot⁻¹ * flip` turns a dart to the next one along the boundary of its face, which is the next one
around the centre of the face in the sense of the orientation, and the face on its left is the
vertex at which the edge of `d` ends. The dual of the dual map is the given map with each dart
renamed to the other end of its edge.

See more: chekhov-fock-quantum-teichmuller p.2
Convention: the dual map lies on the same surface with the same orientation, and its dart d leaves the face on the left of d; so its rotation is rot⁻¹ * flip, the walk around a face, and the face of d in the dual map is the vertex of flip d. -/
def dual (M : CombinatorialMapB D V E F) : CombinatorialMapB D F E V where
  rot := M.rot⁻¹ * M.flip
  flip := M.flip
  vert := M.face
  edge := M.edge
  face := fun d => M.vert (M.flip d)
  flip_flip := M.flip_flip
  flip_ne := M.flip_ne
  vert_surjective := M.face_surjective
  edge_surjective := M.edge_surjective
  face_surjective := fun v => by
    obtain ⟨d, rfl⟩ := M.vert_surjective v
    exact ⟨M.flip d, congrArg M.vert (M.flip_flip d)⟩
  vert_eq_iff := M.face_eq_iff
  edge_eq_iff := M.edge_eq_iff
  face_eq_iff d d' := by
    have h : (M.rot⁻¹ * M.flip)⁻¹ * M.flip = M.flip * M.rot * M.flip⁻¹ := by
      have h1 : M.flip⁻¹ = M.flip := by
        ext x
        rw [Equiv.Perm.inv_eq_iff_eq]
        exact (M.flip_flip x).symm
      rw [mul_inv_rev, inv_inv, h1]
    rw [M.vert_eq_iff, h, Equiv.Perm.sameCycle_conj]
    have h2 : M.flip⁻¹ d = M.flip d := by
      rw [Equiv.Perm.inv_eq_iff_eq]
      exact (M.flip_flip d).symm
    have h3 : M.flip⁻¹ d' = M.flip d' := by
      rw [Equiv.Perm.inv_eq_iff_eq]
      exact (M.flip_flip d').symm
    rw [h2, h3]

/-- A combinatorial map has genus `g` when it is the cell decomposition of a closed connected
oriented surface of genus `g`: it has a dart, any dart is carried to any other by the group
generated by `rot` and `flip`, and its Euler characteristic, the number of vertices minus the
number of edges plus the number of faces, is `2 - 2 g`.

See more: standard textbooks
Convention: the genus is read off the Euler characteristic V - E + F = 2 - 2g; a surface of genus g is connected and not empty. -/
def HasGenus (M : CombinatorialMapB D V E F) (g : ℕ) : Prop :=
  Nonempty D ∧ (∀ d d' : D, ∃ s ∈ Subgroup.closure {M.rot, M.flip}, s d = d') ∧
    (Nat.card V : ℤ) - Nat.card E + Nat.card F = 2 - 2 * g

/-- Edge paths of a combinatorial map: `M.IsPath γ u w` says that the list of darts `γ` is a path
in the graph from the vertex `u` to the vertex `w`. The first dart starts at `u`, each further dart
starts at the vertex where the edge of the previous dart ends, and the edge of the last dart ends
at `w`. The empty list is the path of length zero at `u = w`. Vertices and edges may be repeated.

See more: standard textbooks -/
def IsPath (M : CombinatorialMapB D V E F) : List D → V → V → Prop
  | [], u, w => u = w
  | d :: γ, u, w => M.vert d = u ∧ IsPath M γ (M.vert (M.flip d)) w

/-- Whether a list of darts is an edge path between two given vertices can be decided, when
equality of vertices can. -/
instance IsPath.decidable [DecidableEq V] (M : CombinatorialMapB D V E F) :
    ∀ (γ : List D) (u w : V), Decidable (M.IsPath γ u w)
  | [], u, w => inferInstanceAs (Decidable (u = w))
  | _ :: γ, _, _ =>
    haveI : ∀ u' w', Decidable (M.IsPath γ u' w') := IsPath.decidable M γ
    inferInstanceAs (Decidable (_ ∧ _))

end CombinatorialMapB
