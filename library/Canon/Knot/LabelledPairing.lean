/-
Sphere faces, types and pairings of labelled intersection graphs.
-/
import Canon.Knot.LabelledGraph
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Pairs of labelled graphs and represented types

The arcs in which two punctured spheres meet are at the same time the edges of a graph on either
sphere. A type is a pattern of signs on the intervals between consecutive labels of the first
graph; a face of that graph represents it when the face is a disc all of whose corners show the
same sign after the type has been read with the signs of the vertices.

## Main definitions

* `Knot.LabelledGraph.boundaryStep`: from a corner to the next one along the boundary of its face.
* `Knot.LabelledGraph.faceEuler`: the Euler characteristic of a planar face.
* `Knot.LabelledGraph.IsSphereFaceMap`: the faces of a graph on a sphere.
* `Knot.LabelledGraph.Pairing`: two labelled graphs with the same edges.
* `Knot.LabelledGraph.IsRepresentedBy`: a face represents a type.
-/

namespace Knot.LabelledGraph

variable {V W F : Type*} {m n : ℕ}

/-- The endpoint followed counterclockwise by a given corner, as a bijection from corners to
endpoints. -/
def cornerEndpoint (Γ : LabelledGraph V m) : Equiv.Perm (V × ZMod m) where
  toFun c := (c.1, if Γ.vertexSign c.1 = 1 then c.2 else c.2 + 1)
  invFun := Γ.ccwCorner
  left_inv c := by by_cases h : Γ.vertexSign c.1 = 1 <;> simp [ccwCorner, h]
  right_inv d := by by_cases h : Γ.vertexSign d.1 = 1 <;> simp [ccwCorner, h]

/-- The corner that precedes an endpoint counterclockwise, as a bijection from endpoints to
corners. -/
def precedingCorner (Γ : LabelledGraph V m) : Equiv.Perm (V × ZMod m) where
  toFun := Γ.cwCorner
  invFun c := (c.1, if Γ.vertexSign c.1 = 1 then c.2 + 1 else c.2)
  left_inv d := by by_cases h : Γ.vertexSign d.1 = 1 <;> simp [cwCorner, h]
  right_inv c := by by_cases h : Γ.vertexSign c.1 = 1 <;> simp [cwCorner, h]

/-- The step *along the boundary of a face*: from a corner along the edge that starts there to the
corner at the other end of that edge on the same side.

See more: Gordon, Combinatorial methods in Dehn surgery, arXiv:math/9704223, Sections 2-4 (after Culler,
Gordon, Luecke and Shalen, 1987); Colin de Verdière, Computational topology of graphs on surfaces,
arXiv:1702.05358; Bonk, Hlushchanka and Iseli, Eliminating Thurston obstructions and controlling
dynamics on curves, arXiv:2105.06938
Convention: the face lies to the left of the edge seen from the corner at which the step starts. -/
def boundaryStep (Γ : LabelledGraph V m) : Equiv.Perm (V × ZMod m) :=
  Γ.cornerEndpoint.trans (Γ.partner.trans Γ.precedingCorner)

/-- The *boundary walks of a face*: the cycles of `boundaryStep` through its corners, each given
by the set of its corners. -/
def boundaryWalks (Γ : LabelledGraph V m) (face : V × ZMod m → F) (f : F) :
    Set (Set (V × ZMod m)) :=
  (fun c => {c' | Γ.boundaryStep.SameCycle c c'}) '' (face ⁻¹' {f})

/-- The *Euler characteristic of a face* of a graph in a planar surface: two less the number of
boundary walks of the face, so one for a disc and zero for an annulus.

See more: Culler, Gordon, Luecke and Shalen, Dehn surgery on knots (1987), Section 2.5
Convention: a face is an open piece of the sphere, so it has genus zero and one boundary circle for each of its walks; a face with infinitely many walks gets the value two, and the uses have finitely many corners. -/
noncomputable def faceEuler (Γ : LabelledGraph V m) (face : V × ZMod m → F) (f : F) : ℤ :=
  2 - (Γ.boundaryWalks face f).ncard

/-- The map `face` gives the *faces of a labelled graph on the sphere*: there are finitely many
corners, each has a face and each face a corner, the two corners on one side of an edge lie in one
face, the faces are joined across the edges, and the number of vertices less that of edges plus
the Euler characteristics of the faces is two.

See more: Culler, Gordon, Luecke and Shalen, Dehn surgery on knots (1987), Section 2.5
Convention: the sphere is recorded by the faces of the corners alone; with the faces joined across the edges the formula forces genus zero on every component and a tree of components and faces; the formula is written doubled, with the number of endpoints in place of twice the number of edges. -/
structure IsSphereFaceMap (Γ : LabelledGraph V m) [Fintype F] (face : V × ZMod m → F) : Prop where
  finite : Finite (V × ZMod m)
  isFaceMap : Γ.IsFaceMap face
  surjective : Function.Surjective face
  connected : ∀ c c', Γ.SameRegion face ∅ (face c) (face c')
  euler_formula :
    2 * (Nat.card V : ℤ) - Nat.card (V × ZMod m) + 2 * ∑ f, Γ.faceEuler face f = 4

/-- A face *represents* the type `τ`, a sign for each interval between consecutive labels, when it
is a disc, with one boundary walk, at all of whose corners the sign of the vertex times the sign
of the interval is the same.

See more: Culler, Gordon, Luecke and Shalen, Dehn surgery on knots (1987), Section 2.5
Convention: the interval from the label i to i + 1 has the index i; a type and its negative are represented by the same faces; the graph is in a planar surface, where a face with one walk is a disc. -/
def IsRepresentedBy (Γ : LabelledGraph V m) (face : V × ZMod m → F) (τ : ZMod m → ℤˣ) (f : F) :
    Prop :=
  Γ.faceEuler face f = 1 ∧ ∀ c c', face c = f → face c' = f →
    Γ.vertexSign c.1 * τ c.2 = Γ.vertexSign c'.1 * τ c'.2

/-- A *pairing* of two labelled intersection graphs: their edges are the same, so their endpoints
correspond compatibly with the edges, and each graph labels the other. The endpoints at one
position around the vertices of either graph all lie at one vertex of the other, which is the
label of that position and whose sign is the sign of the label. On either side the labels repeat
after a shift and only then.

See more: Gordon, Combinatorial methods in Dehn surgery, arXiv:math/9704223, Sections 2-4 (after Culler,
Gordon, Luecke and Shalen, 1987); Colin de Verdière, Computational topology of graphs on surfaces,
arXiv:1702.05358; Bonk, Hlushchanka and Iseli, Eliminating Thurston obstructions and controlling
dynamics on curves, arXiv:2105.06938
Convention: positions around a vertex may carry each vertex of the other graph several times, once for each crossing of their boundary circles, at the translates by multiples of the shift. -/
structure Pairing (Γ : LabelledGraph V m) (Γ' : LabelledGraph W n) where
  /-- An endpoint of the first graph as an endpoint of the second. -/
  endpoint : V × ZMod m ≃ W × ZMod n
  endpoint_partner : ∀ d, endpoint (Γ.partner d) = Γ'.partner (endpoint d)
  /-- The vertex of the second graph that labels a position of the first. -/
  label : ZMod m → W
  fst_endpoint : ∀ d, (endpoint d).1 = label d.2
  vertexSign_label : ∀ i, Γ'.vertexSign (label i) = Γ.labelSign i
  /-- The number of positions after which the labels repeat. -/
  shift : ZMod m
  periodic_label : Function.Periodic label shift
  exists_nsmul_of_label_eq : ∀ i j, label i = label j → ∃ k : ℕ, j = i + k • shift
  /-- The vertex of the first graph that labels a position of the second. -/
  label' : ZMod n → V
  fst_endpoint_symm : ∀ d, (endpoint.symm d).1 = label' d.2
  vertexSign_label' : ∀ j, Γ.vertexSign (label' j) = Γ'.labelSign j
  /-- The number of positions after which the labels of the second graph repeat. -/
  shift' : ZMod n
  periodic_label' : Function.Periodic label' shift'
  exists_nsmul_of_label'_eq : ∀ i j, label' i = label' j → ∃ k : ℕ, j = i + k • shift'

end Knot.LabelledGraph
