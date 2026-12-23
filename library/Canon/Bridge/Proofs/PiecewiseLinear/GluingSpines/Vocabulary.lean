/-
Vocabulary for triangulated special polyhedra inside triangulated 3-manifolds.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.DerivedBlocks
import Canon.Other.Proofs.Lemmas.Manifold.PL.LinkSurface
import Canon.Topology.PiecewiseLinear.SpecialPolyhedron

/-!
# Triangulated special polyhedra

The link graph of a vertex of a triangulated simple polyhedron is a circle, a theta graph or the
edge graph of a tetrahedron, up to subdivision, as the point is of the first, second or third
kind.  The singular set is the union of the edges in three triangles; the regions are the classes
of faces outside it, and the core of a region is made of the derived chains of its faces.

## Main definitions

* `Canon.GluingSpines.linkEdges`, `branchVertices`, `ArcAdj`, `arcEnds`, `IsSpineLink`: graphs.
* `Canon.GluingSpines.IsSpineComplex`, `singularSet`, `IsFullSingular`: the polyhedra.
* `Canon.GluingSpines.restrict`, `Bounds`: a full subcomplex and the classes around it.
* `Canon.GluingSpines.regionRim`, `coreTriangles`: cores of regions.
-/

noncomputable section

open Set Geometry
open Canon.Ends

namespace Canon.GluingSpines

variable {α : Type*} [DecidableEq α]

/-- The vertices of a graph at which the number of edges is not two. -/
def branchVertices (Γ : Finset (Finset α)) : Finset α :=
  (Γ.biUnion id).filter fun x ↦ (Γ.filter (x ∈ ·)).card ≠ 2

/-- Two edges that meet at a vertex in just two edges. -/
def ArcAdj (Γ : Finset (Finset α)) (e f : Finset α) : Prop :=
  e ∈ Γ ∧ f ∈ Γ ∧ ∃ x ∈ e, x ∈ f ∧ (Γ.filter (x ∈ ·)).card = 2

/-- The branch vertices at the ends of the arc of an edge. -/
def arcEnds (Γ : Finset (Finset α)) (e : Finset α) : Set α :=
  {x | x ∈ branchVertices Γ ∧ ∃ f, Relation.ReflTransGen (ArcAdj Γ) e f ∧ x ∈ f}

/-- A connected graph that is a subdivided circle, theta graph or tetrahedral graph, as `n` is
`0`, `2` or `4`: it has `n` branch vertices, of three edges each, each arc joins two different
ones and any two are joined by an arc. -/
structure IsSpineLink (Γ : Finset (Finset α)) (n : ℕ) : Prop where
  /-- The edges have two ends. -/
  card_eq : ∀ e ∈ Γ, e.card = 2
  /-- There is an edge. -/
  nonempty : Γ.Nonempty
  /-- The graph is connected. -/
  connected : ∀ e ∈ Γ, ∀ f ∈ Γ,
    Relation.ReflTransGen (fun a b ↦ a ∈ Γ ∧ b ∈ Γ ∧ (a ∩ b).Nonempty) e f
  /-- The number of branch vertices is one of three. -/
  count : n = 0 ∨ n = 2 ∨ n = 4
  /-- There are `n` branch vertices. -/
  card_branch : (branchVertices Γ).card = n
  /-- Branch vertices have three edges. -/
  branch_three : ∀ x ∈ branchVertices Γ, (Γ.filter (x ∈ ·)).card = 3
  /-- Each arc of a branched graph joins two different branch vertices. -/
  ends : n ≠ 0 → ∀ e ∈ Γ, ∃ a b, a ≠ b ∧ arcEnds Γ e = {a, b}
  /-- Any two branch vertices are joined by an arc. -/
  joined : ∀ a ∈ branchVertices Γ, ∀ b ∈ branchVertices Γ, a ≠ b →
    ∃ e ∈ Γ, arcEnds Γ e = {a, b}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E}

/-- The edges opposite a vertex in the triangles of a complex. -/
def linkEdges (hK : K.faces.Finite) (q : E) : Finset (Finset E) :=
  ((topFaces hK 2).filter (q ∈ ·)).image (·.erase q)

/-- The triangles on an edge. -/
def trianglesAt (hK : K.faces.Finite) (e : Finset E) : Finset (Finset E) :=
  (topFaces hK 2).filter (e ⊆ ·)

/-- A triangulated simple polyhedron: every face is in a triangle and the links of the vertices
are circles, theta graphs or tetrahedral graphs. -/
structure IsSpineComplex (K : SimplicialComplex ℝ E) : Prop where
  /-- There are finitely many faces. -/
  finite : K.faces.Finite
  /-- No face has more than three vertices. -/
  card_le : ∀ s ∈ K.faces, s.card ≤ 3
  /-- Every face is in a triangle. -/
  exists_triangle : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 3
  /-- The links are of the three forms. -/
  link : ∀ q, {q} ∈ K.faces → ∃ n, IsSpineLink (linkEdges finite q) n

/-- The union of the edges in three triangles. -/
def singularSet (hK : K.faces.Finite) : Set E :=
  ⋃ e ∈ {e ∈ K.faces | e.card = 2 ∧ (trianglesAt hK e).card = 3}, convexHull ℝ (e : Set E)

/-- A face with all vertices in the singular set is part of it. -/
def IsFullSingular (hK : K.faces.Finite) : Prop :=
  ∀ s ∈ K.faces, (∀ v ∈ s, v ∈ singularSet hK) →
    convexHull ℝ (s : Set E) ⊆ singularSet hK

/-- The subcomplex of the faces with all vertices in `A`. -/
def restrict (K : SimplicialComplex ℝ E) (A : Set E) : SimplicialComplex ℝ E where
  faces := {s | s ∈ K.faces ∧ ↑s ⊆ A}
  isRelLowerSet_faces := fun _ hs ↦ ⟨K.nonempty_of_mem_faces hs.1, fun _ hts ht ↦
    ⟨K.down_closed hs.1 hts ht, (Finset.coe_subset.2 hts).trans hs.2⟩⟩
  indep hs := K.indep hs.1
  inter_subset_convexHull hs ht := K.inter_subset_convexHull hs.1 ht.1

/-- A class of faces outside the subcomplex reaches the face `t`. -/
def Bounds (S : Set (Finset E)) (t : Finset E) : Prop :=
  ∃ σ ∈ S, t ⊆ σ

/-- The chains of the faces of a set that meet `A`: the rim of the core of a region. -/
def regionRim (K : SimplicialComplex ℝ E) (c : Finset E → E) (A : Set E)
    (R : Set (Finset E)) : Set E :=
  chainSet K c {σ ∈ R | ∃ v ∈ σ, v ∈ A}

open Classical in
/-- The derived triangles of the chains of faces of a set. -/
def coreTriangles (hK : K.faces.Finite) (c : Finset E → E) (R : Set (Finset E)) :
    Finset (Finset E) :=
  (hK.toFinset.powerset.filter fun C ↦ IsFaceChain K C ∧ C.card = 3 ∧ ↑C ⊆ R).image
    (Finset.image c)

end Canon.GluingSpines
