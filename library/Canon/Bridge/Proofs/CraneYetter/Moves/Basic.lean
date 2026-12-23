import Canon.Other.Proofs.Lemmas.Manifold.Bistellar.Move
import Canon.Other.Proofs.Lemmas.Manifold.Stellar.EdgeMove
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Algebra.Ring.Units

/-!
# Bistellar moves on the 4-simplices of a closed complex of dimension four

A closed complex of dimension four is described by the set `F` of the vertex sets of its
4-simplices, and an orientation by a sign on each of them, `+` for the increasing order of the
vertices. A bistellar move at disjoint sets `A` and `B` of six vertices in all exchanges the
4-simplices omitting a vertex of `B` for those omitting a vertex of `A`. Starring an edge `uv` at
a new vertex `w` replaces a 4-simplex at `uv` by the two in which `w` stands for `u` or for `v`.

## Main definitions

* `Canon.Pachner.IsGoodFacets`: tetrahedra in two 4-simplices, connected stars of edges and
  triangles, links of edges of Euler characteristic two.
* `Canon.Pachner.IsCoherent`: signs inducing opposite signs on common tetrahedra.
* `Canon.Pachner.CanMove`, `Canon.Pachner.SignedMove`: bistellar moves, with signs.
* `Canon.Pachner.starFacets`, `Canon.Pachner.starSign`: starring an edge.
* `Canon.Pachner.complexOf`: the complex of all subsets of the 4-simplices.
-/

namespace Canon.Pachner

variable {V : Type*}

section Sets

variable [DecidableEq V] (F : Finset (Finset V))

/-- The faces with `k` vertices. -/
def facesOfCard (k : ℕ) : Finset (Finset V) := F.biUnion (Finset.powersetCard k)

/-- The faces with `k` vertices that contain `e`. -/
def cofacesOfCard (e : Finset V) (k : ℕ) : Finset (Finset V) :=
  (facesOfCard F k).filter (e ⊆ ·)

/-- Two 4-simplices containing `e` are adjacent around it when they share a tetrahedron. -/
def StarAdj (e f g : Finset V) : Prop :=
  f ∈ F ∧ g ∈ F ∧ e ⊆ f ∧ e ⊆ g ∧ (f ∩ g).card = 4

/-- The 4-simplices of a closed complex in which the links of the edges are combinatorially
spheres of dimension two and those of the triangles are circles. -/
structure IsGoodFacets : Prop where
  /-- A 4-simplex has five vertices. -/
  card_eq : ∀ f ∈ F, f.card = 5
  /-- A tetrahedron lies in exactly two 4-simplices. -/
  tetrahedron : ∀ τ : Finset V, τ.card = 4 → ∀ f ∈ F, τ ⊆ f →
    (F.filter fun g => τ ⊆ g).card = 2
  /-- The 4-simplices around an edge or a triangle are connected through tetrahedra. -/
  star_connected : ∀ e : Finset V, e.card = 2 ∨ e.card = 3 → ∀ f ∈ F, ∀ g ∈ F, e ⊆ f → e ⊆ g →
    Relation.ReflTransGen (StarAdj F e) f g
  /-- The link of an edge has Euler characteristic two. -/
  euler : ∀ e : Finset V, e.card = 2 → ∀ f ∈ F, e ⊆ f →
    ((cofacesOfCard F e 3).card : ℤ) - (cofacesOfCard F e 4).card + (cofacesOfCard F e 5).card = 2

/-- The conditions under which the move at `A` and `B` is possible. -/
structure CanMove (A B : Finset V) : Prop where
  /-- The two sets are disjoint. -/
  disjoint : Disjoint A B
  /-- There are six vertices. -/
  card_eq : (A ∪ B).card = 6
  /-- The set `B` is not empty. -/
  nonempty : B.Nonempty
  /-- The 4-simplices to be removed are present. -/
  mem : ∀ b ∈ B, (A ∪ B).erase b ∈ F
  /-- The set `B` is not a face. -/
  not_face : ∀ f ∈ F, ¬ B ⊆ f

/-- The 4-simplices after starring the edge `uv` at `w`. -/
def starFacets (u v w : V) : Finset (Finset V) :=
  (F.filter fun f => ¬ {u, v} ⊆ f) ∪
    ((F.filter fun f => {u, v} ⊆ f).image fun f => insert w (f.erase u)) ∪
      (F.filter fun f => {u, v} ⊆ f).image fun f => insert w (f.erase v)

/-- The complex of all faces of the 4-simplices, with the empty one. -/
def complexOf : Set (Finset V) := {s | s = ∅ ∨ ∃ f ∈ F, s ⊆ f}

end Sets

section Signs

variable [LinearOrder V]

/-- The number of vertices of `f` before `a`. -/
def position (f : Finset V) (a : V) : ℕ := (f.filter (· < a)).card

/-- The sign that the signed 4-simplex `f` induces on its face opposite the vertex `a`. -/
def faceSign (σ : Finset V → ℤˣ) (f : Finset V) (a : V) : ℤˣ := σ f * (-1) ^ position f a

/-- Two signed 4-simplices induce opposite signs on a common tetrahedron. -/
def IsCoherent (F : Finset (Finset V)) (σ : Finset V → ℤˣ) : Prop :=
  ∀ (τ : Finset V) (a b : V), a ∉ τ → b ∉ τ → a ≠ b → insert a τ ∈ F → insert b τ ∈ F →
    faceSign σ (insert a τ) a = -faceSign σ (insert b τ) b

/-- A bistellar move of signed 4-simplices at sets `A`, `B` of which `A` has two or more vertices:
the removed and the added ones with their signs are the two halves of the boundary of a signed
5-simplex. -/
def SignedMove (p q : Finset (Finset V) × (Finset V → ℤˣ)) : Prop :=
  ∃ A B : Finset V, CanMove p.1 A B ∧ 2 ≤ A.card ∧ q.1 = Bistellar.flip p.1 A B ∧
    (∀ f ∈ p.1, f ∉ Bistellar.omitting A B → q.2 f = p.2 f) ∧
    ∃ c : ℤˣ, (∀ b ∈ B, p.2 ((A ∪ B).erase b) = c * (-1) ^ position (A ∪ B) b) ∧
      ∀ a ∈ A, q.2 ((A ∪ B).erase a) = -(c * (-1) ^ position (A ∪ B) a)

/-- The sign of `g` when its vertex `w` takes the place of the vertex `m` of the signed 4-simplex
on the other vertices of `g` and `m`. -/
def replaceSign (σ : Finset V → ℤˣ) (g : Finset V) (w m : V) : ℤˣ :=
  σ (insert m (g.erase w)) * (-1) ^ (position (insert m (g.erase w)) m + position g w)

/-- The signs after starring the edge `uv` at `w`: a 4-simplex at `w` is oriented as the one from
which it comes, with `w` in the place of `u` or of `v`. -/
def starSign (σ : Finset V → ℤˣ) (u v w : V) (g : Finset V) : ℤˣ :=
  if w ∈ g then replaceSign σ g w (if u ∈ g then v else u) else σ g

end Signs

end Canon.Pachner
