import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Order.Fin.Basic

/-!
# Oriented families of 4-simplices and elementary moves

An oriented family of 4-simplices is a finite set of injective quintuples of vertices, with each
quintuple all its even and none of its odd permutations. It is closed when every oriented
tetrahedron of it has exactly one coface with the opposite orientation. No order on the vertices
and no condition on links is involved.

An elementary move replaces, for six distinct vertices `w` and a set `S` of their positions, the
oriented faces of the 5-simplex `w` opposite to the positions outside `S`, with the sign
`(-1) ^ (i + 1)` at `i`, by those opposite to the positions in `S`, with the sign `(-1) ^ i`.

## Main definitions

* `CraneYetter.Bridge.Facets.IsClosed`: closed oriented families.
* `CraneYetter.Bridge.Facets.faces`: the increasing tuples of vertices in a family.
* `CraneYetter.Bridge.Facets.side`: the oriented faces of a 5-simplex at given positions.
* `CraneYetter.Bridge.Facets.move`: elementary moves.
-/

open Finset

namespace CraneYetter.Bridge.Facets

variable {V : Type*}

/-- A closed oriented family of 4-simplices. -/
structure IsClosed (P : Finset (Fin 5 → V)) : Prop where
  /-- The vertices of a simplex are distinct. -/
  injective : ∀ t ∈ P, Function.Injective t
  /-- An even permutation of an oriented simplex is one. -/
  comp_mem : ∀ t ∈ P, ∀ e : Equiv.Perm (Fin 5), Equiv.Perm.sign e = 1 → t ∘ e ∈ P
  /-- An odd permutation of an oriented simplex is none. -/
  comp_notMem : ∀ t ∈ P, ∀ e : Equiv.Perm (Fin 5), Equiv.Perm.sign e = -1 → t ∘ e ∉ P
  /-- Exactly one simplex induces the opposite orientation on a tetrahedron. -/
  existsUnique_opposite : ∀ t ∈ P, ∃! v, Fin.cons v (Fin.tail t ∘ Equiv.swap 0 1) ∈ P

section Faces

variable [LinearOrder V]

/-- The increasing `m`-tuples of vertices lying in one simplex of the family. -/
def faces (P : Finset (Fin 5 → V)) (m : ℕ) : Finset (Fin m → V) :=
  ((P ×ˢ (univ : Finset (Fin m → Fin 5))).image fun p => p.1 ∘ p.2).filter StrictMono

/-- An increasing tuple is a face if it is a tuple of vertices of one simplex. -/
theorem mem_faces {P : Finset (Fin 5 → V)} {m : ℕ} {q : Fin m → V} :
    q ∈ faces P m ↔ StrictMono q ∧ ∃ t ∈ P, ∃ u : Fin m → Fin 5, t ∘ u = q := by
  simp [faces, and_comm]

end Faces

section Moves

variable [DecidableEq V]

/-- The vertices of a family. -/
def verts (P : Finset (Fin 5 → V)) : Finset V :=
  P.biUnion fun t => univ.image t

/-- The oriented faces of the 5-simplex `w` opposite to the positions `i` in `S`, with the signs
`σ i`. -/
def side (w : Fin 6 → V) (S : Finset (Fin 6)) (σ : Fin 6 → ℤˣ) : Finset (Fin 5 → V) :=
  S.biUnion fun i => ((univ : Finset (Equiv.Perm (Fin 5))).filter fun e =>
    Equiv.Perm.sign e = σ i).image fun e : Equiv.Perm (Fin 5) => w ∘ i.succAbove ∘ e

/-- The faces that the move at `S` removes. -/
def oldSide (w : Fin 6 → V) (S : Finset (Fin 6)) : Finset (Fin 5 → V) :=
  side w Sᶜ fun i => (-1) ^ ((i : ℕ) + 1)

/-- The faces that the move at `S` inserts. -/
def newSide (w : Fin 6 → V) (S : Finset (Fin 6)) : Finset (Fin 5 → V) :=
  side w S fun i => (-1) ^ (i : ℕ)

/-- The family after the move at `S`. -/
def move (P : Finset (Fin 5 → V)) (w : Fin 6 → V) (S : Finset (Fin 6)) : Finset (Fin 5 → V) :=
  (P \ oldSide w S) ∪ newSide w S

/-- The move at `S` applies: the vertices are distinct, the removed faces belong to the family
and contain every simplex through the vertices at `S`, and no simplex goes through all the
vertices outside `S`. -/
structure CanMove (P : Finset (Fin 5 → V)) (w : Fin 6 → V) (S : Finset (Fin 6)) : Prop where
  /-- The six vertices are distinct. -/
  injective : Function.Injective w
  /-- Some position is in `S`. -/
  nonempty : S.Nonempty
  /-- Some position is outside `S`. -/
  nonempty_compl : Sᶜ.Nonempty
  /-- The removed faces belong to the family. -/
  oldSide_subset : oldSide w S ⊆ P
  /-- A simplex through the vertices at `S` is removed. -/
  mem_oldSide : ∀ t ∈ P, (∀ i ∈ S, w i ∈ Set.range t) → t ∈ oldSide w S
  /-- No simplex goes through all the vertices outside `S`. -/
  not_mem_range : ∀ t ∈ P, ∃ i ∈ Sᶜ, w i ∉ Set.range t

end Moves

end CraneYetter.Bridge.Facets
