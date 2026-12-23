import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Algebra.Group.Fin.Basic

/-!
# The Poincaré dual stratification of an ordered triangulation

For a complex `K` of dimension `n` with linearly ordered vertices, the stratification dual to `K`
lives on the barycentric subdivision: the open simplex spanned by the barycentres of a chain of
simplices lies on the dual cell of the least simplex of the chain.  The dual cell of a simplex of
dimension `j` has dimension `n - j`, and it is oriented so that, followed by that simplex with
the orientation of its vertex order, it gives the orientation of the manifold.

## Main definitions

* `DefectTQFT.barycentricSubdivision`: the complex of chains of faces.
* `DefectTQFT.dualCell`: the simplex whose dual cell contains the open simplex of a chain.
* `DefectTQFT.dualOrientation`: the orientation of a dual cell on its top simplices.
* `DefectTQFT.simplexBoundaryBall`, `DefectTQFT.simplexBoundaryOrientation`: the two sides of an
  oriented Pachner move inside the boundary of the simplex on `n + 2` vertices.
-/

namespace DefectTQFT

variable {V : Type*}

/-- The barycentric subdivision of an abstract simplicial complex: its vertices are the faces of
the complex and its simplices are the finite non-empty sets of faces that are totally ordered by
inclusion.  It is again an abstract simplicial complex, on the vertex type `Finset V`.

See more: standard textbooks
Convention: an abstract simplicial complex on `V` is a family of non-empty finite subsets of `V` closed under non-empty subsets, Mathlib's `PreAbstractSimplicialComplex`; points of `V` that lie in no face are not vertices. -/
def barycentricSubdivision (K : PreAbstractSimplicialComplex V) :
    PreAbstractSimplicialComplex (Finset V) where
  faces := {c | c.Nonempty ∧ (∀ s ∈ c, s ∈ K.faces) ∧
    IsChain (· ⊆ ·) (c : Set (Finset V))}
  isRelLowerSet_faces := by
    intro c hc
    exact ⟨hc.1, fun d hdc hd => ⟨hd, fun s hs => hc.2.1 s (hdc hs),
      hc.2.2.mono (Finset.coe_subset.2 hdc)⟩⟩

variable [DecidableEq V]

/-- The simplex whose dual cell contains the open simplex of the barycentric subdivision spanned
by `c`. The dual cell (or dual block) of a simplex `s` is the union of the open simplices spanned
by the chains of simplices whose least member is `s`, so this is the least member of the chain
`c`; it is computed as the intersection of the members.

Convention: the value on a family that is not a chain is the intersection of its members, and `∅` for the empty family; only chains of simplices occur in use.

See more: standard textbooks -/
def dualCell (c : Finset (Finset V)) : Finset V :=
  if h : c.Nonempty then c.inf' h id else ∅

variable [LinearOrder V]

/-- The vertices of a chain in the order in which they appear: those of the first simplex after
`t` in increasing order, then those new in the second, and so on. -/
def flagList (t : Finset V) : List (Finset V) → List V
  | [] => []
  | s :: l => (s \ t).sort (· ≤ ·) ++ flagList s l

/-- The number of pairs of entries of a list that stand in decreasing order. -/
def inversions : List V → ℕ
  | [] => 0
  | a :: l => l.countP (fun b => decide (b < a)) + inversions l

/-- The sign of a listing of a top simplex, from the signs of the increasing listings. -/
def listingSign (sign : Finset V → ℤˣ) (l : List V) : ℤˣ :=
  sign l.toFinset * (-1) ^ inversions l

/-- For signs `o` of listings, the sign of the flag `s₀, …, s_k`: with `j` the dimension of `s₀`,
`(-1)^(jk)` times the sign of the listing of the vertices in their order of appearance. -/
def flagSign (o : List V → ℤˣ) : List (Finset V) → ℤˣ
  | [] => 1
  | s :: l => (-1) ^ ((s.card - 1) * l.length) * o (flagList ∅ (s :: l))

/-- The orientation of the dual cell of `s₀` on its top simplex with corners at the barycentres of
`s₀, s₁, …, s_k`, listed by inclusion, in a manifold oriented by giving each top simplex a sign:
`1` exactly when the increasing order of its vertices agrees with the orientation.  If `j` is the
dimension of `s₀`, it is `(-1)^(jk)` times the sign, relative to that orientation, of the ordering
that lists the vertices of `s₀` increasingly and then the vertex gained at each step, so that the
stratum followed by the simplex `s₀` gives the orientation of the manifold.

Convention: the manifold's orientation enters as signs on top simplices with increasingly ordered vertices, so another ordering has that sign times its parity; the formula is meant for flags gaining one vertex per step up to a top simplex; on other lists the same formula is used, without meaning.

See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.41 -/
def dualOrientation (sign : Finset V → ℤˣ) (l : List (Finset V)) : ℤˣ :=
  flagSign (listingSign sign) l

/-- The side of a Pachner move inside the boundary of the simplex on the vertices
`0, …, n + 1` given by a set `S` of its facets, as a simplicial complex: the facets that omit a
member of `S`, with all their faces.  The move exchanges the side of `S` and the side of the
complement of `S`.

See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.43
Convention: the simplicial complex is given abstractly, as the non-empty sets of vertices that span its simplices (Mathlib's `PreAbstractSimplicialComplex`). -/
def simplexBoundaryBall (n : ℕ) (S : Finset (Fin (n + 2))) :
    PreAbstractSimplicialComplex (Fin (n + 2)) where
  faces := {s | s.Nonempty ∧ ∃ i ∈ S, i ∉ s}
  isRelLowerSet_faces := by
    rintro s ⟨hs, i, hi, his⟩
    exact ⟨hs, fun t hts ht => ⟨ht, i, hi, fun h => his (hts h)⟩⟩

/-- The orientation that the sign `ε` of the simplex on `0, …, n + 1` induces on its boundary, on
orderings `l` of facets: the facet that omits `i`, in increasing order, has sign `ε * (-1)^i`.

Convention: the induced orientation puts the outward normal first, so the facet omitting `i`, listed increasingly, has the sign `ε * (-1)^i`; the facet's other orderings follow by the parity of the permutation; lists that do not list a facet get the same formula, which has no meaning for them.

See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.43 -/
def simplexBoundaryOrientation (n : ℕ) (ε : ℤˣ) (l : List (Fin (n + 2))) : ℤˣ :=
  ε * (-1) ^ ((∑ i ∈ Finset.univ \ l.toFinset, (i : ℕ)) + inversions l)

end DefectTQFT
