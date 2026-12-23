import Mathlib.Data.Set.Finite.Basic

/-!
# Finite simplicial complexes

A finite simplicial complex on a finite vertex set `V`, in the combinatorial sense: a family of
subsets of `V`, the simplices, that contains every subset of each of its members and every
one-element set.
-/

/-- A finite simplicial complex with vertex set the finite type `V`: a collection `simplices` of
subsets of `V` such that every subset of a simplex is a simplex and every one-element set `{v}`
is a simplex. Subsets are not required to be non-empty, so the empty set is a simplex as soon as
`V` has a point.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.59 -/
structure FiniteSimplicialComplex (V : Type*) [Finite V] where
  /-- The simplices: a collection of subsets of the vertex set. -/
  simplices : Set (Set V)
  /-- A subset of a simplex is a simplex. -/
  subset_mem : ∀ ⦃σ τ : Set V⦄, σ ∈ simplices → τ ⊆ σ → τ ∈ simplices
  /-- Each vertex spans a simplex. -/
  singleton_mem : ∀ v : V, {v} ∈ simplices
