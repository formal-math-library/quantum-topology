import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Combinatorics.Quiver.Basic
import Mathlib.Data.ENat.Basic
import Mathlib.Data.List.Infix
import Mathlib.LinearAlgebra.Dimension.Finrank

namespace FreeMonoid

variable {α : Type*}

/-- The word set `W_λ`: the words `w` in the free monoid on `α` such that, for every letter `p`,
every run `p^k` of consecutive letters `p` occurring in `w` has length `k ≤ λ(p)`; `λ(p) = ⊤`
imposes no bound and `λ(p) = 0` forbids the letter `p`. The empty word always lies in `W_λ`.
See more: Jones, Planar algebras I, §3.1, unnumbered (setup before Definition 3.1.4), p. 71.
Catalogue: qt-def-the-word-set-w. -/
def runBounded (bound : α → ℕ∞) : Set (FreeMonoid α) :=
  {w | ∀ (p : α) (k : ℕ), List.replicate k p <:+: w.toList → (k : ℕ∞) ≤ bound p}

/-- Membership in `W_λ` unfolded: every run `p^k` occurring in `w` has `k ≤ λ(p)`.
See more: Jones, Planar algebras I, §3.1, unnumbered (setup before Definition 3.1.4), p. 71.
Catalogue: qt-def-the-word-set-w. -/
@[simp]
theorem mem_runBounded (bound : α → ℕ∞) (w : FreeMonoid α) :
    w ∈ runBounded bound ↔
      ∀ (p : α) (k : ℕ), List.replicate k p <:+: w.toList → (k : ℕ∞) ≤ bound p :=
  Iff.rfl

/-- The vertices of the graph `Γ_{A,λ}` with edge multiplicities `n : α → ℕ`: the words of
`W_λ`. The quiver structure (`FreeMonoid.WordGraph.instQuiver`) puts `n_p` arrows `w ⟶ w p`.
The vertices follow Jones, Definition 3.1.4, p. 71. The source's edge condition names a set
`W_f` that is not defined there, and its edges carry no direction: how both are read is
explained at `FreeMonoid.WordGraph.instQuiver`.
See more: Jones, Planar algebras I, Definition 3.1.4, p. 71.
Catalogue: qt-def-the-graph-a. -/
@[ext]
structure WordGraph (mult : α → ℕ) (bound : α → ℕ∞) where
  /-- The word of `W_λ` at this vertex. -/
  word : FreeMonoid α
  /-- The word lies in `W_λ`. -/
  mem : word ∈ runBounded bound

namespace WordGraph

variable (mult : α → ℕ) (bound : α → ℕ∞)

/-- The edges of `Γ_{A,λ}`, oriented away from the root: an arrow `v ⟶ w` is a letter `p` with
one of `n_p` labels, such that `w = v p`; so there are exactly `n_p` arrows from `v` to `v p`
when both lie in `W_λ`, and none between other pairs of vertices.
Two readings of Jones, Definition 3.1.4, p. 71 are made here. (1) The source does not define a
set `W_f` (its word set is `W_λ`, defined in the sentence before the definition) and it writes a
union sign between the two words; the condition is read as: both `w` and `wp` lie in `W_λ`,
which holds of every arrow here because both of its ends are vertices. (2) In the source the
edges are between `w` and `wp`, with no direction; here each is an arrow from `w` to `wp`, the
direction away from the root. This is a convention of this library; the source does not settle
it.
See more: Jones, Planar algebras I, Definition 3.1.4, p. 71.
Catalogue: qt-def-the-graph-a. -/
instance instQuiver : Quiver (WordGraph mult bound) where
  Hom v w := {e : (p : α) × Fin (mult p) // w.word = v.word * of e.1}

/-- The root `∗` of `Γ_{A,λ}`: the empty word.
See more: Jones, Planar algebras I, Definition 3.1.4, p. 71.
Catalogue: qt-def-the-graph-a. -/
def root : WordGraph mult bound where
  word := 1
  mem := by
    intro p k h
    have hk := h.length_le
    simp only [List.length_replicate, toList_one, List.length_nil, Nat.le_zero] at hk
    subst hk
    simp only [Nat.cast_zero, zero_le]

end WordGraph

end FreeMonoid

namespace Algebra

variable (K : Type*) {A : Type*} [Field K] [Ring A] [Algebra K A]

/-- The multiplicity `n_p = dim_K (pA)` of a projection `p` of a `K`-algebra `A`: the dimension of
the right ideal `pA`, the range of left multiplication by `p`. For a minimal projection in a
matrix summand `M_k(K)` this is `k`; in an abelian algebra it is `1`.
See more: Jones, Planar algebras I, §3.1, unnumbered (setup before Definition 3.1.4), p. 71.
Catalogue: qt-def-the-graph-a. -/
noncomputable def projectionMultiplicity (p : A) : ℕ :=
  Module.finrank K (LinearMap.range (LinearMap.mulLeft K p))

/-- The graph `Γ_{A,λ}` of a `K`-algebra `A` and a set `M` of its projections (in the source, the
minimal projections of a finite-dimensional `A`, one per simple summand): the rooted tree on
`W_λ ⊆ S(M)`, root the empty word, with `n_p = dim_K (pA)` edges from `w` to `w p`.
In the sentence before Definition 3.1.4 (p. 71), `λ` is a function on a set `Proj`, which the
source does not define; it is read here as the projections of `A`. Here `bound` is a function
on the chosen set `M` only. The definition of `W_λ` uses `λ` only at the letters `p ∈ ℳ` of a
word, so the values of `λ` outside `ℳ` do not enter the graph.
See more: Jones, Planar algebras I, Definition 3.1.4, p. 71.
Catalogue: qt-def-the-graph-a. -/
abbrev ProjectionWordGraph (M : Set A) (bound : M → ℕ∞) : Type _ :=
  FreeMonoid.WordGraph (fun p : M ↦ projectionMultiplicity K (p : A)) bound

end Algebra
