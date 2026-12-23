/-
Submanifolds of Banach spaces.
-/
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Topology.Algebra.Module.Complement
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Submanifolds of a Banach space

A subset of a real normed space is a submanifold of class `C^r` modelled on a normed space `E`
when, around each of its points, a `C^r` chart of the space straightens it onto a closed
complemented linear subspace isomorphic to `E`.  With `E` the space `ℝⁿ` these are the
`n`-dimensional submanifolds, the sense in which the preimage of a regular value of a Fredholm
map of index `n` is a submanifold.

## Main definition

* `FloerAnalysis.IsBanachSubmanifold r E S`: `S` is a `C^r` submanifold modelled on `E`.
-/

open Set

namespace FloerAnalysis

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- `S` is a **submanifold of class `C^r` modelled on `E`** of the real normed space `X`: around
each point `x` of `S` there is a `C^r` diffeomorphism `φ` from an open set containing `x` onto an
open subset of `X` which carries the points of `S` in its source exactly onto the points of its
target lying in some linear subspace `V`, closed with a closed complement and isomorphic to `E`
as a topological vector space.

The model may have infinite dimension: `X` is a submanifold of itself modelled on `X`.  For
`E = EuclideanSpace ℝ (Fin n)` these are the submanifolds of dimension `n`, every subspace of
finite dimension being closed and complemented.  The set `S` need not be closed in `X`: for a
subset of an open set `U` this is the notion of a submanifold of `U`.  The empty set is a
submanifold with every model.

See more: standard textbooks
Convention: all components have the same model `E`. -/
def IsBanachSubmanifold (r : WithTop ℕ∞) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set X) : Prop :=
  ∀ x ∈ S, ∃ (φ : OpenPartialHomeomorph X X) (V : Submodule ℝ X),
    x ∈ φ.source ∧ V.ClosedComplemented ∧ Nonempty (V ≃L[ℝ] E) ∧
      ContDiffOn ℝ r φ φ.source ∧ ContDiffOn ℝ r φ.symm φ.target ∧
      φ '' (φ.source ∩ S) = φ.target ∩ V

end FloerAnalysis
