import Mathlib.Order.Fin.Basic
import Mathlib.Topology.ContinuousMap.Basic

/-!
# Δ-complexes

A Δ-complex is a semi-simplicial space: a functor from the opposite of the category `Δf` of the
finite nonempty ordinals `[n] = {0 < 1 < ⋯ < n}` and their order-preserving injections to
topological spaces. The functor is given here by its values: a space `Z_n` for each `n`, a
continuous map `Z_k → Z_n` for each order-preserving injection `[n] → [k]`, and the two laws of a
contravariant functor.

## Main definition

* `AlgebraicTopology.DeltaComplex`: Δ-complexes.
-/

universe u

namespace AlgebraicTopology

/-- A Δ-complex `Z`: a topological space `Z_n` for every natural number `n`, and for every
order-preserving injection `[n] → [k]` of the ordinals `[n] = {0 < 1 < ⋯ < n}` a continuous map
`Z_k → Z_n`, such that the identity of `[n]` goes to the identity of `Z_n` and the map of a
composite `[n] → [k] → [l]` is the composite `Z_l → Z_k → Z_n`.

See more: dugger-hocolim-primer p.95
Convention: a functor from the opposite of the category of the ordinals `[n]` and their order-preserving injections to topological spaces, written out by its spaces, its maps and the two functor laws; `[n]` is `Fin (n + 1)`. -/
structure DeltaComplex where
  /-- The space `Z_n`. -/
  space : ℕ → Type u
  /-- The topology of `Z_n`. -/
  [topologicalSpace : ∀ n, TopologicalSpace (space n)]
  /-- The continuous map `Z_k → Z_n` of an order-preserving injection `[n] → [k]`. -/
  map : ∀ {n k : ℕ}, (Fin (n + 1) ↪o Fin (k + 1)) → C(space k, space n)
  map_id : ∀ n : ℕ, map (RelEmbedding.refl (· ≤ ·)) = ContinuousMap.id (space n)
  map_comp : ∀ {n k l : ℕ} (f : Fin (n + 1) ↪o Fin (k + 1)) (g : Fin (k + 1) ↪o Fin (l + 1)),
    map (f.trans g) = (map f).comp (map g)

instance DeltaComplex.instTopologicalSpaceSpace (Z : DeltaComplex.{u}) (n : ℕ) :
    TopologicalSpace (Z.space n) :=
  Z.topologicalSpace n

end AlgebraicTopology
