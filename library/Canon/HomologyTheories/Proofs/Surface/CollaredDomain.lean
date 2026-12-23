/-
Compact domains in a surface whose boundary circles come with bicollars.
-/
import Mathlib.Analysis.Complex.Circle

/-!
# Collared domains

A collared domain of a space is a compact connected set together with a family of disjoint open
bands `Circle × ℝ` along its frontier: each band meets the domain in its lower half, and the
frontier of the domain is the union of the middle circles of the bands.  It records how a compact
domain of a surface sits in it, with a collar on both sides of every boundary circle.

## Main definitions

* `HomologyTheories.IsCollaredDomain D β`: the set `D` is a collared domain with the bands `β`.
-/

open Set Topology

namespace HomologyTheories

variable {X : Type*} [TopologicalSpace X] {κ : Type*}

/-- The set `D` is a compact connected domain with the bands `β`: pairwise disjoint open
embeddings of `Circle × ℝ` which meet `D` in their lower halves, such that the middle circles of
the bands make up the frontier of `D`. -/
structure IsCollaredDomain (D : Set X) (β : κ → Circle × ℝ → X) : Prop where
  /-- The domain is compact. -/
  isCompact : IsCompact D
  /-- The domain is connected. -/
  isConnected : IsConnected D
  /-- Each band is an open embedding. -/
  isOpenEmbedding : ∀ i, IsOpenEmbedding (β i)
  /-- The bands are pairwise disjoint. -/
  pairwise_disjoint : Pairwise fun i j => Disjoint (range (β i)) (range (β j))
  /-- A point of a band is in the domain exactly when it is on the lower half. -/
  mem_iff : ∀ i z t, β i (z, t) ∈ D ↔ t ≤ 0
  /-- The middle circles of the bands make up the frontier of the domain. -/
  frontier_eq : frontier D = ⋃ i, β i '' (univ ×ˢ {(0 : ℝ)})

end HomologyTheories
