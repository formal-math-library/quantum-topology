/-
A stage with children and caps, as the static construction of null caps takes it.
-/
import Canon.Lemmas.DiscEmbedding.Grope.Storey

/-!
# Capped bodies

The two upper stages of a storey and its caps: a stage, on each of its sockets a family of child
stages, on each socket of these a family of caps.  The half `h = false` is the socket `true`,
along the real line; the half `h = true` is the socket `false`.

## Main definitions

* `DiscEmbedding.CappedBody`: this data, with the ways the pieces may meet.
-/

open Set
open scoped Manifold ContDiff

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM]

/-- The tubes and punctured tori of tubed discs. -/
def TubedDiscs.bulges {J : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M]
    [ChartedSpace HM M] {ι : Type*} (T : TubedDiscs J M ι) : Set M :=
  ⋃ pq ∈ T.pairs, T.tube pq ∪ T.punctured pq

/-- All stages of tubed discs. -/
def TubedDiscs.stages {J : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M]
    [ChartedSpace HM M] {ι : Type*} (T : TubedDiscs J M ι) : Set M :=
  ⋃ i, T.stage i

/-- **A capped body**: the two upper stages of a storey and its caps. Caps, and the
kept parts of children, meet what is not theirs only in their circles, and tubes and tori not at
all. -/
structure CappedBody (J : ModelWithCorners ℝ EM HM) (M : Type*) [TopologicalSpace M]
    [ChartedSpace HM M] (κ : Type) where
  /-- The root. -/
  root : TubedDiscs J M κ
  /-- The children on the sockets of either side. -/
  child : Bool → TubedDiscs J M {pq // pq ∈ root.pairs}
  /-- The caps on the sockets of either side of the children. -/
  cap : ∀ h, Bool → PlumbedDiscs J M {pq // pq ∈ (child h).pairs}
  /-- The children leave their sockets. -/
  hasCollar_child : ∀ h pq, (child h).HasCollar pq (root.socket (!h) pq)
  /-- The caps leave their sockets. -/
  hasCollar_cap : ∀ h h' q, (cap h h').HasCollar q ((child h).socket (!h') q)
  /-- Caps cross only themselves. -/
  cap_self : ∀ h h', ∀ pq ∈ (cap h h').pairs, pq.1.1 = pq.2.1
  /-- The kept parts of children meet the root in their circles only. -/
  child_root : ∀ h i, ∀ x ∈ (child h).kept i,
    (child h).toFun i (x, 0) ∈ root.stages → ‖x‖ = 1
  /-- Tubes and tori of children miss the root. -/
  bulges_root : ∀ h, Disjoint (child h).bulges root.stages
  /-- The kept parts of children on the two sides meet in their circles only. -/
  child_child : ∀ h i, ∀ x ∈ (child h).kept i,
    (child h).toFun i (x, 0) ∈ (child (!h)).stages → ‖x‖ = 1
  /-- Tubes and tori of children miss the children on the other side. -/
  bulges_child : ∀ h, Disjoint (child h).bulges (child (!h)).stages
  /-- Caps miss the root. -/
  cap_root : ∀ h h', Disjoint (cap h h').support root.stages
  /-- Caps meet the children in their circles only. -/
  cap_child : ∀ h h' i, ∀ x ∈ Metric.closedBall (0 : ℂ) 1, ∀ d,
    (cap h h').toFun i (x, 0) ∈ (child d).stages → ‖x‖ = 1
  /-- Caps of different families meet in their circles only. -/
  cap_cap : ∀ h h' d d', (h, h') ≠ (d, d') → ∀ i, ∀ x ∈ Metric.closedBall (0 : ℂ) 1,
    (cap h h').toFun i (x, 0) ∈ (cap d d').support → ‖x‖ = 1

end DiscEmbedding
