import Canon.Topology.Homotopy.Excision
import Mathlib.Analysis.Normed.Group.AddTorsor
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic
import Mathlib.Topology.EMetricSpace.Diam
import Mathlib.Topology.MetricSpace.Bounded

universe u v

open Set

namespace Affine.Simplex

variable {V P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- The diameter of a simplex `[v₀, …, vₙ]` in a real normed affine space (classically,
Euclidean space `ℝᵐ`): the supremum of the distances between any two points of the closed
simplex, that is of the convex hull of the vertices.

See more: Miller, Lectures on Algebraic Topology, Lemma 13.1; Edelsbrunner, Computational Topology,
III.1 Simplicial Complexes; Møller, From singular chains to Alexander Duality.
Catalogue: ht-def-diameter-of-a-simplex. -/
noncomputable def diam {n : ℕ} (s : Simplex ℝ P n) : ℝ :=
  Metric.diam s.closedInterior

end Affine.Simplex

namespace Metric

variable {X : Type u} [PseudoMetricSpace X]

/-- `ε` is a Lebesgue number of the cover `U`: `ε > 0` and every nonempty subset of `X` of
diameter less than `ε` is contained in a single member `U i` of the cover. The diameter is the
extended diameter, so unbounded subsets are never small.

See more: Friedl, Algebraic Topology I–VI, Lemma 2.75 and the Remark after it; Petrunin, Pure metric
geometry, arXiv:2007.09846, Definition 1.6; Gallier, The Classification Theorem for Compact
Surfaces, arXiv:0805.0562, Lemma 6.4.17.
Catalogue: ht-def-lebesgue-number. -/
def IsLebesgueNumber {ι : Sort*} (U : ι → Set X) (ε : ℝ) : Prop :=
  0 < ε ∧ ∀ s : Set X, s.Nonempty → ediam s < ENNReal.ofReal ε → ∃ i, s ⊆ U i

end Metric

namespace Topology

namespace Triad

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- A triad `(X; A, B)` is excisive when `X` is the union of the interiors of `A` and `B`. This
is the situation in which excision and the Mayer–Vietoris sequence apply.

See more: May, A Concise Course in Algebraic Topology, Ch. 10 §7; Rognes, Lecture Notes on Algebraic
Topology II, Definition 2.12.6.
See more: May, A Concise Course in Algebraic Topology, §7, unnumbered, prose (p. 79).
Catalogue: ht-def-excisive-triad. -/
def IsExcisive (T : Triad X) : Prop :=
  interior T.left ∪ interior T.right = univ

/-- A map of triads `f : (X; A, B) → (Y; C, D)`: a continuous map `f : X → Y` with `f(A) ⊆ C`
and `f(B) ⊆ D`. A map of excisive triads is a map of triads between excisive triads.

See more: May, A Concise Course in Algebraic Topology, Ch. 10 §7.
See more: May, A Concise Course in Algebraic Topology, §7, unnumbered, prose (p. 79).
Catalogue: ht-def-excisive-triad. -/
structure Hom (S : Triad X) (T : Triad Y) extends C(X, Y) where
  /-- The map sends `A` into `C`. -/
  mapsTo_left : MapsTo toFun S.left T.left
  /-- The map sends `B` into `D`. -/
  mapsTo_right : MapsTo toFun S.right T.right

end Triad

end Topology
