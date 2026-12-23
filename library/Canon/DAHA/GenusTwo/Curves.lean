/-
The standard six curves on a closed surface of genus two.
-/
import Canon.DAHA.GenusTwo.Operators
import Canon.Surface.ClosedOriented
import Canon.Surface.CrossOnce
import Canon.Surface.PantsDecomposition
import Canon.Surface.SmoothLoop

/-!
# The six curves of a surface of genus two

## Main definitions

* `GenusTwoDAHA.IsStandardLoopSystem Sg C`: the curves `C (A k)` cut the surface into two pairs
  of pants and each `C (B k)` crosses the two other `A` curves once.
-/

open scoped Manifold ContDiff

namespace GenusTwoDAHA

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]

/-- The family `C` is a **standard system of six curves** on the closed oriented surface `Sg` of
genus two: smooth simple closed curves; the three `A` curves are pairwise disjoint, do not
separate and form a pants decomposition; the three `B` curves are pairwise disjoint; and
`C (B k)`, which is `B_{ij}` for the two indices other than `k + 1`, crosses `A_i` and `A_j`
once each and is disjoint from the third `A` curve.

See more: arthamonov-shakirov-genus-two-generalization p.2
Convention: the figure of the source is read by the incidence of its curves together with the condition that the three `A` curves form a pants decomposition; curves are unoriented subsets and crossings are transverse. -/
structure IsStandardLoopSystem [T2Space S] (Sg : Surface.ClosedOriented S 2) (C : Loop → Set S) :
    Prop where
  isSmoothLoop : ∀ l, Surface.IsSmoothLoop (𝓡 2) (C l)
  disjointA : Pairwise fun i j => Disjoint (C (.A i)) (C (.A j))
  disjointB : Pairwise fun i j => Disjoint (C (.B i)) (C (.B j))
  nonseparating : ∀ k, IsConnected (C (.A k))ᶜ
  isPantsDecomposition : Surface.IsPantsDecomposition (Set.range fun k => C (.A k))
  disjointAB : ∀ k, Disjoint (C (.A k)) (C (.B k))
  crossOnce : ∀ i k, i ≠ k → Surface.CrossOnce (C (.A i)) (C (.B k))

end GenusTwoDAHA
