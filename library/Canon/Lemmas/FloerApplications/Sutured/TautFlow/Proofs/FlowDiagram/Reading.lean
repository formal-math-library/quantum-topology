/-
Balanced diagrams read off side flows.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Basic
import Canon.Bridge.Proofs.Sutured.PieceBridge.Copy
import Canon.Sutured.Diagram

/-!
# Readings of side flows

A reading of a side flow on a copy of a sutured manifold is a balanced diagram of it together with
the point of the surface under the points of an open part of the side: the lines over the circles
are the orbits at the zeros, those over the other points are regular, and those next to the
sutures lie over the outer regions.  The field of the diagram may differ from that of the flow in
a closed tube which the orbits at the zeros miss.

## Main definitions

* `FarFloer.Sutured.TautFlow.FlowReading`
-/

noncomputable section

open Set Filter Topology Canon.Sutured
open Manifold3 (circleSet)
open scoped Manifold ContDiff

namespace FarFloer.Sutured.TautFlow

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {oN : Manifold.Orientation (𝓡 3) N} {h s : N → ℝ}

/-- A diagram of a sutured manifold with the point of its surface under the points of the side on
which a flow is given. -/
structure FlowReading (γ : Sutured.SuturedManifold o) (F : SideFlow oN h s) (e : M → N) where
  /-- The diagram. -/
  diagram : Sutured.BalancedDiagram γ
  /-- The zero of index one of each lower circle. -/
  lowIndex : Fin diagram.size ≃ Fin F.size
  /-- The zero of index two of each upper circle. -/
  highIndex : Fin diagram.size ≃ Fin F.size
  /-- The points over the surface. -/
  domain : Set N
  /-- The point under a point. -/
  back : N → diagram.Surface
  /-- The set off which the field is that of the flow. -/
  tube : Set N
  isClosed_tube : IsClosed tube
  isOpen_domain : IsOpen domain
  domain_pos : ∀ q ∈ domain, 0 < h q
  regular_subset : F.regular ⊆ domain
  connection_subset : ∀ i j, F.connection i j ⊆ domain \ tube
  continuousOn_back : ContinuousOn back domain
  inclusion_mem : ∀ P, e (diagram.inclusion P) ∈ domain
  back_inclusion : ∀ P, back (e (diagram.inclusion P)) = P
  mem_lower_iff : ∀ i, ∀ q ∈ domain,
    back q ∈ range (diagram.lower i) ↔ q ∈ unstableIn h F.field (F.low (lowIndex i))
  mem_upper_iff : ∀ j, ∀ q ∈ domain,
    back q ∈ range (diagram.upper j) ↔ q ∈ stableIn h F.field (F.high (highIndex j))
  mem_regular_iff : ∀ q ∈ domain,
    q ∈ F.regular ↔ back q ∉ circleSet diagram.lower ∪ circleSet diagram.upper
  /-- Orbit segments of the flow off the tube stay over one point. -/
  back_segment : ∀ (c : ℝ → N) (a b : ℝ),
    IsMIntegralCurveOn (I := 𝓡 3) c (fun y => F.field y) (uIcc a b) →
    (∀ t ∈ uIcc a b, 0 < h (c t) ∧ c t ∉ tube) → c a ∈ domain →
      c b ∈ domain ∧ back (c b) = back (c a)
  /-- The line over a crossing is connected. -/
  isPreconnected_fibre : ∀ P ∈ circleSet diagram.lower ∩ circleSet diagram.upper,
    IsPreconnected {q ∈ domain | back q = P}
  /-- At the crossings the fields agree. -/
  mfderiv_field : ∀ P ∈ circleSet diagram.lower ∩ circleSet diagram.upper,
    (show EuclideanSpace ℝ (Fin 3) from
        mfderiv (𝓡∂ 3) (𝓡 3) e (diagram.inclusion P) (diagram.field (diagram.inclusion P))) =
      F.field (e (diagram.inclusion P))
  near_suture : ∀ q, h q = 0 → s q = 0 →
    ∀ᶠ r in 𝓝[F.regular] q, back r ∈ diagram.outerRegions

end FarFloer.Sutured.TautFlow

end
