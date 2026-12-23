/-
The part of a figure of a 3-manifold in a subset, up to the parametrisations of the coupons.
-/
import Canon.Lemmas.CGP.DiffeomorphicEquivalence

/-!
# Parts of figures that are the same up to the parametrisations of their coupons

Two figures of a 3-manifold which are the same up to the parametrisations of their coupons have,
in every subset of the manifold, parts which are the same up to the parametrisations of their
coupons: a coupon meets the subset whatever its parametrisation.
-/

open Set RibbonGraphB

namespace CGP

variable {r : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]

/-- The parts in a set `K` of two figures which are the same up to the parametrisations of their
coupons are the same up to the parametrisations of their coupons. -/
theorem ManifoldFigure.IsSame.part {T T' : ManifoldFigure r X} (h : T.IsSame T') (K : Set X) :
    (T.part K).IsSame (T'.part K) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, fun w hw => ?_, fun w' hw' => ?_⟩
  · change {z ∈ T.1 | z.1 ∈ K} = {z ∈ T'.1 | z.1 ∈ K}
    rw [h1]
  · obtain ⟨w', hw', hc, hs⟩ := h2 w hw.1
    exact ⟨w', ⟨hw', by rw [hs.range_eq]; exact hw.2⟩, hc, hs⟩
  · obtain ⟨w, hw, hc, hs⟩ := h3 w' hw'.1
    exact ⟨w, ⟨hw, by rw [← hs.range_eq]; exact hw'.2⟩, hc, hs⟩

end CGP
