/-
A Morse function with one critical point made quadratic away from a closed set.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.SlabFlow

/-!
# Quadratic at the only critical point

A Morse function with one critical point may be made quadratic there without changing it on a
given closed set which avoids the point, by as little as one wishes.

## Main results

* `BordismPresentation.IsMorseFunctionOn.exists_quadratic_eqOn`: quadratic at the point,
  unchanged on a closed set which avoids it.
-/

open scoped Manifold ContDiff Topology
open Set Filter BordismB

noncomputable section

namespace BordismPresentation

variable {m : ℕ} {M N : ClosedOrientedManifold m} {W : BordismB M N} {f : W.carrier → ℝ} {a b : ℝ}
  {p : W.carrier}

/-- A Morse function with one critical point can be made quadratic there without changing it on a
given closed set which avoids the point, by less than a given amount and by at most a given
multiple of the squared distance to the point in the chart. -/
theorem IsMorseFunctionOn.exists_quadratic_eqOn (h : IsMorseFunctionOn W f a b)
    (hC : {x | Manifold.IsCriticalPoint (𝓡∂ (m + 1)) f x} = {p}) {K : Set W.carrier}
    (hK : IsClosed K) (hpK : p ∉ K) {η₀ : ℝ} (hη₀ : 0 < η₀) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ g : W.carrier → ℝ, IsMorseFunctionOn W g a b ∧
      {x | Manifold.IsCriticalPoint (𝓡∂ (m + 1)) g x} = {p} ∧ g p = f p ∧ EqOn g f K ∧
      (∀ x, |g x - f x| < η₀) ∧
      (∀ x, |g x - f x| ≤ ε₀ * ‖extChartAt (𝓡∂ (m + 1)) p x -
        extChartAt (𝓡∂ (m + 1)) p p‖ ^ 2) ∧
      ∃ k l, k + l = m + 1 ∧ HasQuadraticChart (𝓡∂ (m + 1)) g p k l := by
  have hp : Manifold.IsCriticalPoint (𝓡∂ (m + 1)) f p := hC.ge (mem_singleton p)
  obtain ⟨hpa, hpb⟩ := h.mem_Ioo p fun hb =>
    ((𝓡∂ (m + 1)).isInteriorPoint_iff_not_isBoundaryPoint p).1 (h.isInteriorPoint hp) hb
  obtain ⟨η, hη, hηa, hηb⟩ : ∃ η : ℝ, 0 < η ∧ a + 2 * η < f p ∧ f p < b - 2 * η :=
    ⟨min (f p - a) (b - f p) / 3, by
      have := sub_pos.2 hpa; have := sub_pos.2 hpb; positivity,
      by linarith [min_le_left (f p - a) (b - f p), sub_pos.2 hpa],
      by linarith [min_le_right (f p - a) (b - f p), sub_pos.2 hpb]⟩
  obtain ⟨g, Z, hgs, hZc, hZN, hoff, hclose₀, hle, hgp, hgc, hgnd, k, l, hkl, hq⟩ :=
    exists_quadratic_near_le h.contMDiff (h.nondegenerate p hp)
      ((isOpen_Ioo.preimage h.contMDiff.continuous).inter hK.isOpen_compl)
      (show p ∈ f ⁻¹' Ioo (a + 2 * η) (b - 2 * η) ∩ Kᶜ from ⟨⟨hηa, hηb⟩, hpK⟩)
      (fun x _ hx => hC.le hx) (lt_min hη hη₀) hε₀
  have hclose : ∀ x, |g x - f x| < η := fun x => (hclose₀ x).trans_le (min_le_left _ _)
  refine ⟨g, ⟨hgs, h.lt, ?_, ?_, fun x hx => ?_, fun x hx => ?_⟩,
    (Set.ext fun x => (hgc x).trans Iff.rfl).trans hC, hgp, fun x hx => hoff x fun hZ => ?_,
    fun x => (hclose₀ x).trans_le (min_le_right _ _), hle, k, l,
      hkl.trans finrank_euclideanSpace_fin, hq⟩
  · obtain ⟨ε, hε, he⟩ := h.inCollar
    refine ⟨min ε η, lt_min hε hη, fun q hq => ?_⟩
    have h1 := he q (hq.trans_le (min_le_left _ _))
    rw [hoff _ fun hZ => by linarith [(hZN hZ).1.1, hq.trans_le (min_le_right ε η)], h1]
  · obtain ⟨ε, hε, he⟩ := h.outCollar
    refine ⟨min ε η, lt_min hε hη, fun q hq => ?_⟩
    have h1 := he q (hq.trans_le (min_le_left _ _))
    rw [hoff _ fun hZ => by linarith [(hZN hZ).1.2, hq.trans_le (min_le_right ε η)], h1]
  · by_cases hxZ : x ∈ Z
    · obtain ⟨h1, h2⟩ := (hZN hxZ).1
      obtain ⟨h3, h4⟩ := abs_lt.1 (hclose x)
      exact ⟨by linarith, by linarith⟩
    · rw [hoff x hxZ]
      exact h.mem_Ioo x hx
  · rw [show x = p from hC.le ((hgc x).1 hx)]
    exact hgnd
  · exact (hZN hZ).2 hx

end BordismPresentation
