/-
Signs near the ends of a product over a connected compact set.
-/
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Signs near the ends of a product

A continuous function on the product of a compact connected set with the interval which near the
start vanishes only at the start, and is positive inside over one point, is positive on a thin
product beside the start.

* `KneserMilnor.exists_pos_near_start`.
-/

open Set Filter Topology

noncomputable section

namespace KneserMilnor

/-- A continuous function on a product which near the start vanishes only there and is positive
over one point is positive beside the start. -/
theorem exists_pos_near_start {X : Type*} [TopologicalSpace X] {C : Set X} (hC : IsCompact C)
    (hCc : IsPreconnected C) {G : X × ℝ → ℝ} (hG : ContinuousOn G (C ×ˢ Icc 0 1))
    (hzero : ∀ x ∈ C, ∀ᶠ p in 𝓝[C ×ˢ Icc 0 1] (x, 0), G p = 0 → p.2 = 0)
    {c : X} (hc : c ∈ C) (hpos : ∀ τ ∈ Ioo (0 : ℝ) 1, 0 < G (c, τ)) :
    ∃ η ∈ Ioc (0 : ℝ) 1, ∀ x ∈ C, ∀ τ ∈ Ioo 0 η, 0 < G (x, τ) := by
  have hev : ∀ x ∈ C, ∀ᶠ q : ℝ × X in 𝓝 (0, x),
      q.2 ∈ C → q.1 ∈ Icc (0 : ℝ) 1 → G (q.2, q.1) = 0 → q.1 = 0 := fun x hx => by
    have h := (continuous_swap.tendsto ((0 : ℝ), x)).eventually
      (eventually_nhdsWithin_iff.1 (hzero x hx))
    exact h.mono fun q hq h1 h2 => hq ⟨h1, h2⟩
  obtain ⟨ε, hε, hεC⟩ := Metric.eventually_nhds_iff.1
    (hC.eventually_forall_of_forall_eventually (P := fun (t : ℝ) x => x ∈ C → t ∈ Icc (0 : ℝ) 1 →
      G (x, t) = 0 → t = 0) (x₀ := (0 : ℝ)) hev)
  refine ⟨min ε 1, ⟨lt_min hε one_pos, min_le_right _ _⟩, fun x hx τ hτ => ?_⟩
  have hτI : τ ∈ Ioo (0 : ℝ) 1 := ⟨hτ.1, hτ.2.trans_le (min_le_right _ _)⟩
  have hc' : ContinuousOn (fun y => G (y, τ)) C :=
    hG.comp (by fun_prop) fun y hy => ⟨hy, Ioo_subset_Icc_self hτI⟩
  by_contra hle
  obtain ⟨y, hy, hy0⟩ := hCc.intermediate_value hx hc hc' ⟨not_lt.1 hle, (hpos τ hτI).le⟩
  refine hτ.1.ne' (hεC ?_ y hy hy (Ioo_subset_Icc_self hτI) hy0)
  rw [Real.dist_eq, sub_zero, abs_of_pos hτ.1]
  exact hτ.2.trans_le (min_le_left _ _)

end KneserMilnor
