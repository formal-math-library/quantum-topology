/-
The Alexander family of a homeomorphism of the plane that moves only points inside a convex set.
-/
import Canon.Lemmas.FloerLinks.SameLink.CrossParam
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# The Alexander family

A homeomorphism of the plane that fixes the points off the interior of a compact convex set is
joined to the identity through injective maps with the same property, by shrinking it towards an
inner point.

## Main results

* `FloerLinks.OnePigment.MoveWrithe.exists_alexanderFamily`: the family.
-/

open Set Filter Topology

namespace FloerLinks.OnePigment.MoveWrithe

/-- **The Alexander family.** -/
theorem exists_alexanderFamily {U : Set (ℝ × ℝ)} (hU : Convex ℝ U) (hUc : IsCompact U)
    (hUi : (interior U).Nonempty) (g : (ℝ × ℝ) ≃ₜ (ℝ × ℝ))
    (hg : ∀ x, x ∉ interior U → g x = x) :
    ∃ G : ℝ → ℝ × ℝ → ℝ × ℝ, Continuous (fun p : ℝ × (ℝ × ℝ) => G p.1 p.2) ∧
      (∀ l, l ≤ 0 → ∀ x, G l x = x) ∧ (∀ x, G 1 x = g x) ∧
      (∀ l, l ≤ 1 → Function.Injective (G l)) ∧
      ∀ l, l ≤ 1 → ∀ x, x ∉ interior U → G l x = x := by
  obtain ⟨c, hc⟩ := hUi
  obtain ⟨B, hB⟩ := hUc.exists_bound_of_continuousOn (f := fun x => g x - x)
    (g.continuous.sub continuous_id).continuousOn
  have hbd : ∀ x, ‖g x - x‖ ≤ max B 0 := fun x => by
    by_cases hx : x ∈ U
    · exact (hB x hx).trans (le_max_left _ _)
    · simp [hg x fun h => hx (interior_subset h)]
  set δ : ℝ × ℝ → ℝ × ℝ := fun x => g x - x
  set G : ℝ → ℝ × ℝ → ℝ × ℝ := fun l x =>
    x + max l 0 • δ (c + (max l 0)⁻¹ • (x - c)) with hG
  have hzero : ∀ l, l ≤ 0 → ∀ x, G l x = x := fun l hl x => by simp [hG, max_eq_right hl]
  have hpos : ∀ {l : ℝ}, 0 < l → ∀ x, G l x = c + l • (g (c + l⁻¹ • (x - c)) - c) := by
    intro l hl x
    simp only [hG, δ, max_eq_left hl.le, smul_sub, smul_add, smul_smul, mul_inv_cancel₀ hl.ne',
      one_smul]
    abel
  refine ⟨G, continuous_snd.add ?_, hzero, fun x => by simp [hpos one_pos], fun l _ => ?_,
    fun l hl x hx => ?_⟩
  · rw [continuous_iff_continuousAt]
    rintro ⟨l₀, x₀⟩
    rcases eq_or_ne (max l₀ 0) 0 with h0 | h0
    · show Tendsto (fun p : ℝ × (ℝ × ℝ) => max p.1 0 • δ (c + (max p.1 0)⁻¹ • (p.2 - c)))
        (𝓝 (l₀, x₀)) (𝓝 (max l₀ 0 • δ (c + (max l₀ 0)⁻¹ • (x₀ - c))))
      rw [h0, zero_smul]
      exact Tendsto.zero_smul_isBoundedUnder_le
        ((continuous_fst.max continuous_const).tendsto' _ _ h0)
        (isBoundedUnder_of ⟨max B 0, fun p => hbd _⟩)
    · have hm : ContinuousAt (fun p : ℝ × (ℝ × ℝ) => max p.1 0) (l₀, x₀) :=
        (continuous_fst.max continuous_const).continuousAt
      exact hm.smul (((g.continuous.sub continuous_id).continuousAt).comp
        (continuousAt_const.add ((hm.inv₀ h0).smul (continuousAt_snd.sub continuousAt_const))))
  · intro x y hxy
    rcases le_or_gt l 0 with hl | hl
    · rwa [hzero l hl, hzero l hl] at hxy
    rw [hpos hl, hpos hl] at hxy
    have := g.injective (sub_left_injective (smul_right_injective _ hl.ne' (add_left_cancel hxy)))
    exact sub_left_injective (smul_right_injective _ (inv_ne_zero hl.ne') (add_left_cancel this))
  · rcases le_or_gt l 0 with hl' | hl'
    · exact hzero l hl' x
    have hout : c + l⁻¹ • (x - c) ∉ interior U := fun h => hx (by
      have := hU.interior.add_smul_sub_mem hc h ⟨hl'.le, hl⟩
      rwa [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hl'.ne', one_smul, add_sub_cancel]
        at this)
    simp [hG, δ, max_eq_left hl'.le, hg _ hout]

end FloerLinks.OnePigment.MoveWrithe
