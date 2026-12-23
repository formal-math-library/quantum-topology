/-
Pushing a space off its boundary along an open collar.
-/
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The push along a collar

An open collar `[0, 1) × V → W` of a compact space `V` gives a map of `W` to itself which moves the
part of the collar below a height to that height and fixes the rest.

## Main results

* `AlgebraicTopology.ModTwo.exists_collarPush`.
-/

open Set Topology

namespace AlgebraicTopology.ModTwo

/-- The part of the half-open interval below a height less than one is compact. -/
theorem isCompact_setOf_le {a : ℝ} (ha : a < 1) : IsCompact {t : Ico (0 : ℝ) 1 | (t : ℝ) ≤ a} := by
  rw [IsEmbedding.subtypeVal.isCompact_iff]
  convert isCompact_Icc (a := (0 : ℝ)) (b := a)
  ext x
  exact ⟨fun ⟨t, ht, h⟩ => h ▸ ⟨t.2.1, ht⟩, fun h => ⟨⟨x, h.1, h.2.trans_lt ha⟩, h.2, rfl⟩⟩

variable {V W : Type*} [TopologicalSpace V] [TopologicalSpace W] [T2Space W] [CompactSpace V]

/-- **The push along a collar** to the height `a`. -/
theorem exists_collarPush {c : C(Ico (0 : ℝ) 1 × V, W)} (hc : IsOpenEmbedding c) {a : ℝ}
    (ha : a ∈ Ico (0 : ℝ) 1) :
    ∃ h : C(W, W), (∀ t v, h (c (t, v)) = c (max t ⟨a, ha⟩, v)) ∧
      ∀ x ∉ c '' ({t : Ico (0 : ℝ) 1 | (t : ℝ) ≤ a} ×ˢ univ), h x = x := by
  classical
  let g : Ico (0 : ℝ) 1 × V → Ico (0 : ℝ) 1 × V := fun q => (max q.1 ⟨a, ha⟩, q.2)
  let f : W → W := fun x => if hx : ∃ q, c q = x then c (g hx.choose) else x
  have hf : ∀ q, f (c q) = c (g q) := fun q => by
    have hx : ∃ q', c q' = c q := ⟨q, rfl⟩
    exact (dif_pos hx).trans (congrArg (fun q => c (g q)) (hc.injective hx.choose_spec))
  have hK : IsClosed (c '' ({t : Ico (0 : ℝ) 1 | (t : ℝ) ≤ a} ×ˢ univ)) :=
    (((isCompact_setOf_le ha.2).prod isCompact_univ).image c.continuous).isClosed
  have hid : ∀ x ∉ c '' ({t : Ico (0 : ℝ) 1 | (t : ℝ) ≤ a} ×ˢ univ), f x = x := fun x hx => by
    by_cases h : ∃ q, c q = x
    · obtain ⟨q, rfl⟩ := h
      have hq : a < q.1 := not_le.1 fun h => hx ⟨q, ⟨h, mem_univ _⟩, rfl⟩
      rw [hf]
      exact congrArg c (Prod.ext (max_eq_left (Subtype.coe_le_coe.1 hq.le)) rfl)
    · exact dif_neg h
  refine ⟨⟨f, continuous_iff_continuousAt.2 fun x => ?_⟩, fun t v => hf (t, v), hid⟩
  by_cases hx : x ∈ range c
  · obtain ⟨q, rfl⟩ := hx
    rw [← hc.continuousAt_iff]
    exact (show f ∘ c = c ∘ g from funext hf) ▸ (by fun_prop : Continuous (c ∘ g)).continuousAt
  · have hx' : x ∉ c '' ({t : Ico (0 : ℝ) 1 | (t : ℝ) ≤ a} ×ˢ univ) := fun h =>
      hx (image_subset_range _ _ h)
    exact continuousAt_id.congr (Filter.eventuallyEq_of_mem (hK.isOpen_compl.mem_nhds hx')
      fun y hy => (hid y hy).symm)

end AlgebraicTopology.ModTwo
