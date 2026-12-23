/-
Images of embeddings of intervals.
-/
import Canon.ConformalNet.Interval
import Mathlib.Topology.Order.IntermediateValue

/-!
# Images of embeddings of intervals

The image of an embedding of intervals is a segment.

## Main results

* `ConformalNet.Interval.Emb.range_eq_Icc`: the image of an embedding is a segment.
-/

open Set
open scoped ContDiff

noncomputable section

namespace ConformalNet.Interval.Emb

variable {I J : Interval}

/-- An embedding is continuous. -/
theorem continuous (f : Emb I J) : Continuous fun x : I.carrier => (f x : ℝ) := by
  obtain ⟨F, hF, hf⟩ := f.exists_extension
  exact (hF.continuous.comp continuous_subtype_val).congr fun x => (hf x).1

/-- The image of an embedding is a nondegenerate segment inside the target. -/
theorem range_eq_Icc (f : Emb I J) :
    ∃ c d, J.lo ≤ c ∧ c < d ∧ d ≤ J.hi ∧ f.range = Icc c d := by
  have : PreconnectedSpace I.carrier := isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
  set a : I.carrier := ⟨I.lo, I.lo_mem⟩
  set b : I.carrier := ⟨I.hi, I.hi_mem⟩
  have key : ∀ u v : I.carrier, (f u : ℝ) < f v →
      (∀ x, (f u : ℝ) ≤ f x ∧ (f x : ℝ) ≤ f v) →
      ∃ c d, J.lo ≤ c ∧ c < d ∧ d ≤ J.hi ∧ f.range = Icc c d := by
    intro u v huv hbd
    refine ⟨f u, f v, (f u).2.1, huv, (f v).2.2, Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨x, rfl⟩
      exact hbd x
    · intro y hy
      exact intermediate_value_univ u v f.continuous hy
  rcases f.isPreserving_or_strictAnti with h | h
  · exact key a b (Subtype.coe_lt_coe.2 (h (lo_lt_hi I))) fun x =>
      ⟨Subtype.coe_le_coe.2 (h.monotone (show a ≤ x from x.2.1)),
        Subtype.coe_le_coe.2 (h.monotone (show x ≤ b from x.2.2))⟩
  · exact key b a (Subtype.coe_lt_coe.2 (h (lo_lt_hi I))) fun x =>
      ⟨Subtype.coe_le_coe.2 (h.antitone (show x ≤ b from x.2.2)),
        Subtype.coe_le_coe.2 (h.antitone (show a ≤ x from x.2.1))⟩

end ConformalNet.Interval.Emb
