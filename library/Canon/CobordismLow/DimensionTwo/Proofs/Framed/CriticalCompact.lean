import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Slot
import Canon.CobordismLow.Structured.Proofs.Assembly.Compact
import Canon.CobordismLow.Structured.Proofs.Tower.Open

/-!
# The critical points of the last time form a compact set

At a point of a member at which the tangent space does not map onto the last time, no time lies in
an interval.  So these points lie over a compact part of the open box, and being critical is a
closed condition.

## Main definitions

* `CobordismLow.DimensionTwo.criticalPoints σ i₀`: the points critical for a time.

## Main results

* `CobordismLow.DimensionTwo.isCompact_criticalPoints`.
-/

open CategoryTheory Set Filter Canon Canon.Bordism
open scoped Topology

namespace CobordismLow.DimensionTwo

variable {n m : ℕ} {k : Fin n → ℕ} {a : SimplexCategory}

/-- The points at which the tangent space does not map onto the times from a direction on. -/
def criticalPoints (σ : BordismFamily n m k a.len) (i₀ : Fin n) : Set (Point n a.len) :=
  {p | p ∈ σ.total ∧ ¬ SurjectsOntoTimesFrom (verticalTangent σ.total p) i₀}

/-- The critical points of the last time of a family form a compact set. -/
theorem isCompact_criticalPoints (σ : BordismFamily n m k a.len) {i₀ : Fin n}
    (hi₀ : ∀ i, i ≤ i₀) : IsCompact (criticalPoints σ i₀) := by
  let K : Set ((Fin n → ℝ) × TopologicalSimplex a.len) :=
    Tower.closedTimeBox σ.intervals ∩ ⋂ i : Fin n, {q | (σ.intervals i).hi 0 q.2 ≤ q.1 i ∧
      q.1 i ≤ (σ.intervals i).lo (Fin.last _) q.2}
  have hK : IsCompact K := (Tower.isCompact_closedTimeBox _).inter_right
    (isClosed_iInter fun i ↦ (isClosed_le (((σ.intervals i).continuous_hi 0).comp continuous_snd)
        ((continuous_apply i).comp continuous_fst)).inter
      (isClosed_le ((continuous_apply i).comp continuous_fst)
        (((σ.intervals i).continuous_lo _).comp continuous_snd)))
  have hKbox : K ⊆ σ.intervals.box := fun q hq i ↦ by
    obtain ⟨h₀, h₁⟩ := mem_iInter.1 hq.2 i
    exact ⟨((σ.intervals i).lo_lt_hi 0 q.2).trans_le h₀,
      h₁.trans_lt ((σ.intervals i).lo_lt_hi _ q.2)⟩
  let G : Set (Point n a.len) :=
    interior {q | q ∈ σ.total → SurjectsOntoTimesFrom (verticalTangent σ.total q) i₀}
  have he : criticalPoints σ i₀ = σ.total ∩ timeParam ⁻¹' K ∩ Gᶜ := by
    refine Subset.antisymm (fun p hp ↦ ⟨⟨hp.1, ?_⟩, fun h ↦ hp.2 (interior_subset h hp.1)⟩)
      fun p hp ↦ ⟨hp.1.1, fun h ↦ hp.2 (mem_interior_iff_mem_nhds.2
        (Tower.eventually_surjectsOntoTimesFrom σ.isBordismFamily_total hp.1.1 h))⟩
    have hbox := σ.isBordismFamily_total.mem_box p hp.1
    have hb := fun i ↦ Sites.isBetween_of_not_surjects hp.1 (hi₀ i) hp.2
    refine ⟨fun i ↦ ⟨(hbox i).1.le, (hbox i).2.le⟩, mem_iInter.2 fun i ↦ ?_⟩
    exact ⟨le_of_lt (not_le.1 fun h ↦ hb i 0 ⟨(hbox i).1.le, h⟩),
      le_of_lt (not_le.1 fun h ↦ hb i _ ⟨h, (hbox i).2.le⟩)⟩
  rw [he]
  exact (σ.isBordismFamily_total.proper K hK hKbox).inter_right isOpen_interior.isClosed_compl

end CobordismLow.DimensionTwo
