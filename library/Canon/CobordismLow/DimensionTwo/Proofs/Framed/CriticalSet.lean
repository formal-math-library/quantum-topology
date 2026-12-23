import Canon.CobordismLow.DimensionTwo.Proofs.Framed.CriticalCompact
import Canon.CobordismLow.DimensionTwo.Proofs.Framed.Position
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Critical

/-!
# The critical set of a family of labelled surfaces is compact

The points at which both vectors of the frame have no last time component are those at which the
tangent space does not map onto the last time, so in the coordinates of a chart bound they form a
compact set.

## Main results

* `CobordismLow.DimensionTwo.Framed.isCompact_criticalSet`.
-/

open CategoryTheory Set Canon Canon.Bordism
open CobordismLow.Opens (value)

noncomputable section

namespace CobordismLow.DimensionTwo.Framed

variable {N m : ℕ} {k : Fin 2 → ℕ} {b : SimplexCategory}
  {x : StructuredFamily (fieldStructure labelType) m k b}

/-- The tangent space does not map onto the last time exactly where neither vector of the frame
has a component there. -/
theorem mem_criticalPoints_iff (p : x.family.total) :
    p.1 ∈ criticalPoints x.family 1 ↔ ∀ i, ((value x p).1 i).2 1 = 0 := by
  let τ : Ambient 2 →ₗ[ℝ] ℝ :=
    (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).comp (LinearMap.snd ℝ (ℕ → ℝ) _)
  refine ⟨fun h i ↦ ?_, fun h ↦ ⟨p.2, fun hs ↦ ?_⟩⟩
  · by_contra hi
    refine h.2 fun w ↦ ⟨(w 1 / ((value x p).1 i).2 1) • (value x p).1 i, ?_, fun j hj ↦ ?_⟩
    · rw [← Slices.span_frame_eq x p]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))
    · obtain rfl : j = 1 := le_antisymm (Fin.le_last j) hj
      exact div_mul_cancel₀ (w 1) hi
  · obtain ⟨e, he, hew⟩ := hs fun _ ↦ 1
    rw [← Slices.span_frame_eq x p] at he
    exact one_ne_zero ((hew 1 le_rfl).symm.trans
      ((Submodule.span_le (p := LinearMap.ker τ)).2 (range_subset_iff.2 h) he))

/-- The critical set is the critical points in coordinates. -/
theorem criticalSet_eq_image (hN : Generic.IsChartBound x.family N) :
    criticalSet x N = (fun p : Point 2 b.len ↦ (projLinear 2 N p.1, p.2)) ''
      criticalPoints x.family 1 := by
  refine Subset.antisymm (fun q ⟨hq, h⟩ ↦ ⟨_, (mem_criticalPoints_iff ⟨_, hq⟩).2 h, ?_⟩) ?_
  · simp only [inclPoint_eq, projLinear_inclLinear]
  · rintro _ ⟨p, hp, rfl⟩
    have e : inclPoint N (projLinear 2 N p.1, p.2) = p := inclPoint_projLinear (hN.zero p hp.1)
    refine ⟨(congrArg (· ∈ x.family.total) e).mpr hp.1, fun i ↦ ?_⟩
    rw [show (⟨inclPoint N (projLinear 2 N p.1, p.2), _⟩ : x.family.total) = ⟨p, hp.1⟩ from
      Subtype.ext e]
    exact (mem_criticalPoints_iff ⟨p, hp.1⟩).1 hp i

/-- **The critical set is compact.** -/
theorem isCompact_criticalSet (hN : Generic.IsChartBound x.family N) :
    IsCompact (criticalSet x N) := by
  rw [criticalSet_eq_image hN]
  exact (isCompact_criticalPoints x.family fun i ↦ Fin.le_last i).image (by fun_prop)

/-- The critical set lies in the family. -/
theorem criticalSet_subset : criticalSet x N ⊆ inclPoint N ⁻¹' x.family.total :=
  fun _ h ↦ h.1

end CobordismLow.DimensionTwo.Framed
