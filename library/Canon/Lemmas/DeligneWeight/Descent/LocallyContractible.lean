/-
Complex varieties are locally contractible.
-/
import Canon.Lemmas.DeligneWeight.Descent.Variety
import Mathlib.Topology.Homotopy.LocallyContractible

/-!
# Local contractibility

Complex varieties are locally retracts of open subsets of vector spaces.  So they are locally
contractible.

## Main results

* `FurtherNotions.ComplexVariety.locallyContractibleSpace`
-/

open Set Topology

namespace FurtherNotions

open WeightFiltration

/-- An open set that is a retract of an open set of a vector space is locally contractible. -/
theorem WeightFiltration.IsRetractChart.exists_nullhomotopic {T : Type} [TopologicalSpace T]
    {U V : Set T} (hU : IsRetractChart U) {x : T} (hx : x ∈ U) (hV : V ∈ 𝓝 x) :
    ∃ (W : Set T) (hWV : W ⊆ V), W ∈ 𝓝 x ∧ (ContinuousMap.inclusion hWV).Nullhomotopic := by
  obtain ⟨hU, n, e, O, r, he, hO, hr, heO⟩ := hU
  have h1 : ContinuousAt r (e x) := hr.continuousAt (hO.mem_nhds (heO x hx).1)
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem (hO.mem_nhds (heO x hx).1)
    (h1.preimage_mem_nhds (by rwa [(heO x hx).2])))
  let W := U ∩ e ⁻¹' Metric.ball (e x) ε
  have hW : W ∈ 𝓝 x := Filter.inter_mem (hU.mem_nhds hx)
    ((he.continuousAt (hU.mem_nhds hx)).preimage_mem_nhds (Metric.ball_mem_nhds _ hε))
  have hWV : W ⊆ V := fun y hy => by
    rw [← (heO y hy.1).2]
    exact (hεV hy.2).2
  -- the segments from the points to `e x`
  let g (p : unitInterval × W) : Fin n → ℝ := AffineMap.lineMap (e p.2) (e x) (p.1 : ℝ)
  have hg (p) : g p ∈ O ∩ r ⁻¹' V := hεV ((convex_ball (e x) ε).lineMap_mem p.2.2.2
    (Metric.mem_ball_self hε) p.1.2)
  have hg' : Continuous g := by
    have h2 : Continuous fun p : unitInterval × W => (p.1 : ℝ) := by fun_prop
    simp only [g, AffineMap.lineMap_apply_module]
    exact ((continuous_const.sub h2).smul ((he.mono inter_subset_left).domRestrict.comp
      continuous_snd)).add (h2.smul continuous_const)
  refine ⟨W, hWV, hW, ⟨x, mem_of_mem_nhds hV⟩, ⟨⟨⟨fun p => ⟨r (g p), (hg p).2⟩, ?_⟩, fun y => ?_,
    fun y => ?_⟩⟩⟩
  · exact (hr.comp_continuous hg' fun p => (hg p).1).subtype_mk _
  · exact Subtype.ext ((congrArg r (AffineMap.lineMap_apply_zero _ _)).trans (heO y y.2.1).2)
  · exact Subtype.ext ((congrArg r (AffineMap.lineMap_apply_one _ _)).trans (heO x hx).2)

/-- A complex variety is locally contractible. -/
theorem ComplexVariety.locallyContractibleSpace {M : Type} [TopologicalSpace M]
    (X : ComplexVariety M) : LocallyContractibleSpace M := by
  intro x V hV
  obtain ⟨C, -, hCU, h⟩ := X.exists_regularCover
  obtain ⟨U, hU, hx⟩ := hCU.ge (mem_univ x)
  obtain ⟨n, f, hf⟩ := h U hU
  exact (hf.isRetractChart ⟨x, hx⟩).exists_nullhomotopic hx hV

end FurtherNotions
