import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.GraphSubmanifold

/-!
# Forms that do not vanish on tangent spaces

Along a fibrewise submanifold the tangent spaces of the members move continuously, so the points
at which a continuous field of linear forms does not vanish on the tangent space form an open set.

## Main results

* `Canon.Bordism.IsFibrewiseSubmanifold.isOpen_setOf_exists_tangent_ne_zero`
-/

open Set Filter
open scoped Topology

namespace Canon.Bordism

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Type*} [TopologicalSpace P] {d : ℕ} {S : Set (E × P)}

/-- A continuous field of forms is non-zero on the tangent spaces near a point where it is. -/
theorem IsFibrewiseSubmanifold.isOpen_setOf_exists_tangent_ne_zero
    (hS : IsFibrewiseSubmanifold d S) {L : S → E →L[ℝ] ℝ} (hL : Continuous L) :
    IsOpen {p : S | ∃ u ∈ Submodule.span ℝ (tangentConeAt ℝ {e | (e, p.1.2) ∈ S} p.1.1),
      L p u ≠ 0} := by
  refine isOpen_iff_mem_nhds.2 fun p hp ↦ ?_
  obtain ⟨T, π, O, W, σ, -, hπ, -, hO, hW, hpW, hσ, hval, huniq⟩ :=
    hS.exists_graph_preserving p.2 (L p) hp
  obtain ⟨u, hu, hLu⟩ := hp
  rw [span_tangentConeAt_of_graph π hπ hO hW hσ hval huniq hpW p.2] at hu
  obtain ⟨y, rfl⟩ := hu
  have hdc := (hσ.fibreDeriv hO).continuousOn.continuousAt
    (hO.mem_nhds (huniq _ hpW p.2).1)
  have hc : ContinuousAt (fun q : S ↦ L q (fibreDeriv σ (π q.1.1, q.1.2) y)) p := by
    refine hL.continuousAt.clm_apply (((hdc.comp (f := fun q : S ↦ (π q.1.1, q.1.2)) ?_)).clm_apply
      continuousAt_const)
    exact (((π.continuous.comp continuous_fst).prodMk continuous_snd).comp
      continuous_subtype_val).continuousAt
  filter_upwards [hc.eventually_ne hLu, (hW.preimage continuous_subtype_val).mem_nhds hpW]
    with q hq hqW
  refine ⟨fibreDeriv σ (π q.1.1, q.1.2) y, ?_, hq⟩
  rw [span_tangentConeAt_of_graph π hπ hO hW hσ hval huniq hqW q.2]
  exact ⟨y, rfl⟩

end Canon.Bordism
