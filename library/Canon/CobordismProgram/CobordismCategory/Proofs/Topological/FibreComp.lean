import Canon.CobordismProgram.CobordismCategory.Proofs.Topological.FibreCalculus

/-!
# Local rules for maps smooth along fibres

Over any space of parameters, being smooth along the fibres is local, and linear maps are so.

## Main results

* `CobordismProgram.Topological.isSmoothAlongFibres_of_local`
* `CobordismProgram.Topological.isSmoothAlongFibres_linear`
-/

open Set Filter Canon.Bordism
open scoped ContDiff Topology

noncomputable section

namespace CobordismProgram.Topological

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {P : Type*} [TopologicalSpace P] {U : Set (E × P)}

/-- Maps which locally agree with maps smooth along fibres are so. -/
theorem isSmoothAlongFibres_of_local {f : E × P → F}
    (h : ∀ q ∈ U, ∃ (O : Set (E × P)) (g : E × P → F), IsOpen O ∧ q ∈ O ∧
      IsSmoothAlongFibres g O ∧ EqOn f g O) : IsSmoothAlongFibres f U := by
  have hev : ∀ {O : Set (E × P)} {g : E × P → F}, IsOpen O → EqOn f g O → ∀ q ∈ O,
      (fun e ↦ f (e, q.2)) =ᶠ[𝓝 q.1] fun e ↦ g (e, q.2) := fun hO heq q hq ↦
    eventually_of_mem ((hO.preimage (Continuous.prodMk_left q.2)).mem_nhds hq)
      fun e he ↦ heq he
  refine ⟨fun q hq ↦ ?_, fun k q hq ↦ ?_⟩
  · obtain ⟨O, g, hO, hqO, hg, heq⟩ := h q hq
    exact (hg.1 q hqO).congr_of_eventuallyEq (hev hO heq q hqO)
  · obtain ⟨O, g, hO, hqO, hg, heq⟩ := h q hq
    refine (((hg.2 k).congr fun q' hq' ↦ ?_).continuousAt (hO.mem_nhds hqO)).continuousWithinAt
    exact (EventuallyEq.iteratedFDeriv ℝ (hev hO heq q' hq') k).eq_of_nhds

/-- Linear maps are smooth along fibres. -/
theorem isSmoothAlongFibres_linear (L : E →L[ℝ] F) :
    IsSmoothAlongFibres (fun p : E × P ↦ L p.1) U :=
  ⟨fun _ _ ↦ L.contDiff.contDiffAt, fun _ ↦
    ((L.contDiff.continuous_iteratedFDeriv (mod_cast le_top)).comp continuous_fst).continuousOn⟩

end CobordismProgram.Topological
