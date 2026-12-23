/-
A disc of a surface after a disc of the plane.
-/
import Canon.Lemmas.FloerAnalysis.BP.DiscCarry

/-!
# A disc of a surface after a disc of the plane

## Main results

* `FloerAnalysis.Link.isDisc_comp`: the composite is a disc where it is defined.
-/

open Set
open scoped Manifold ContDiff

namespace FloerAnalysis.Link

/-- A disc after a disc of the plane. -/
theorem isDisc_comp {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {c : ℂ → S} {V O : Set ℂ}
    {α : ℂ → ℂ} (hc : BP.IsDisc c V) (hα : BP.IsDisc α O) : BP.IsDisc (c ∘ α) (O ∩ α ⁻¹' V) :=
  ⟨hα.contMDiffOn.continuousOn.isOpen_inter_preimage hα.isOpen hc.isOpen,
    hc.contMDiffOn.comp (hα.contMDiffOn.mono inter_subset_left) fun _ hz => hz.2,
    fun _ ha _ hb e => hα.injOn ha.1 hb.1 (hc.injOn ha.2 hb.2 e), fun z hz =>
      BP.det_mfderiv_comp_pos (hα.mdifferentiableAt hz.1) (hc.mdifferentiableAt hz.2)
        (hα.det_pos z hz.1) (hc.det_pos _ hz.2)⟩

end FloerAnalysis.Link
