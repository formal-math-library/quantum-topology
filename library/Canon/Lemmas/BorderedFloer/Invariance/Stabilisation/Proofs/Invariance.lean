/-
Invariance of the type A module under a stabilisation in the region of the basepoint.
-/
import Canon.Lemmas.BorderedFloer.Invariance.Stabilisation.Counts
import Canon.Lemmas.BorderedFloer.Invariance.Stabilisation.Pairs
import Canon.Lemmas.BorderedFloer.Transport.Proofs.Invariance

/-!
# Stabilisation invariance

A generic structure of a diagram and one of its stabilisation in the region of the basepoint can
be chosen to agree off that region.  Their type A modules are then literally the same, so if the
modules of each diagram do not depend on the generic structure, generic structures of the two
diagrams give homotopy equivalent modules.

## Main results

* `BorderedFloer.BaseStabilisation.typeAGenericEquivalent`: the equivalence.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer

noncomputable section

namespace BorderedFloer.BaseStabilisation

open AnalyticBorderedDiagram FloerAnalysis.Scaling ModuliTransport

variable {k : ℕ} {Z : PointedMatchedCircle k} {H H' : AnalyticBorderedDiagram Z}
  (e : BaseStabilisation H H')

/-- Over a set in the chart at the puncture the identification is holomorphic. -/
theorem splitMap {V : Set H.Surface} (hV : V ⊆ H.endChart.source) : SplitMap e.map V where
  subset := hV.trans e.source_endChart
  smooth := e.smooth
  smooth_symm := e.smooth_symm
  positive := e.positive
  mul_I a ha := by
    obtain ⟨-, -, -, h1, -⟩ := H.endChart_spec
    obtain ⟨-, -, -, -, h2⟩ := H'.endChart_spec
    have hev : ⇑e.map =ᶠ[𝓝 a] H'.endChart.symm ∘ H.endChart := by
      filter_upwards [H.endChart.open_source.mem_nhds (hV ha)] with b hb
      rw [Function.comp_apply, ← e.chart_eq b hb,
        H'.endChart.left_inv (e.chart_image ▸ mem_image_of_mem e.map hb)]
    have ht : H.endChart a ∈ H'.endChart.target := by
      rw [← e.chart_eq a (hV ha)]
      exact H'.endChart.map_source (e.chart_image ▸ mem_image_of_mem e.map (hV ha))
    have hd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (⇑e.map) a :=
      ((h2.mdifferentiableAt (H'.endChart.open_target.mem_nhds ht)).comp a
        (h1.mdifferentiableAt (H.endChart.open_source.mem_nhds (hV ha)))).congr_of_eventuallyEq hev
    exact ContinuousLinearMap.ext fun v => mfderiv_real_smul_I hd v

include e in
/-- **Stabilisation in the region of the basepoint.** If the type A module of each of the diagrams
does not depend on the generic structure and that of the first exists, then generic structures of
the two diagrams give homotopy equivalent modules. -/
theorem typeAGenericEquivalent (hs : TypeAGenericEquivalent H H)
    (hs' : TypeAGenericEquivalent H' H')
    (hA : H.HoldsForGenericStructure fun J => ∃ M, H.IsTypeAModule J M) :
    TypeAGenericEquivalent H H' := by
  intro V hV hp hcl
  obtain ⟨G, hG, hGd, hGP⟩ := hs V hV hp hcl
  refine ⟨G, hG, hGd, fun J hJ => ?_⟩
  have : T2Space H'.Surface := RiemannSurface.toT2Space
  obtain ⟨V₀, hV₀, hp₀, hcl₀⟩ := exists_splitRegion H
  have hV₀s : V₀ ⊆ H.endChart.source := subset_closure.trans hcl₀
  have hcl₀' : closure (e.map '' V₀) ⊆ H'.endChart.source := by
    rw [← e.chart_image]
    exact (closure_minimal (image_mono subset_closure)
      (((isClosed_closure (s := V₀)).isCompact).image_of_continuousOn
        (e.map.continuousOn.mono (hcl₀.trans e.source_endChart))).isClosed).trans (image_mono hcl₀)
  have ho : IsOpen (e.map '' V₀) :=
    e.map.isOpen_image_of_subset_source hV₀ (hV₀s.trans e.source_endChart)
  have hp₀' : H'.puncture ∈ e.map '' V₀ := ⟨_, hp₀, e.map_puncture⟩
  obtain ⟨G₁, hG₁, hG₁d, hG₁P⟩ :=
    holdsForGenericStructure_and H (hGP J hJ) hA V₀ hV₀ hp₀ hcl₀
  obtain ⟨G₂, hG₂, hG₂d, hG₂P⟩ := hs' (e.map '' V₀) ho hp₀' hcl₀'
  obtain ⟨J₀, hJ₀, J₀', hJ₀', hagree⟩ := exists_agree_of_dense (e.splitMap hV₀s)
    (isCompact_compl_baseRegion H) (fun a ha => e.mem_source ha) hG₁ hG₁d hG₂ hG₂d
  obtain ⟨he, M₀, hM₀⟩ := hG₁P J₀ hJ₀
  have hM₀' : H'.IsTypeAModule J₀'.1 M₀ :=
    e.isTypeAModule ⟨_, ho.mem_nhds hp₀', J₀'.2⟩ hagree hM₀
  intro W hW hpW hclW
  obtain ⟨G', hG', hG'd, hG'P⟩ := hG₂P J₀' hJ₀' W hW hpW hclW
  exact ⟨G', hG', hG'd, fun J' hJ' M M' hM hM' =>
    (he M M₀ hM hM₀).trans (hG'P J' hJ' M₀ M' hM₀' hM')⟩

end BorderedFloer.BaseStabilisation
