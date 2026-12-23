/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.Union
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.JoinOriented
import Canon.Lemmas.AlgebraicTopology.LocalDetectionExcision
import Canon.Lemmas.Manifold.LocalCyclePush
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Unique.FillingUnion

/-!
# The orientation of a system in a gluing

A system in the gluing of two cobordisms with oriented systems in the two halves as parts is
oriented: at an inner point of a tetrahedron of a part its chain is the image of the chain of
that part, and every component of the interior has such a point.

## Main results

* `FieldTheoryResults.RimSystem.IsPart.isLocalCycleAt_chain`: the local class at inner points of a part.
* `FieldTheoryResults.RimSystem.isOriented_of_gluing`: a system with two oriented halves is oriented.
-/

open Function Set Filter AlgebraicTopology Module RibbonGraphB HQFT
open scoped Manifold ContDiff Topology

universe v'

noncomputable section

namespace FieldTheoryResults.RimSystem

open DefectTQFT DefectTQFT.TetraSystem

variable {W₁ W : HQFT.Cobordism.{0} 2} {B : Set W.W}
  {T : TetraSystem W₁.W ((𝓡∂ (2 + 1)).boundary W₁.W)}
  {U : TetraSystem W.W B} {j : C(W₁.W, W.W)} {ι : Fin T.card → Fin U.card}

/-- **At an inner point of a tetrahedron of an oriented part, carried by an orientation preserving
embedding, the chain of the whole is a local cycle.** -/
theorem IsPart.isLocalCycleAt_chain (h : IsPart T U j ι)
    (hsmooth : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j)
    (hpres : W₁.orientation.IsPreserving W.orientation j)
    (hT : T.IsOriented W₁.orientation.toOrientation) (t : Fin T.card) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ DualModel.openTetrahedron) :
    Manifold.IsLocalCycleAt W.orientation.toOrientation U.chain (U.chart (ι t) p) := by
  have hmem := openTetrahedron_mem_stdSimplex hp
  have hchart : U.chart (ι t) p = j (T.chart t p) := by
    rw [U.chart_of_mem hmem, T.chart_of_mem hmem, h.cell_eq]
  have hint : (𝓡∂ (2 + 1)).IsInteriorPoint (T.chart t p) := by
    show T.chart t p ∈ (𝓡∂ (2 + 1)).interior W₁.W
    rw [← (𝓡∂ (2 + 1)).compl_boundary, mem_compl_iff]
    intro hb
    obtain ⟨i, -, rfl⟩ := T.chart_mem_boundary (.inl hp) hb
    exact (hp i).ne' (by rw [bary_leg_one, Fin.insertNth_apply_same])
  have hpush : Manifold.IsLocalCycleAt W.orientation.toOrientation (singularChainPush 3 j T.chain)
      (j (T.chart t p)) :=
    ((Manifold.isFundamentalCycle_iff.1 hT).2.2 _ hint).push finrank_euclideanSpace_fin j hint
      (FieldTheoryResults.HQFTUnique.mapsTo_interior hsmooth hpres hint)
      ((hsmooth _).mdifferentiableAt (by simp))
      ((W₁.orientation.preservesAt_toOrientation_iff W.orientation _).2 (hpres _))
      fun y hy => h.injective hy
  rw [hchart]
  refine hpush.of_homologousRel ((HomologousRel.trans ?_ (h.homologousRel_chain t hp).symm))
  have := (T.homologousRel_chain t hp).singularChainPush_compl (f := j) h.injective
  rw [image_singleton, singularChainPush_single] at this
  convert this using 1
  refine congrArg (Finsupp.single · _) (SingularSimplex.ext_toMap fun w => ?_)
  rw [toMap_singularSimplexMap, SingularSimplex.toMap_ofMap, SingularSimplex.toMap_ofMap]

variable {X : Type v'} [TopologicalSpace X] {x : X}

/-- **A system whose two halves in a gluing are oriented is oriented.** -/
theorem isOriented_of_gluing {V₀ V₁ V : XCobordism.{0} X x 2}
    {f : V₀.xBase₁.XHomeomorph V₁.xBase₀} (D : XCobordism.Gluing V₀ V₁ V f)
    {T₀ : TetraSystem V₀.W ((𝓡∂ (2 + 1)).boundary V₀.W)}
    {T₁ : TetraSystem V₁.W ((𝓡∂ (2 + 1)).boundary V₁.W)}
    {U : TetraSystem V.W ((𝓡∂ (2 + 1)).boundary V.W)} (e : Fin T₀.card ⊕ Fin T₁.card ≃ Fin U.card)
    (h₀ : IsPart T₀ U ⟨D.j₀, D.isClosedEmbedding₀.continuous⟩ (e ∘ Sum.inl))
    (h₁ : IsPart T₁ U ⟨D.j₁, D.isClosedEmbedding₁.continuous⟩ (e ∘ Sum.inr))
    (hT₀ : T₀.IsOriented V₀.orientation.toOrientation)
    (hT₁ : T₁.IsOriented V₁.orientation.toOrientation) :
    U.IsOriented V.orientation.toOrientation := by
  have hbd := U.boundary_chain_mem
    ((𝓡∂ (2 + 1)).isClosed_boundary (by simp : (∞ : ℕ∞ω) ≠ 0))
  refine Manifold.isFundamentalCycle_iff.2 ⟨finrank_euclideanSpace_fin, hbd, fun z hz => ?_⟩
  have : LocallyConnectedSpace V.W :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (2 + 1)) V.W
  set O := connectedComponentIn ((𝓡∂ (2 + 1)).interior V.W) z
  have hO : IsOpen O :=
    ((𝓡∂ (2 + 1)).isOpen_interior (by simp : (∞ : ℕ∞ω) ≠ 0)).connectedComponentIn
  have hzO : z ∈ O := mem_connectedComponentIn hz
  have hOi : O ⊆ (𝓡∂ (2 + 1)).interior V.W := connectedComponentIn_subset _ _
  obtain ⟨u, y, hy⟩ := U.cell_surjective z
  -- an inner point of a tetrahedron over the component
  obtain ⟨p, hp, hpO⟩ : ∃ p ∈ DualModel.openTetrahedron, U.chart u p ∈ O := by
    set q : ℝ × ℝ × ℝ := ∑ i, y i • DualModel.vertex i
    have hq : DualModel.bary q = y := DualModel.bary_combination _ y.2.2
    have hqz : U.chart u q = z := by
      rw [U.chart_of_mem (hq ▸ y.2), ← hy]
      exact congrArg (U.cell u) (Subtype.ext hq)
    have hopen : ∀ r ∈ Ioc (0 : ℝ) 1, (1 - r) • q ∈ DualModel.openTetrahedron := fun r hr i => by
      have e : DualModel.bary ((1 - r) • q) i = (1 - r) * DualModel.bary q i + r / 4 := by
        fin_cases i <;> simp [DualModel.bary] <;> ring
      rw [e, hq]
      exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hr.2) (y.2.1 i))
        (div_pos hr.1 (by norm_num))
    have hlim : Tendsto (fun r : ℝ => U.chart u ((1 - r) • q)) (𝓝[Ioc 0 1] (0 : ℝ)) (𝓝 z) := by
      rw [← hqz]
      refine (U.continuousOn_chart u q
        (show DualModel.bary q ∈ stdSimplex ℝ (Fin 4) by rw [hq]; exact y.2)).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · exact ((show Continuous fun r : ℝ => (1 - r) • q by fun_prop).tendsto' 0 q (by simp)
          ).mono_left nhdsWithin_le_nhds
      · exact eventually_mem_nhdsWithin.mono fun r hr =>
          openTetrahedron_mem_stdSimplex (hopen r hr)
    have : (𝓝[Ioc 0 1] (0 : ℝ)).NeBot := left_nhdsWithin_Ioc_neBot zero_lt_one
    obtain ⟨r, hrO, hr⟩ := ((hlim.eventually (hO.mem_nhds hzO)).and
      eventually_mem_nhdsWithin).exists
    exact ⟨_, hopen r hr, hrO⟩
  refine Manifold.IsLocalCycleAt.of_isPreconnected finrank_euclideanSpace_fin hO
    isPreconnected_connectedComponentIn (fun w hw => hOi hw)
    (singularChainsIn_mono (fun w hw hwO => ?_) 2 hbd) hpO hzO ?_
  · have := hOi hwO
    rw [← (𝓡∂ (2 + 1)).compl_boundary, mem_compl_iff] at this
    exact this hw
  · obtain ⟨t | t, rfl⟩ := e.surjective u
    · exact h₀.isLocalCycleAt_chain D.contMDiff₀ D.isPreserving₀ hT₀ t hp
    · exact h₁.isLocalCycleAt_chain D.contMDiff₁ D.isPreserving₁ hT₁ t hp

end FieldTheoryResults.RimSystem

end
