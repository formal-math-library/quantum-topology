/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Bridge.GluedVector
import Canon.DefectTQFT.HQFT.Surgery.Proofs.RTTheory.Plain
import Canon.Lemmas.Bordism.CylinderUnitProduct

/-!
# Changing the extension data of the outgoing surface

In a graph functor a change of the Lagrangian subspace of an outgoing surface without marked
points, and of the weight, applies one map of the cylinder of the surface, the same for every
graph in the manifold; and this map is onto.

## Main results

* `ShortProofs.SurgeryHQFT.exists_map_rechoose`: one weight of the cylinder serves every graph.
* `ShortProofs.SurgeryHQFT.surjective_map_plain_rechoose`: the map of the cylinder is onto.
-/

open CategoryTheory MonoidalCategory AlgebraicTopology DGGPR BordismB Manifold Set Function
open DefectTQFT DefectTQFT.SurgeryHQFT DefectTQFT.MappingCylinder
open scoped Manifold ContDiff Topology

noncomputable section

universe w v u

namespace ShortProofs.SurgeryHQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {k : Type w}
  [Field k] {obj : DecoratedSurface C → ModuleCat.{w} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {ε : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty}
  (hZ : IsGraphFunctor obj map μ ε) {S T : DecoratedSurface C}

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A compact set off the outgoing end misses a thin collar of it. -/
theorem exists_collar_height {W : BordismB S.surface T.surface} {K : Set W.carrier}
    (hK : IsClosed K) (hoff : ∀ y, W.outCollar (halfLineMk 0, y) ∉ K) :
    ∃ δ > (0 : ℝ), ∀ p, W.outCollar p ∈ K → δ ≤ p.1.1 0 := by
  have hc : IsClosed (W.outCollar ⁻¹' K) :=
    hK.preimage W.isLocalDiffeomorph_outCollar.isLocalHomeomorph.continuous
  have hbox : IsCompact ((halfLineMk '' Icc (0 : ℝ) 1) ×ˢ (univ : Set T.surface.carrier)) :=
    (isCompact_Icc.image continuous_halfLineMk).prod isCompact_univ
  have hS : IsClosed ((fun p : EuclideanHalfSpace 1 × T.surface.carrier => p.1.1 0) ''
      (((halfLineMk '' Icc (0 : ℝ) 1) ×ˢ univ) ∩ W.outCollar ⁻¹' K)) :=
    ((hbox.inter_right hc).image (continuous_halfLineCoord.comp continuous_fst)).isClosed
  have h0 : (0 : ℝ) ∉ (fun p : EuclideanHalfSpace 1 × T.surface.carrier => p.1.1 0) ''
      (((halfLineMk '' Icc (0 : ℝ) 1) ×ˢ univ) ∩ W.outCollar ⁻¹' K) := by
    rintro ⟨p, ⟨-, hpK⟩, hp⟩
    exact hoff p.2 (eq_halfLineMk_zero_prod hp ▸ hpK)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hS.isOpen_compl 0 h0
  refine ⟨min δ 1, lt_min hδ one_pos, fun p hpK => le_of_not_gt fun hlt => ?_⟩
  have hp : 0 ≤ p.1.1 0 := halfLineCoord_nonneg p.1
  refine hball (show p.1.1 0 ∈ Metric.ball (0 : ℝ) δ from ?_) ⟨p, ⟨⟨⟨p.1.1 0, ⟨hp,
    (hlt.trans_le (min_le_right _ _)).le⟩, halfLineMk_coord p.1⟩, mem_univ _⟩, hpK⟩, rfl⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hp]
  exact hlt.trans_le (min_le_left _ _)

include hZ in
/-- A cylinder after a cobordism with a graph is the cobordism with the graph, read with the
other extension data. -/
theorem map_comp_plain_cylinder (hS : S.marks = ∅) (hT : T.marks = ∅)
    (W : BordismB S.surface T.surface)
    {L : Submodule ℝ (singularCohomologyB ℝ T.surface.carrier ℝ 1)}
    (hL : T.surface.IsLagrangianB L)
    {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ T.surface.carrier ℝ 1)}
    (hβ : T.surface.IsCupPairing (p := 1) (q := 1) ℝ β) {n n' m : ℤ}
    (hw : n' = n + m - β.maslovIndexB (W.pushLagrangian S.lagrangian) T.lagrangian
      ((BordismB.cylinder T.surface).pullLagrangian L))
    (G : CobordismGraph (S := S) (S' := T) W)
    (G' : CobordismGraph (S := S) (S' := rechoose T L hL) W) (hG : G'.figure = G.figure) :
    map (S := S) (T := rechoose T L hL) ⟨W, G', n'⟩ = map ⟨W, G, n⟩ ≫
      map (DecoratedCobordism.plain (S := T) (S' := rechoose T L hL) hT hT
        (BordismB.cylinder T.surface) m) := by
  have hsupp : G'.support = G.support := by
    rw [support_eq_of_figure hS hT G, support_eq_of_figure (T := rechoose T L hL) hS hT G', hG]
  have hoff : ∀ y, W.outCollar (halfLineMk 0, y) ∉ G.support := by
    intro y hy
    have hb : W.outCollar (halfLineMk 0, y) ∈ (𝓡∂ (2 + 1)).boundary W.carrier := by
      rw [W.boundary_eq]
      exact Or.inr ⟨_, by simp [halfLineMk], rfl⟩
    obtain ⟨h, q, hq, hqy⟩ := mem_iUnion.1 ((support_eq_of_marks_empty hS hT G).subset hy)
    rw [← hqy, ← W.range_boundaryMap] at hb
    obtain ⟨z, hz⟩ := hb
    exact G.chart_ne_boundaryMap h (G.support_subset_nhd hq) z hz.symm
  obtain ⟨δ, hδ, hK⟩ := exists_collar_height (G.isClosed_support (S := S)) hoff
  obtain ⟨σ, γ, -, -, hg⟩ := exists_isGluing_cylinder_shrink W (half_pos hδ)
  set j₀ : W.carrier → W.carrier := collarTwist (W.shrinkOutCollar (half_pos hδ)).outCollar σ
  have hcl : IsClosed (W.outCollar '' ((halfLineMk '' Icc (0 : ℝ) (δ / 2)) ×ˢ
      (univ : Set T.surface.carrier))) :=
    (((isCompact_Icc.image continuous_halfLineMk).prod isCompact_univ).image
      W.isLocalDiffeomorph_outCollar.isLocalHomeomorph.continuous).isClosed
  have hnear : ∀ z ∈ G.support, j₀ =ᶠ[𝓝 z] id := by
    intro z hz
    have hz' : z ∉ W.outCollar '' ((halfLineMk '' Icc (0 : ℝ) (δ / 2)) ×ˢ univ) := by
      rintro ⟨⟨r, y⟩, ⟨⟨t, ht, rfl⟩, -⟩, rfl⟩
      have h := hK _ hz
      change δ ≤ halfLineCoord (halfLineMk t) at h
      rw [halfLineCoord_mk_of_nonneg ht.1] at h
      linarith [ht.2]
    filter_upwards [hcl.isOpen_compl.mem_nhds hz'] with w hw
    refine collarTwist_of_notMem_range ?_ σ
    rintro ⟨p, rfl⟩
    obtain ⟨q, hq, hqp⟩ := shrunkCollar_mem_image W.outCollar (half_pos hδ) p
    exact hw ⟨q, ⟨⟨_, ⟨halfLineCoord_nonneg q.1, le_of_lt hq⟩,
      halfLineMk_coord q.1⟩, mem_univ _⟩, hqp⟩
  have hid : ∀ z ∈ G.support, j₀ z = z := fun z hz => (hnear z hz).eq_of_nhds
  have hfig : G.figure.map j₀ = G.figure := by
    refine Eq.trans ?_ (BordismFigure.map_id_eq G.figure)
    refine BordismFigure.map_congr (fun z hz => hnear _ (G.fst_mem_of_mem_figure hz).1)
      fun w hw q => hid _ ?_
    rw [support_eq_of_figure hS hT]
    exact Or.inr (mem_iUnion₂.2 ⟨w, hw, mem_range_self q⟩)
  obtain ⟨-, hinj, -⟩ := id hg
  have h0 := CobordismGraph.figure_withoutRibbons (C := C) (S := T) (S' := rechoose T L hL) hT hT
    (BordismB.cylinder T.surface)
  have h0s := CobordismGraph.support_withoutRibbons (C := C) (S := T) (S' := rechoose T L hL) hT hT
    (BordismB.cylinder T.surface)
  refine hZ.map_comp (S := S) (T := T) (U := rechoose T L hL) ⟨W, G, n⟩ _ ⟨W, G', n'⟩
    ⟨j₀, _, hg, ?_, ?_, ?_, β, hβ, hw⟩
  · refine hsupp.trans ?_
    refine Eq.trans ?_ (congrArg (j₀ '' G.support ∪ ·) ((congrArg (_ '' ·) h0s).trans
      (image_empty _)).symm)
    exact ((union_empty _).trans (EqOn.image_eq_self hid)).symm
  · have hG1 : G'.figure.1 = G.figure.1 := congrArg Prod.fst hG
    refine Eq.trans ?_ (congrArg₂ (· ∪ ·) (congrArg Prod.fst hfig).symm
      ((congrArg (fun F : BordismFigure C (BordismB.cylinder T.surface).carrier =>
        (BordismFigure.map (Y := W.carrier) _ F).1) h0).trans (image_empty _)).symm)
    refine Eq.trans (Set.ext fun z => ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩) (hG1.trans
      (union_empty _).symm)
    rintro ⟨y, hy⟩
    have hz := (G.fst_mem_of_mem_figure (hG1 ▸ h)).1
    have he : W.outCollar (halfLineMk 0, y) = z.1 := hinj.1 (hy.trans (hid _ hz).symm)
    exact hoff y (he ▸ hz)
  · refine Eq.trans ?_ (congrArg₂ (· ∪ ·) (congrArg Prod.snd hfig).symm
      ((congrArg (fun F : BordismFigure C (BordismB.cylinder T.surface).carrier =>
        (BordismFigure.map (Y := W.carrier) _ F).2) h0).trans (image_empty _)).symm)
    exact (congrArg Prod.snd hG).trans (union_empty _).symm

include hZ in
/-- **A change of the Lagrangian subspace of the outgoing surface and of the weight applies the
map of one cylinder**, whatever the graph. -/
theorem exists_map_rechoose (hS : S.marks = ∅) (hT : T.marks = ∅)
    (W : BordismB S.surface T.surface)
    {L : Submodule ℝ (singularCohomologyB ℝ T.surface.carrier ℝ 1)}
    (hL : T.surface.IsLagrangianB L) (n n' : ℤ) :
    ∃ m : ℤ, ∀ (G : CobordismGraph (S := S) (S' := T) W)
      (G' : CobordismGraph (S := S) (S' := rechoose T L hL) W), G'.figure = G.figure →
      map (S := S) (T := rechoose T L hL) ⟨W, G', n'⟩ = map ⟨W, G, n⟩ ≫
        map (DecoratedCobordism.plain (S := T) (S' := rechoose T L hL) hT hT
          (BordismB.cylinder T.surface) m) := by
  obtain ⟨β, hβ, -⟩ := T.isLagrangian
  refine ⟨n' - n + β.maslovIndexB (W.pushLagrangian S.lagrangian) T.lagrangian
    ((BordismB.cylinder T.surface).pullLagrangian L), fun G G' hG => ?_⟩
  exact map_comp_plain_cylinder hZ hS hT W hL hβ (by ring) G G' hG

include hZ in
/-- **The map of a cylinder which changes the Lagrangian subspace is onto.** -/
theorem surjective_map_plain_rechoose (hT : T.marks = ∅)
    {L : Submodule ℝ (singularCohomologyB ℝ T.surface.carrier ℝ 1)}
    (hL : T.surface.IsLagrangianB L) (m : ℤ) :
    Surjective (map (DecoratedCobordism.plain (S := T) (S' := rechoose T L hL) hT hT
      (BordismB.cylinder T.surface) m)).hom := by
  obtain ⟨β, hβ, -⟩ := T.isLagrangian
  let Cy := BordismB.cylinder T.surface
  have h := map_comp_plain_cylinder hZ (S := rechoose T L hL) (T := T) hT hT Cy hL hβ
    (n' := 0) (m := m)
    (n := β.maslovIndexB (Cy.pushLagrangian L) T.lagrangian (Cy.pullLagrangian L) - m)
    (by show (0 : ℤ) = _ - m + m - β.maslovIndexB (Cy.pushLagrangian L) _ _; ring)
    (CobordismGraph.withoutRibbons (S := rechoose T L hL) (S' := T) hT hT Cy)
    (CobordismGraph.withoutRibbons (S := rechoose T L hL) (S' := rechoose T L hL) hT hT Cy)
    ((CobordismGraph.figure_withoutRibbons (S := rechoose T L hL) (S' := rechoose T L hL)
        hT hT _).trans
      (CobordismGraph.figure_withoutRibbons (S := rechoose T L hL) (S' := T) hT hT _).symm)
  intro y
  refine ⟨(map (DecoratedCobordism.plain (S := rechoose T L hL) (S' := T) hT hT Cy
    (β.maslovIndexB (Cy.pushLagrangian L) T.lagrangian (Cy.pullLagrangian L) - m))).hom y, ?_⟩
  have h1 := h.symm.trans (map_plain_bordismCylinder hZ (S := rechoose T L hL) hT)
  exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h1) y)

end ShortProofs.SurgeryHQFT

end
