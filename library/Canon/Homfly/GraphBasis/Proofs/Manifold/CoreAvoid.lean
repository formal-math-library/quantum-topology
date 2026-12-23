/-
A graph in a bordism is moved off a closed curve inside.
-/
import Canon.DGGPR.Proofs.LawsHold.SupportClosed
import Canon.DGGPR.Proofs.Local.ChartDiffeo
import Canon.Homfly.GraphBasis.Proofs.Manifold.SpaceAvoid
import Canon.Lemmas.Manifold.ImplantOn

/-!
# A graph moved off a curve inside a bordism

Read in the chart of the graph, a curve inside a bordism meets the drawing in a compact part of
the open cube, where it is a countable union of smooth curves.  General position in space gives
an equivalence of the bordism with itself that carries the graph off the curve.

## Main results

* `SkeinStructure.GraphBasis.exists_bordismEquiv_disjoint_range`.
-/

open scoped Manifold ContDiff Topology
open RibbonGraphB.Diagram
open BordismB CategoryTheory MonoidalCategory DGGPR RibbonGraphB Set Function Filter

noncomputable section

universe v u

namespace SkeinStructure.GraphBasis

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface}

/-- Where the drawing reaches the compact set `A` of inner points it stays away from the faces. -/
private theorem isCompact_bad (T : CobordismGraph (S := S) (S' := S') W) (h : T.nhd.Nonempty)
    {A : Set W.carrier} (hA : IsCompact A)
    (hint : ∀ x ∈ A, (𝓡∂ (2 + 1)).IsInteriorPoint x) :
    IsCompact (T.diagram.support ∩ openCube ∩ T.chart h ⁻¹' A) := by
  set E := T.diagram.support ∩ openCube ∩ T.chart h ⁻¹' A
  refine T.diagram.isCompact_support.of_isClosed_subset
    (isClosed_of_closure_subset fun q hq => ?_) fun p hp => hp.1.1
  have hqs : q ∈ T.diagram.support :=
    T.diagram.isCompact_support.isClosed.closure_subset_iff.2 (fun p hp => hp.1.1) hq
  have : (𝓝[E] q).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hq
  obtain ⟨x, hxA, hx⟩ := hA.exists_clusterPt (f := map (T.chart h) (𝓝[E] q))
    (le_principal_iff.2 (mem_map.2 (mem_of_superset self_mem_nhdsWithin fun p hp => hp.2)))
  set l := 𝓝[E] q ⊓ comap (T.chart h) (𝓝 x)
  have hl : l.NeBot := by
    have : (map (T.chart h) l).NeBot := by
      rw [Filter.push_pull, inf_comm]
      exact hx
    exact this.of_map
  have hxl : Tendsto (T.chart h) l (𝓝 x) := tendsto_comap.mono_left inf_le_right
  have hlq : l ≤ 𝓝 q := inf_le_left.trans nhdsWithin_le_nhds
  rcases mem_openCube_or_face T.diagram hqs with hc | ⟨top, a, ha, rfl⟩
  · have hqN := T.support_subset_nhd ⟨hqs, hc⟩
    refine ⟨⟨hqs, hc⟩, ?_⟩
    have e : x = T.chart h q := tendsto_nhds_unique hxl
      ((T.mdifferentiableAt_chart h hqN).continuousAt.tendsto.mono_left hlq)
    rw [mem_preimage, ← e]
    exact hxA
  · exfalso
    have hlD : l ≤ 𝓟 (T.diagram.support ∩ openCube) :=
      inf_le_left.trans (inf_le_right.trans (principal_mono.2 inter_subset_left))
    have hbd : x ∈ (𝓡∂ (2 + 1)).boundary W.carrier := by
      rw [← W.range_boundaryMap]
      cases top
      · obtain ⟨p, hp, _, hend⟩ := T.bottom_end a ha
        exact ⟨Sum.inl p.pt, (hend.eq_of_tendsto
          W.isLocalDiffeomorph_inCollar.contMDiff.continuous W.injective_inCollar T.diagram ha
          hlq hlD hxl).symm⟩
      · obtain ⟨p, hp, _, hend⟩ := T.top_end a ha
        exact ⟨Sum.inr p.pt, (hend.eq_of_tendsto
          W.isLocalDiffeomorph_outCollar.contMDiff.continuous W.injective_outCollar T.diagram ha
          hlq hlD hxl).symm⟩
    exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 (hint x hxA) hbd

/-- **A graph moved off a curve.**  An equivalence of a bordism with itself carries a graph off
any smooth curve with compact image among the inner points. -/
theorem exists_bordismEquiv_disjoint_range (T : CobordismGraph (S := S) (S' := S') W)
    {κ : ℝ → W.carrier} (hκ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) ∞ κ) (hκc : IsCompact (range κ))
    (hint : ∀ s, (𝓡∂ (2 + 1)).IsInteriorPoint (κ s)) :
    ∃ (ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.carrier)
      (_ : CGP.IsBordismEquiv W W ψ), Disjoint (ψ '' T.support) (range κ) := by
  have hmarks : ∀ x ∈ T.support, x ∈ range κ →
      x ∈ ⋃ h, T.chart h '' (T.diagram.support ∩ openCube) := by
    rintro x hx ⟨s, rfl⟩
    have hni : κ s ∉ range W.boundaryMap := fun hb => by
      rw [W.range_boundaryMap] at hb
      exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 (hint s) hb
    rcases hx with (hx | ⟨y, -, hy⟩) | ⟨y, -, hy⟩
    · exact hx
    · exact absurd ⟨Sum.inl y, hy⟩ hni
    · exact absurd ⟨Sum.inr y, hy⟩ hni
  by_cases hne : T.nhd.Nonempty
  swap
  · refine ⟨Diffeomorph.refl _ _ _, CGP.isBordismEquiv_refl _, disjoint_left.2 fun x hx hx' => ?_⟩
    obtain ⟨y, hy, rfl⟩ := hx
    exact hne (mem_iUnion.1 (hmarks y hy hx')).choose
  set φ := T.chart hne
  set N := T.nhd ∩ openCube with hN
  have hNo : IsOpen N := T.isOpen_nhd.inter isOpen_openCube
  have hld : ∀ z ∈ N, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ φ z := fun z hz =>
    (isLocalDiffeomorphAt_chart T.isOpen_nhd (T.contMDiffOn_chart hne) (T.preservesAt_chart hne)
      hz.1).1
  have hinjN : InjOn φ N := (T.injOn_chart hne).mono inter_subset_left
  set E := T.diagram.support ∩ openCube ∩ φ ⁻¹' range κ
  have hE : IsCompact E := isCompact_bad T hne hκc (forall_mem_range.2 hint)
  have hsqc : IsCompact (unitSquare : Set (ℝ × ℝ)) := isCompact_Icc.prod isCompact_Icc
  have hP : ∀ c, T.diagram.plaque c '' unitSquare ⊆ T.diagram.support ∩ openCube := by
    rintro c _ ⟨q, hq, rfl⟩
    exact ⟨Or.inr (mem_iUnion.2 ⟨c, q, hq, rfl⟩), T.diagram.plaque_mem_openCube c q hq⟩
  have hsub : E ∪ (⋃ c, T.diagram.plaque c '' unitSquare) ⊆ N := union_subset
    (fun p hp => ⟨T.support_subset_nhd hp.1, hp.1.2⟩)
    (iUnion_subset fun c p hp => ⟨T.support_subset_nhd (hP c hp), (hP c hp).2⟩)
  obtain ⟨K₀, hK₀, hEK₀, hK₀N⟩ := exists_compact_between
    (hE.union (isCompact_iUnion fun c => hsqc.image (T.diagram.plaque_contDiff c).continuous))
    hNo hsub
  obtain ⟨K₁, hK₁, hK₀₁, hK₁N⟩ := exists_compact_between hK₀ hNo hK₀N
  have hcφ : ContinuousOn φ N := fun z hz => (hld z hz).contMDiffAt.continuousAt.continuousWithinAt
  set Γ := K₁ ∩ φ ⁻¹' range κ
  have hΓ : IsClosed Γ := (hcφ.mono hK₁N).preimage_isClosed_of_isClosed hK₁.isClosed hκc.isClosed
  have : Nonempty (ℝ × ℝ × ℝ) := ⟨0⟩
  obtain ⟨σ, hdet, hfix, hstrand, hplaque⟩ := exists_diffeomorph_avoid
    (γ := T.diagram.strand) T.diagram.strand_contDiff T.diagram.plaque_contDiff
    T.diagram.plaque_immersion
    (fun p hp p' hp' e => by
      obtain ⟨h1, h2⟩ := T.diagram.plaque_injective p.1 p'.1 p.2 p'.2 hp hp' e
      exact Prod.ext h1 h2)
    (isOpen_interior (s := K₁)) hK₀ hK₀₁
    (fun c p hp => hEK₀ (Or.inr (mem_iUnion.2 ⟨c, hp⟩))) hΓ
    (ι := Unit) (c := fun _ => invFunOn φ N ∘ κ) (D := fun _ => κ ⁻¹' (φ '' N))
    (fun _ => (Manifold.isOpen_image_of_isLocalDiffeomorphAt hNo hld).preimage hκ.continuous)
    (fun _ => contMDiffOn_iff_contDiffOn.1 fun s hs => by
      obtain ⟨z, hz, hzs⟩ := hs
      refine (ContMDiffAt.comp s ?_ hκ.contMDiffAt).contMDiffWithinAt
      rw [← hzs]
      exact (Manifold.isLocalDiffeomorphAt_invFunOn hNo hinjN hz (hld z hz)).contMDiffAt)
    (fun x hx => by
      obtain ⟨s, hs⟩ := hx.1.2
      exact mem_iUnion.2 ⟨(), s, ⟨x, hK₁N hx.1.1, hs.symm⟩, by
        show invFunOn φ N (κ s) = x
        rw [hs]
        exact hinjN.leftInvOn_invFunOn (hK₁N hx.1.1)⟩)
    fun r s hs hm => hEK₀ (Or.inl ⟨⟨Or.inl (mem_iUnion.2 ⟨r, s, hs, rfl⟩), (hK₁N hm.1).2⟩, hm.2⟩)
  obtain ⟨H, hH, happ, -, -⟩ := exists_chartDiffeo T.isOpen_nhd
    (T.contMDiffOn_chart hne) (T.injOn_chart hne) (T.preservesAt_chart hne) σ hdet hK₁
    (hK₁N.trans inter_subset_left) fun x hx => hfix x fun h => hx (interior_subset h)
  refine ⟨H, hH, disjoint_left.2 fun x hx hx' => ?_⟩
  obtain ⟨y, hy, rfl⟩ := hx
  rcases hy with (hy | ⟨b, -, rfl⟩) | ⟨b, -, rfl⟩
  · obtain ⟨h', q, ⟨hq, hqc⟩, rfl⟩ := mem_iUnion.1 hy
    rw [happ q (T.support_subset_nhd ⟨hq, hqc⟩)] at hx'
    have hσK : σ q ∈ K₁ := by
      by_contra hn
      have h2 : σ q = q := σ.injective (hfix _ fun h => hn (interior_subset h))
      rw [h2] at hn hx'
      exact hn (interior_subset (hK₀₁ (interior_subset (hEK₀ (Or.inl ⟨⟨hq, hqc⟩, hx'⟩)))))
    rcases hq with hq | hq
    · obtain ⟨r, s, hs, rfl⟩ := mem_iUnion.1 hq
      exact hstrand r s hs ⟨hσK, hx'⟩
    · obtain ⟨c, p, hp, rfl⟩ := mem_iUnion.1 hq
      exact hplaque c p hp ⟨hσK, hx'⟩
  · obtain ⟨s, hs⟩ := hx'
    rw [hH.apply_inEnd] at hs
    exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 (hint s)
      (show κ s ∈ (𝓡∂ (2 + 1)).boundary W.carrier by
        rw [hs, ← W.range_boundaryMap]; exact ⟨Sum.inl b, rfl⟩)
  · obtain ⟨s, hs⟩ := hx'
    rw [hH.apply_outEnd] at hs
    exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 (hint s)
      (show κ s ∈ (𝓡∂ (2 + 1)).boundary W.carrier by
        rw [hs, ← W.range_boundaryMap]; exact ⟨Sum.inr b, rfl⟩)

end SkeinStructure.GraphBasis

end
