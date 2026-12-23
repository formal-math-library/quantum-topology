/-
A compact connected set around a compact set in a connected open set of a surface.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Compact connected sets in connected open sets

A compact subset of a connected open subset of a surface lies in a compact connected subset of
it: finitely many coordinate discs cover it, and paths join them.

## Main results

* `FloerAnalysis.Stab.exists_isCompact_isPreconnected`: the statement.
-/

open Set Metric Topology

namespace FloerAnalysis.Stab

/-- **A compact connected set around a compact set.** -/
theorem exists_isCompact_isPreconnected {S : Type*} [TopologicalSpace S] [T2Space S]
    [ChartedSpace ℂ S] {U K : Set S} (hU : IsOpen U) (hUc : IsPreconnected U) (hK : IsCompact K)
    (hKU : K ⊆ U) {x₀ : S} (hx₀ : x₀ ∈ U) :
    ∃ L, IsCompact L ∧ IsPreconnected L ∧ L ⊆ U ∧ K ⊆ L ∧ x₀ ∈ L := by
  have : LocallyPathConnectedSpace S := ChartedSpace.locallyPathConnectedSpace ℂ S
  have hpc : IsPathConnected U := hU.isConnected_iff_isPathConnected.1 ⟨⟨x₀, hx₀⟩, hUc⟩
  have hdisc : ∀ x ∈ U, ∃ C, IsCompact C ∧ IsPreconnected C ∧ C ⊆ U ∧ C ∈ 𝓝 x ∧ x ∈ C := by
    intro x hx
    set e := chartAt ℂ x with he
    have hxe : x ∈ e.source := mem_chart_source ℂ x
    obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.1
      ((e.isOpen_inter_preimage_symm hU).mem_nhds
        ⟨e.map_source hxe, show e.symm (e x) ∈ U by rwa [e.left_inv hxe]⟩)
    refine ⟨e.symm '' closedBall (e x) r,
      (isCompact_closedBall _ _).image_of_continuousOn
        (e.continuousOn_symm.mono fun w hw => (hsub hw).1),
      (convex_closedBall _ _).isPreconnected.image _
        (e.continuousOn_symm.mono fun w hw => (hsub hw).1),
      image_subset_iff.2 fun w hw => (hsub hw).2, ?_,
      ⟨e x, mem_closedBall_self hr.le, e.left_inv hxe⟩⟩
    have hev : e ⁻¹' closedBall (e x) r ∈ 𝓝 x :=
      (e.continuousAt hxe).preimage_mem_nhds (closedBall_mem_nhds _ hr)
    filter_upwards [e.open_source.mem_nhds hxe, hev] with y hy hy'
    exact ⟨e y, hy', e.left_inv hy⟩
  choose! C hCc hCp hCU hCn hCx using hdisc
  obtain ⟨t, htK, hKt⟩ := hK.elim_nhds_subcover C fun x hx => hCn x (hKU hx)
  have hJ : ∀ x ∈ t, JoinedIn U x₀ x := fun x hx => hpc.joinedIn _ hx₀ _ (hKU (htK x hx))
  choose γ hγ using hJ
  set T : Option t → Set S := fun o =>
    o.elim {x₀} fun x => range (γ x.1 x.2) ∪ C x.1 with hT
  refine ⟨⋃ o, T o, isCompact_iUnion fun o => ?_, ?_, iUnion_subset fun o => ?_,
    fun y hy => ?_, mem_iUnion.2 ⟨none, rfl⟩⟩
  · cases o with
    | none => exact isCompact_singleton
    | some x => exact (isCompact_range (γ x.1 x.2).continuous).union (hCc _ (hKU (htK _ x.2)))
  · refine isPreconnected_iUnion ⟨x₀, mem_iInter.2 fun o => ?_⟩ fun o => ?_
    · cases o with
      | none => rfl
      | some x => exact Or.inl ⟨0, (γ x.1 x.2).source⟩
    · cases o with
      | none => exact isPreconnected_singleton
      | some x =>
        exact (isPreconnected_range (γ x.1 x.2).continuous).union x.1 ⟨1, (γ x.1 x.2).target⟩
          (hCx _ (hKU (htK _ x.2))) (hCp _ (hKU (htK _ x.2)))
  · cases o with
    | none => exact singleton_subset_iff.2 hx₀
    | some x => exact union_subset (range_subset_iff.2 (hγ x.1 x.2)) (hCU _ (hKU (htK _ x.2)))
  · obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hKt hy)
    exact mem_iUnion.2 ⟨some ⟨x, hx⟩, Or.inr hyx⟩

end FloerAnalysis.Stab
