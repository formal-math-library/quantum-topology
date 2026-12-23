/-
Open subsets of paracompact Hausdorff manifolds are paracompact.
-/
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.ShrinkingLemma
import Mathlib.Topology.Sets.Opens

/-!
# Open subsets of paracompact manifolds

A space is paracompact as soon as it has a locally finite cover by open paracompact subspaces
that can be shrunk, with closures inside the members, to another cover.  A paracompact Hausdorff
space with charts in a locally compact second countable space has such covers, by domains of
charts, and so has each of its open subsets: every open subset of it is paracompact.

## Main results

* `FactorizationHomology.paracompactSpace_of_locallyFinite_cover`: the gluing criterion.
* `FactorizationHomology.paracompactSpace_opens`: an open subset of a paracompact Hausdorff
  space with charts in a locally compact second countable space is paracompact.
-/

universe v

open Set Topology

namespace FactorizationHomology

/-- A space is paracompact if it has a locally finite family of open subsets `V x`, each a
paracompact subspace, and open subsets `V' x` that cover the space, with the closure of `V' x`
contained in `V x`. -/
theorem paracompactSpace_of_locallyFinite_cover {X ι : Type v} [TopologicalSpace X]
    (V V' : ι → Set X) (hV : ∀ x, IsOpen (V x)) (hVf : LocallyFinite V)
    (hV' : ∀ x, IsOpen (V' x)) (hVV' : ∀ x, closure (V' x) ⊆ V x) (hcover : ⋃ x, V' x = univ)
    (hpara : ∀ x, ParacompactSpace (V x)) : ParacompactSpace X := by
  refine ⟨fun α s hs hsc => ?_⟩
  have href : ∀ x : ι, ∃ t : α → Set (V x), (∀ a, IsOpen (t a)) ∧ ⋃ a, t a = univ ∧
      LocallyFinite t ∧ ∀ a, t a ⊆ Subtype.val ⁻¹' s a := fun x =>
    have := hpara x
    precise_refinement (fun a => (Subtype.val ⁻¹' s a : Set (V x)))
      (fun a => (hs a).preimage continuous_subtype_val)
      (by rw [← preimage_iUnion, hsc, preimage_univ])
  choose t hto htc htf hts using href
  refine ⟨ι × α, fun p => Subtype.val '' t p.1 p.2 ∩ V' p.1, fun p => ?_, ?_, ?_, fun p => ?_⟩
  · exact ((hV p.1).isOpenMap_subtype_val _ (hto p.1 p.2)).inter (hV' p.1)
  · refine eq_univ_of_forall fun y => ?_
    obtain ⟨x, hx⟩ := mem_iUnion.1 (hcover ▸ mem_univ y)
    have hyV : y ∈ V x := hVV' x (subset_closure hx)
    obtain ⟨a, ha⟩ := mem_iUnion.1 ((htc x) ▸ mem_univ (⟨y, hyV⟩ : V x))
    exact mem_iUnion.2 ⟨(x, a), ⟨⟨y, hyV⟩, ha, rfl⟩, hx⟩
  · intro y
    obtain ⟨N₀, hN₀, hF⟩ := hVf y
    have key : ∀ x : ι, ∃ N ∈ 𝓝 y,
        {a : α | ((Subtype.val '' t x a ∩ V' x) ∩ N).Nonempty}.Finite := by
      intro x
      by_cases hy : y ∈ V x
      · obtain ⟨N', hN', hfin⟩ := htf x ⟨y, hy⟩
        refine ⟨Subtype.val '' N', (hV x).isOpenMap_subtype_val.image_mem_nhds hN', ?_⟩
        refine hfin.subset fun a ha => ?_
        obtain ⟨z, ⟨⟨z₁, hz₁, rfl⟩, -⟩, ⟨z₂, hz₂, hz₂z⟩⟩ := ha
        obtain rfl : z₂ = z₁ := Subtype.ext hz₂z
        exact ⟨z₂, hz₁, hz₂⟩
      · refine ⟨(closure (V' x))ᶜ, isClosed_closure.isOpen_compl.mem_nhds
          fun hy' => hy (hVV' x hy'), ?_⟩
        convert Set.finite_empty
        refine eq_empty_iff_forall_notMem.2 fun a ha => ?_
        obtain ⟨z, ⟨-, hz⟩, hz'⟩ := ha
        exact hz' (subset_closure hz)
    choose N hN hfin using key
    refine ⟨N₀ ∩ ⋂ x ∈ {x | (V x ∩ N₀).Nonempty}, N x,
      Filter.inter_mem hN₀ ((Filter.biInter_mem hF).2 fun x _ => hN x), ?_⟩
    refine (hF.biUnion fun x _ => (hfin x).image (Prod.mk x)).subset ?_
    rintro ⟨x, a⟩ ⟨z, ⟨⟨z₁, hz₁, rfl⟩, hzV'⟩, hzN₀, hzN⟩
    have hx : (V x ∩ N₀).Nonempty := ⟨z₁, z₁.2, hzN₀⟩
    refine mem_biUnion hx ⟨a, ⟨z₁, ⟨⟨z₁, hz₁, rfl⟩, hzV'⟩, ?_⟩, rfl⟩
    exact mem_iInter₂.1 hzN x hx
  · exact ⟨p.2, fun y hy => by
      obtain ⟨⟨z, hz, rfl⟩, -⟩ := hy
      exact hts p.1 p.2 hz⟩

/-- An open subset of a paracompact Hausdorff space that has charts in a locally compact second
countable space is paracompact. -/
theorem paracompactSpace_opens {H : Type*} {M : Type v} [TopologicalSpace H] [TopologicalSpace M]
    [ChartedSpace H M] [LocallyCompactSpace H] [SecondCountableTopology H] [T2Space M]
    [ParacompactSpace M] (U : TopologicalSpace.Opens M) : ParacompactSpace U := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨W, hWo, hWc, hWf, hWs⟩ := precise_refinement (fun x : M => (chartAt H x).source)
    (fun x => (chartAt H x).open_source)
    (eq_univ_of_forall fun x => mem_iUnion.2 ⟨x, mem_chart_source H x⟩)
  obtain ⟨W', hW'c, hW'o, hW'W⟩ := exists_iUnion_eq_closure_subset hWo
    (fun x => hWf.point_finite x) hWc
  refine paracompactSpace_of_locallyFinite_cover (X := U) (ι := M)
    (fun x => Subtype.val ⁻¹' W x) (fun x => Subtype.val ⁻¹' W' x)
    (fun x => (hWo x).preimage continuous_subtype_val)
    (hWf.preimage_continuous continuous_subtype_val)
    (fun x => (hW'o x).preimage continuous_subtype_val)
    (fun x => (continuous_subtype_val.closure_preimage_subset _).trans
      (preimage_mono (hW'W x)))
    (by rw [← preimage_iUnion, hW'c, preimage_univ]) fun x => ?_
  have : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  have : LocallyCompactSpace (Subtype.val ⁻¹' W x : Set U) :=
    ((hWo x).preimage continuous_subtype_val).locallyCompactSpace
  let j : (Subtype.val ⁻¹' W x : Set U) → (chartAt H x).target := fun y =>
    ⟨chartAt H x (y : U), (chartAt H x).map_source (hWs x y.2)⟩
  have hj : IsInducing j := by
    have h1 : IsInducing fun y : (Subtype.val ⁻¹' W x : Set U) =>
        (⟨((y : U) : M), hWs x y.2⟩ : (chartAt H x).source) :=
      (IsInducing.subtypeVal.comp IsInducing.subtypeVal).codRestrict _
    exact ((chartAt H x).toHomeomorphSourceTarget.isInducing.comp h1)
  have : SecondCountableTopology (Subtype.val ⁻¹' W x : Set U) := hj.secondCountableTopology
  infer_instance

end FactorizationHomology
