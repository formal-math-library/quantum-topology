/-
The topology of the total space of a principal bundle with a compact manifold of group elements.
-/
import Canon.Lemmas.Topology.FiberBundle.PrincipalBundle

/-!
# Countability and local compactness of total spaces

The total space of a principal bundle is locally the product of the base and the group, so it is
second countable when both are, and locally compact when both are.  This is what is needed to
exhaust the total space of a bundle over a second countable manifold by compact sets.

## Main results

* `PrincipalBundle.secondCountableTopology_totalSpace`: second countability.
* `PrincipalBundle.locallyCompactSpace_totalSpace`: local compactness.
-/

open Bundle Set Filter Topology TopologicalSpace

universe u

namespace PrincipalBundle

variable {G : Type*} [Group G] [TopologicalSpace G] {B : Type*} [TopologicalSpace B]
  (P : PrincipalBundle.{u} G B)

/-- The total space is second countable when the base and the group are. -/
theorem secondCountableTopology_totalSpace [SecondCountableTopology B]
    [SecondCountableTopology G] : SecondCountableTopology P.E := by
  choose e hb _ using P.exists_trivialization
  obtain ⟨s, hsc, hs⟩ :=
    isOpen_iUnion_countable (fun b => (e b).baseSet) fun b => (e b).open_baseSet
  have : Countable s := hsc.to_subtype
  have : ∀ b : s, SecondCountableTopology (P.proj ⁻¹' (e b).baseSet) := fun b =>
    ((e b).preimageHomeomorph subset_rfl).secondCountableTopology
  refine secondCountableTopology_of_countable_cover
    (fun b : s => (e b).open_baseSet.preimage P.continuous_proj) (eq_univ_of_forall fun p => ?_)
  have h : P.proj p ∈ ⋃ b ∈ s, (e b).baseSet := hs.symm ▸ mem_iUnion.2 ⟨_, hb (P.proj p)⟩
  simpa using h

/-- The total space is locally compact when the base and the group are. -/
theorem locallyCompactSpace_totalSpace [LocallyCompactSpace B] [LocallyCompactSpace G] :
    LocallyCompactSpace P.E := by
  refine ⟨fun p n hn => ?_⟩
  obtain ⟨e, hb, -⟩ := P.exists_trivialization (P.proj p)
  have ho := e.open_baseSet.preimage P.continuous_proj
  have : LocallyCompactSpace e.baseSet := e.open_baseSet.locallyCompactSpace
  have : LocallyCompactSpace (P.proj ⁻¹' e.baseSet) :=
    (e.preimageHomeomorph subset_rfl).isOpenEmbedding.locallyCompactSpace
  obtain ⟨k, hk, hkn, hkc⟩ := local_compact_nhds
    (x := (⟨p, hb⟩ : P.proj ⁻¹' e.baseSet))
    (continuous_subtype_val.continuousAt.preimage_mem_nhds hn)
  exact ⟨Subtype.val '' k, ho.isOpenMap_subtype_val.image_mem_nhds hk,
    image_subset_iff.2 hkn, hkc.image continuous_subtype_val⟩

end PrincipalBundle
