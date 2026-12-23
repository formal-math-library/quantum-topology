/-
Regular coverings of topological manifolds with a countable group.
-/
import Canon.Lemmas.Covering.FiniteCoveringManifold
import Canon.Lemmas.TopManifold.Basic

/-!
# Regular coverings of manifolds

A regular covering of a topological manifold, connected or not, is a manifold if its group is
countable.

## Main results

* `IsAddQuotientCoveringMap.secondCountableTopology`
* `IsAddQuotientCoveringMap.isTopologicalManifold`
-/

open Set TopManifold

namespace IsAddQuotientCoveringMap

variable {E X G : Type*} [TopologicalSpace E] [TopologicalSpace X] [AddGroup G] [Countable G]
  [AddAction G E] {p : E → X} (hp : IsAddQuotientCoveringMap p G)
include hp

/-- A regular covering of a second countable space with a countable group is second countable. -/
theorem secondCountableTopology [SecondCountableTopology X] : SecondCountableTopology E := by
  have := hp.toContinuousConstVAdd
  choose f hf hfp using hp.isCoveringMap.isLocalHomeomorph
  obtain ⟨T, hT, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable (fun e => p '' (f e).source)
    fun e => hp.isCoveringMap.isLocalHomeomorph.isOpenMap _ (f e).open_source
  have := hT.to_subtype
  let Φ : ∀ i : G × T, OpenPartialHomeomorph E X := fun i =>
    (Homeomorph.vadd i.1).toOpenPartialHomeomorph.trans (f i.2)
  have : ∀ i, SecondCountableTopology (Φ i).source := fun i =>
    (Φ i).isOpenEmbedding_restrict.secondCountableTopology
  refine TopologicalSpace.secondCountableTopology_of_countable_cover (fun i => (Φ i).open_source)
    (eq_univ_of_forall fun e => ?_)
  have he : p e ∈ ⋃ e ∈ T, p '' (f e).source := by
    rw [hTU]
    exact mem_iUnion.2 ⟨e, e, hf e, rfl⟩
  obtain ⟨t, ht, y, hy, hye⟩ := mem_iUnion₂.1 he
  obtain ⟨g, rfl⟩ := hp.apply_eq_iff_mem_orbit.1 hye
  exact mem_iUnion.2 ⟨(g, ⟨t, ht⟩), by simpa [Φ] using hy⟩

/-- **A regular covering of a manifold** with a countable group is a manifold. -/
theorem isTopologicalManifold {n : ℕ} [NeZero n] (hX : IsTopologicalManifold n X) :
    IsTopologicalManifold n E := by
  have := hX.1
  have := hX.2.1
  have := hp.secondCountableTopology
  have := hp.isCoveringMap.t2Space
  refine isTopologicalManifold_of_forall_exists_chart fun e => ?_
  obtain ⟨f, he, hf⟩ := hp.isCoveringMap.isLocalHomeomorph e
  obtain ⟨Φ, hΦ⟩ := hX.exists_halfSpace_chart (p e)
  exact ⟨f.trans Φ, he, show f e ∈ Φ.source by rwa [← hf]⟩

end IsAddQuotientCoveringMap
