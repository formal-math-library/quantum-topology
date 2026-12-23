/-
Twisted extensions as topological groups.
-/
import Canon.Lemmas.AltlandZirnbauer.SymmetryClass
import Mathlib.Topology.Algebra.FilterBasis

/-!
# The topology of a twisted extension

In a `φ`-twisted extension of topological groups the circle carries its topology.  For a discrete
group `A` nothing is lost when topologies are left out: the extended group has exactly one topology
of this kind, and isomorphisms of extensions are homeomorphisms for it.

## Main results

* `AltlandZirnbauer.TwistedExtension.existsUnique_topology`: the topology.
* `AltlandZirnbauer.TwistedExtension.isHomeomorph_equiv`: isomorphisms are homeomorphisms.
-/

noncomputable section

open Filter Topology

namespace AltlandZirnbauer.TwistedExtension

variable {A : Type*} [Group A] {φ : A →* ℤˣ} {τ τ' : TwistedExtension φ}

/-- If the circle has its own topology in the extended group and the projection to the discrete
group `A` is continuous, the neighbourhoods of `1` are those in the circle. -/
theorem nhds_one_eq_map_inl [TopologicalSpace τ.carrier] (hi : IsEmbedding τ.ext.inl)
    (hr : @Continuous _ _ _ ⊥ τ.ext.rightHom) : 𝓝 (1 : τ.carrier) = map τ.ext.inl (𝓝 1) := by
  have ho : IsOpenEmbedding τ.ext.inl := by
    refine ⟨hi, ?_⟩
    rw [← MonoidHom.coe_range, τ.ext.range_inl_eq_ker_rightHom]
    let _ : TopologicalSpace A := ⊥
    have _ : DiscreteTopology A := ⟨rfl⟩
    exact (isOpen_discrete {1}).preimage hr
  rw [ho.map_nhds_eq, map_one]

/-- **The topology of a twisted extension** of a discrete group `A`: exactly one topology makes the
extended group a topological group in which the circle has its own topology and from which the
projection to `A` is continuous. -/
theorem existsUnique_topology (τ : TwistedExtension φ) :
    ∃! t : TopologicalSpace τ.carrier, @IsTopologicalGroup τ.carrier t _ ∧
      @IsEmbedding _ _ _ t τ.ext.inl ∧ @Continuous _ _ t ⊥ τ.ext.rightHom := by
  let B : GroupFilterBasis τ.carrier :=
    { sets := (map τ.ext.inl (𝓝 1)).sets
      nonempty := ⟨_, univ_mem⟩
      inter_sets := fun hU hV => ⟨_, inter_mem hU hV, subset_rfl⟩
      one' := fun hU => by simpa using mem_of_mem_nhds (mem_map.1 hU)
      mul' := fun {U} hU => by
        obtain ⟨V, hV, h1, hVU⟩ := exists_open_nhds_one_mul_subset (mem_map.1 hU)
        refine ⟨_, image_mem_map (hV.mem_nhds h1), ?_⟩
        rwa [← Set.image_mul, Set.image_subset_iff]
      inv' := fun {U} hU => by
        refine ⟨_, image_mem_map (inv_mem_nhds_one _ (mem_map.1 hU)), ?_⟩
        rintro _ ⟨z, hz, rfl⟩
        simpa using hz
      conj' := fun e {U} hU => by
        have hc : Continuous (signAct (φ (τ.ext.rightHom e))) := by
          unfold signAct
          fun_prop
        refine ⟨_, image_mem_map (hc.continuousAt.preimage_mem_nhds
          (t := τ.ext.inl ⁻¹' U) (by simpa [signAct] using mem_map.1 hU)), ?_⟩
        rintro _ ⟨z, hz, rfl⟩
        simpa [τ.conj_inl] using hz }
  let _ := B.topology
  have hB : 𝓝 (1 : τ.carrier) = map τ.ext.inl (𝓝 1) := by
    rw [B.nhds_one_eq]
    ext U
    exact ⟨fun ⟨V, hV, h⟩ => mem_of_superset hV h, fun h => ⟨U, h, subset_rfl⟩⟩
  refine ⟨B.topology, ⟨B.isTopologicalGroup, ⟨?_, τ.ext.inl_injective⟩, ?_⟩, ?_⟩
  · rw [IsTopologicalGroup.isInducing_iff_nhds_one, hB, comap_map τ.ext.inl_injective]
  · let _ : TopologicalSpace A := ⊥
    have _ : DiscreteTopology A := ⟨rfl⟩
    refine continuous_of_continuousAt_one τ.ext.rightHom ?_
    rw [ContinuousAt, hB, tendsto_map'_iff]
    simp [Function.comp_def]
  · rintro t ⟨ht, hi, hr⟩
    refine IsTopologicalGroup.ext ht B.isTopologicalGroup ?_
    rw [hB, nhds_one_eq_map_inl hi hr]

/-- Isomorphisms of twisted extensions are homeomorphisms for these topologies. -/
theorem isHomeomorph_equiv [TopologicalSpace τ.carrier] [IsTopologicalGroup τ.carrier]
    (hi : IsEmbedding τ.ext.inl) (hr : @Continuous _ _ _ ⊥ τ.ext.rightHom)
    [TopologicalSpace τ'.carrier] [IsTopologicalGroup τ'.carrier] (hi' : IsEmbedding τ'.ext.inl)
    (hr' : @Continuous _ _ _ ⊥ τ'.ext.rightHom) (f : τ.ext.Equiv τ'.ext) : IsHomeomorph f := by
  have h : map f (𝓝 1) = 𝓝 1 := by
    rw [nhds_one_eq_map_inl hi hr, nhds_one_eq_map_inl hi' hr', map_map]
    exact congrArg (map · _) f.inl_comm
  refine ⟨continuous_of_continuousAt_one f ?_, IsTopologicalGroup.isOpenMap_iff_nhds_one.2 h.ge,
    EquivLike.bijective f⟩
  rw [ContinuousAt, map_one]
  exact h.le

end AltlandZirnbauer.TwistedExtension
