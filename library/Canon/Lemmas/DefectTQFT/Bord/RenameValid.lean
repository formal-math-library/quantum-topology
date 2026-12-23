/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.Bord.Validity

/-!
# Renamed bordisms

A decorated bordism with its vertices renamed is one, and is isomorphic to it relative to the
ends.

## Main results

* `DefectTQFT.Prebordism.IsDecorated.map`: the renamed bordism is decorated.
* `DefectTQFT.Prebordism.isoRelEnds_map`: it is isomorphic to the given one.
-/

open Finset

noncomputable section

universe u

namespace DefectTQFT

open StratifiedComplex

namespace Prebordism

variable {n : ℕ} {D : DefectData.{u} n} {M N : DefectObj D} {W : Prebordism M N} {r : ℕ → ℕ}

/-- The renamed bordism. -/
abbrev map (W : Prebordism M N) (r : ℕ → ℕ) : Prebordism M N :=
  mk (W.complex.map r) (r ∘ W.inMap) (r ∘ W.outMap)

/-- A bordism is isomorphic to the renamed one relative to the ends. -/
theorem isoRelEnds_map (hW : W.HasEnds) (hr : Set.InjOn r W.complex.vertices) :
    W.IsoRelEnds (W.map r) :=
  isoRelEnds_of_map hW hr rfl (fun _ _ => rfl) fun _ _ => rfl

/-- A renamed decorated bordism is decorated. -/
theorem IsDecorated.map (hW : W.IsDecorated) (hr : Set.InjOn r W.complex.vertices) :
    (W.map r).IsDecorated where
  injOn_in := hr.comp hW.injOn_in fun _ hv => inMap_mem_vertices hW.toHasEnds hv
  injOn_out := hr.comp hW.injOn_out fun _ hv => outMap_mem_vertices hW.toHasEnds hv
  label_in s hs := by
    rw [← image_image, complex_mk,
      label_map_image hr (subset_vertexFinset (image_in_mem_faces hW.toHasEnds hs))]
    exact hW.label_in s hs
  label_out s hs := by
    rw [← image_image, complex_mk,
      label_map_image hr (subset_vertexFinset (image_out_mem_faces hW.toHasEnds hs))]
    exact hW.label_out s hs
  disjoint_ends := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, he⟩
    exact Set.disjoint_left.1 hW.disjoint_ends ⟨a, ha, rfl⟩ ⟨b, hb,
      hr (outMap_mem_vertices hW.toHasEnds hb) (inMap_mem_vertices hW.toHasEnds ha) he⟩
  isModelled v hv hi ho := by
    rw [complex_mk, vertices_map hr] at hv
    obtain ⟨a, ha, rfl⟩ := hv
    exact (hW.isModelled a ha (fun ⟨b, hb, he⟩ => hi ⟨b, hb, congrArg r he⟩)
      fun ⟨b, hb, he⟩ => ho ⟨b, hb, congrArg r he⟩).map hr ha
  cone_in v hv := by
    have h := (hW.cone_in v hv).map (hr.mono vertices_link_subset)
    rw [← link_map hr (inMap_mem_vertices hW.toHasEnds hv)] at h
    exact h
  cone_out v hv := by
    have h := (hW.cone_out v hv).map (hr.mono vertices_link_subset)
    rw [← link_map hr (outMap_mem_vertices hW.toHasEnds hv)] at h
    exact h

end Prebordism

end DefectTQFT

end
