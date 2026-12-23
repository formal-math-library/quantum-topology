/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.RenamedComplex
import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.RenamedValue

/-!
# Carried complexes with values under renamings

A renaming of the vertices that keeps their carriers keeps a carried complex with its value.

## Main results

* `DefectTQFT.IsCarriedNet.map`.
-/

universe u

open Finset

noncomputable section

namespace DefectTQFT

open StratifiedComplex GraphChoices

variable {k : Type u} [Field k] {W K : StratifiedComplex (trivialRTLabel k) 0} {E : NetEnds k}
  {car car' : ℕ → Finset ℕ} {v : k} {f : ℕ → ℕ} (hf : Set.InjOn f K.vertices)
  (hcar : ∀ x ∈ K.vertices, car' (f x) = car x)
include hf hcar

theorem mem_pullback_map {g g' : Finset ℕ → Finset ℕ} (t : Finset ℕ) :
    t ∈ (E.pullback (K.map f) car' g').faces ↔
      ∃ s ∈ (E.pullback K car g).faces, s.image f = t := by
  simp only [NetEnds.pullback, mem_filter, mem_faceFinset]
  refine ⟨fun ⟨ht, htE⟩ => ?_, ?_⟩
  · obtain ⟨s, hs, rfl⟩ := exists_of_mem_faces_map ht
    exact ⟨s, ⟨hs, biUnion_image_carrier hcar hs ▸ htE⟩, rfl⟩
  · rintro ⟨s, ⟨hs, hsE⟩, rfl⟩
    exact ⟨(mem_faces_map hf).2 ⟨s, hs, rfl⟩, (biUnion_image_carrier hcar hs).symm ▸ hsE⟩

/-- A renaming that keeps the carriers keeps a carried complex with its value. -/
theorem IsCarriedNet.map (h : IsCarriedNet W E car v K) :
    IsCarriedNet W E car' v (K.map f) := by
  classical
  have hmem := fun g g' => mem_pullback_map (E := E) hf hcar (g := g) (g' := g')
  have hsub : ∀ g, ↑(E.pullback K car g).faces ⊆ K.faces := fun g s hs =>
    mem_faceFinset.1 (mem_filter.1 hs).1
  have hnum : ∀ g g', ∀ x, ∀ s ∈ (E.pullback K car g).faces, x ∈ s →
      (E.pullback (K.map f) car' g').number (f x) (s.image f) =
        (E.pullback K car g).number x s := fun g g' x s hs hx => by
    simp only [NetEnds.pullback]
    rw [hcar x (mem_vertices_of_mem (hsub g hs) hx), biUnion_image_carrier hcar (hsub g hs)]
  obtain ⟨c, hc, hval⟩ := h.exists_value
  obtain ⟨c', hcc, hgerm⟩ := exists_renamed hf c
  refine ⟨h.isCarried.map hf hcar, h.isOrientedBy.map hf hcar h.isCarried,
    h.hasFacets.map hf (hmem id id), ?_, c',
    hc.renamed (hf := hf) hcc hgerm (hsub id) (hmem id id) (hnum id id), fun a' ha' g' hg' => ?_⟩
  · obtain ⟨g, hg⟩ := h.exists_segments
    refine ⟨fun ε => (g ε).image f, fun ε hε hc => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hg ε hε hc
    exact ⟨(mem_faces_map hf).2 ⟨_, h1, rfl⟩, (card_image_of_mem hf h1).trans h2,
      (biUnion_image_carrier hcar h1).trans h3⟩
  · let g : Finset ℕ → Finset ℕ := fun ε =>
      if hε : ∃ s ∈ K.faces, s.image f = g' ε then hε.choose else ∅
    have hgiff : ∀ {s}, s ∈ K.faces → ∀ ε, (g ε = s ↔ g' ε = s.image f) := fun {s} hs ε => by
      simp only [g]
      split
      next hε =>
        exact ⟨fun h' => h' ▸ hε.choose_spec.2.symm,
          fun h' => eq_of_image_eq hf hε.choose_spec.1 hs (hε.choose_spec.2.trans h')⟩
      next hε =>
        exact ⟨fun h' => ((nonempty_of_mem_faces hs).ne_empty h'.symm).elim,
          fun h' => (hε ⟨s, hs, h'.symm⟩).elim⟩
    have hg : IsSegmentChoice E K car g := fun ε hε hc => by
      obtain ⟨h1, h2, h3⟩ := hg' ε hε hc
      obtain ⟨s, hs, hse⟩ := exists_of_mem_faces_map h1
      rw [(hgiff hs ε).2 hse.symm]
      exact ⟨hs, (card_image_of_mem hf hs).symm.trans (hse ▸ h2),
        (biUnion_image_carrier hcar hs).symm.trans (hse ▸ h3)⟩
    let eS := Equiv.ofBijective _ (strata_map hf).surfaceMap_bijective
    let a : SurfaceVertex K → SurfaceCell K := fun z =>
      eS.symm (a' ((strata_map hf).surfaceVertexMap z))
    have haimg : ∀ z, (strata_map hf).surfaceMap (a z) =
        a' ((strata_map hf).surfaceVertexMap z) := fun z => eS.apply_symm_apply _
    have ha : ∀ z, z.1.1 ∈ (a z).cell ∧ (a z).label = z.1.2 := fun z => by
      obtain ⟨h1, h2⟩ := ha' ((strata_map hf).surfaceVertexMap z)
      rw [← haimg z] at h1 h2
      refine ⟨?_, h2⟩
      obtain ⟨x, hx, hxz⟩ := mem_image.1 h1
      have hz : z.1.1 ∈ K.vertices := mem_faces.2 (by rw [z.2]; rfl)
      exact hf (mem_vertices_of_mem (a z).mem_faces hx) hz hxz ▸ hx
    rw [← hval a ha g hg]
    refine netValue_renamed hf
      (c := (c.1, c.2.1, a, c.2.2.2)) (c' := (c'.1, c'.2.1, a', c'.2.2.2))
      ⟨hcc.number, hcc.turn, fun z => (haimg z).symm, hcc.mapsTo⟩
      (hsub g) (hmem g g') (fun σ s hs => ?_) fun x hx => ?_
    · simp only [NetEnds.pullback]
      rw [biUnion_image_carrier hcar (hsub g hs)]
      exact if_congr ((hgiff (hsub g hs) _).symm) rfl rfl
    · simp only [NetEnds.pullback]
      rw [hcar x (mem_vertices_of_mem (hsub g hx) (mem_singleton_self x))]

end DefectTQFT
