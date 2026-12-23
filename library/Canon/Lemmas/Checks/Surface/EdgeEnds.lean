/-
The ends of the edges of an ideal triangulation of a punctured surface.
-/
import Canon.Lemmas.FurtherNotions.LocallyPlanar.EdgeEnds
import Canon.Lemmas.FurtherNotions.LocallyPlanar.Simple
import Canon.Lemmas.Surface.IdealTriangulationExistence

/-!
# The ends of the edges

The triangles of an ideal triangulation of a punctured surface close up in the closed surface, and
the ends of an edge are the corners at the two ends of any of its sides.

## Main results

* `Checks.LocallyPlanar.exists_closedTriangles`: the closed triangles.
* `Checks.LocallyPlanar.ends_of_three`: in a surface with three punctures, when one triangle has all
  edges among its sides, the three edges join the punctures in pairs.
-/

open Set Topology Surface FurtherNotions.LocallyPlanar

namespace Checks.LocallyPlanar

variable {S Sbar F E : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar} {g n : ℕ}

/-- An ideal triangulation of a punctured surface comes from closed triangles with their corners at
the punctures, and the ends of an edge are the corners at the two ends of any of its sides. -/
theorem exists_closedTriangles (h : IsPuncturedSurface ι g n) (T : IdealTriangulation S F E) :
    ∃ T' : PuncturedIdealTriangulation Sbar (range ι)ᶜ F E, T'.side = T.side ∧
      ∀ f k, closure (ι '' T.edgeSet (T.side f k)) ∩ (range ι)ᶜ = sideEnds T' f k := by
  have := T.finite_faces
  have := h.1.t2Space
  have := h.1.compactSpace
  have := h.1.connectedSpace
  have := h.1.infinite
  let j : IdealRealization T.side → Sbar := fun z => ι (T.toHomeomorph z)
  have hj : IsOpenEmbedding j := h.2.1.comp T.toHomeomorph.isOpenEmbedding
  have hr : range j = (range ι)ᶜᶜ := by
    rw [compl_compl]
    exact T.toHomeomorph.surjective.range_comp ι
  obtain ⟨T', hs, hT'⟩ := IdealRealization.exists_puncturedIdealTriangulation_of_isOpenEmbedding
    T.side_le_two T.side_surjective h.2.2.1 hj hr
    (by simpa [hr, compl_eq_univ_sdiff] using dense_univ.sdiff_finite h.2.2.1)
    ((T.card_data_of_isOfType h.isOfType).1.trans h.2.2.2.symm).le
  exact ⟨T', hs, closure_edgeSet_inter T T'.continuous_faceMap hT' fun f k =>
    (T'.faceMap_mem_iff f _).2 ⟨k, Pi.single_eq_same k 1⟩⟩

/-- **Three punctures.**  When all edges are sides of one triangle, the three edges join the three
punctures in pairs. -/
theorem ends_of_three (h : IsPuncturedSurface ι g 3) (T : IdealTriangulation S F E) {f : F}
    (hf : Function.Surjective (T.side f)) :
    (∀ e, ¬ (closure (ι '' T.edgeSet e) ∩ (range ι)ᶜ).Subsingleton) ∧
      Function.Injective fun e => closure (ι '' T.edgeSet e) ∩ (range ι)ᶜ := by
  obtain ⟨T', hs, hc⟩ := exists_closedTriangles h T
  let c : Fin 3 → ↥(range ι)ᶜ := fun k => ⟨T'.faceMap f (triangleCorner k),
    (T'.faceMap_mem_iff f _).2 ⟨k, Pi.single_eq_same k 1⟩⟩
  have hsurj : Function.Surjective c := by
    rintro ⟨p, hp⟩
    obtain ⟨⟨f', k'⟩, rfl⟩ := T'.range_corner.symm ▸ hp
    obtain ⟨k, hk⟩ := hf (T.side f' k')
    have hmem : T'.faceMap f' (triangleCorner k') ∈ sideEnds T' f k :=
      sideEnds_eq T' (by rw [hs, hk] : T'.side f k = T'.side f' k') ▸ .inl rfl
    obtain e | e := hmem
    exacts [⟨k, Subtype.ext e.symm⟩, ⟨k + 1, Subtype.ext e.symm⟩]
  have := h.2.2.1.to_subtype
  have hinj : Function.Injective fun k => T'.faceMap f (triangleCorner k) :=
    Subtype.val_injective.comp (hsurj.bijective_of_nat_card_le (by simp [h.2.2.2])).injective
  refine ⟨fun e => ?_, fun e e' he => ?_⟩ <;> obtain ⟨k, rfl⟩ := hf e
  · rw [hc]
    exact fun hsub => absurd (hinj (hsub (.inl rfl) (.inr rfl))) (by simp)
  · obtain ⟨l, rfl⟩ := hf e'
    have h2 : ∀ k l : Fin 3, k = l ∧ k + 1 = l + 1 ∨ k = l + 1 ∧ k + 1 = l → k = l := by decide
    rw [h2 k l ((pair_eq_pair_iff.1 ((hc f k).symm.trans (he.trans (hc f l)))).imp
      (.imp (@hinj _ _) (@hinj _ _)) (.imp (@hinj _ _) (@hinj _ _)))]

end Checks.LocallyPlanar
