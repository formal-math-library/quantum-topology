/-
Spanning families under homeomorphisms of pairs.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Position.NormalFibred.Transport
import Canon.Manifold3.ProductDisc

/-!
# Spanning families under homeomorphisms of pairs

A homeomorphism of pairs carries essential product discs and families that span an interval bundle
to such discs and families.

## Main results

* `SkeinStructure.Guts.isEssentialProductDisc_homeomorph`
* `SkeinStructure.Guts.spans_homeomorph`
* `SkeinStructure.Guts.exists_spans_card_iff`
-/

open Set Topology Manifold3
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts

variable {X X' : Type*} [TopologicalSpace X] [TopologicalSpace X'] {P B : Set X} {P' : Set X'}

/-- A homeomorphism of pairs carries essential product discs to essential product discs. -/
theorem isEssentialProductDisc_homeomorph {Q : Set X} (e : X ≃ₜ X') (he : e '' P = P')
    (hQ : IsEssentialProductDisc P Q) : IsEssentialProductDisc P' (e '' Q) := by
  obtain ⟨c, hc, rfl, hends, hpar⟩ := hQ
  have hP : ∀ x, e x ∈ P' ↔ x ∈ P := fun x => he ▸ e.injective.mem_set_image
  have hbd : ∀ y ∈ TopManifold.boundary 3 X', e.symm y ∈ TopManifold.boundary 3 X := fun y hy => by
    rw [← TopManifold.image_boundary e.symm]
    exact mem_image_of_mem _ hy
  have hpb : e.symm '' (parabolic P') ⊆ parabolic P := by
    rw [← image_parabolic_homeomorph e he, ← image_comp, e.symm_comp_self, image_id]
  refine ⟨e ∘ c, e.isOpenEmbedding.comp hc, range_comp e _, fun p => (hP _).trans (hends p), ?_⟩
  rintro ⟨g, hg, h0, hs, hv, h1⟩
  refine hpar ⟨e.symm ∘ g, e.symm.isEmbedding.comp hg, fun p => ?_, fun p s h => ?_,
    fun p s h => hpb (mem_image_of_mem _ (hv p s h)), fun p => hbd _ (h1 p)⟩
  · exact (congrArg e.symm (h0 p)).trans (e.symm_apply_apply _)
  · exact (hP _).1 ((e.apply_symm_apply (g (p, s))).symm ▸ hs p s h)

/-- A homeomorphism of pairs carries spanning families to spanning families. -/
theorem spans_homeomorph (e : X ≃ₜ X') (he : e '' P = P') {E : Finset (Set X)}
    (h : Spans P B E) : Spans P' (e '' B) (E.map ⟨Set.image e, image_injective.2 e.injective⟩) := by
  obtain ⟨hQ, hd, c, hc, hcB, hc0, hcP, hcomp⟩ := h
  have hP : ∀ x, e x ∈ P' ↔ x ∈ P := fun x => he ▸ e.injective.mem_set_image
  set E' := E.map ⟨Set.image e, image_injective.2 e.injective⟩
  have hU : e '' (⋃ Q ∈ E, Q) = ⋃ Q ∈ E', Q := by simp [E', image_iUnion]
  let φ : ↥(⋃ Q ∈ E, Q) ≃ₜ ↥(⋃ Q ∈ E', Q) := (e.image _).trans (Homeomorph.setCongr hU)
  have hφ : ∀ x, e (φ.symm x : X) = (x : X') := fun x =>
    congrArg Subtype.val (φ.apply_symm_apply x)
  have himage : (fun p : ↥(⋃ Q ∈ E', Q) × ℝ => e (c (φ.symm p.1, p.2))) ''
      {p | p.2 ∈ Ioo (-1 : ℝ) 1} = e '' (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1}) := by
    rw [image_image]
    refine Subset.antisymm (image_subset_iff.2 fun p hp => ⟨(φ.symm p.1, p.2), hp, rfl⟩)
      (image_subset_iff.2 fun p hp => ⟨(φ p.1, p.2), hp, by simp⟩)
  refine ⟨fun Q' hQ' => ?_, fun Q' hQ' R' hR' hne => ?_, fun p => e (c (φ.symm p.1, p.2)),
    e.isOpenEmbedding.comp (hc.comp (φ.symm.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding),
    range_subset_iff.2 fun p => mem_image_of_mem e (hcB (mem_range_self _)),
    fun x => (congrArg e (hc0 _)).trans (hφ x), fun x t => ?_, ?_⟩
  · obtain ⟨Q, hQE, rfl⟩ := Finset.mem_map.1 hQ'
    exact ⟨isEssentialProductDisc_homeomorph e he (hQ Q hQE).1, image_mono (hQ Q hQE).2⟩
  · obtain ⟨Q, hQE, rfl⟩ := Finset.mem_map.1 hQ'
    obtain ⟨R, hRE, rfl⟩ := Finset.mem_map.1 hR'
    exact disjoint_image_of_injective e.injective (hd hQE hRE fun h => hne (h ▸ rfl))
  · rw [hP, hcP, ← hP, hφ]
  · rw [himage, ← image_sdiff e.injective]
    rintro _ ⟨y, hy, rfl⟩
    rw [← e.image_connectedComponentIn hy]
    rcases hcomp y hy with ⟨g, hg, hr, hgP⟩ | ⟨hI, ⟨f⟩⟩
    · exact Or.inl ⟨e ∘ g, e.isEmbedding.comp hg, (range_comp e g).trans (congrArg _ hr),
        fun p => (hP _).trans (hgP p)⟩
    · exact Or.inr ⟨isIntervalBundlePiece_image e he hI, ⟨(e.image _).symm.trans f⟩⟩

/-- The sizes of spanning families do not change under a homeomorphism of pairs. -/
theorem exists_spans_card_iff (e : X ≃ₜ X') (he : e '' P = P') {k : ℕ} :
    (∃ E : Finset (Set X'), Spans P' (e '' B) E ∧ E.card = k) ↔
      ∃ E : Finset (Set X), Spans P B E ∧ E.card = k := by
  constructor
  · rintro ⟨E, hE, hk⟩
    have h := spans_homeomorph e.symm (P' := P) (by rw [← he, ← image_comp, e.symm_comp_self,
      image_id]) hE
    rw [← image_comp, e.symm_comp_self, image_id] at h
    exact ⟨_, h, (Finset.card_map _).trans hk⟩
  · rintro ⟨E, hE, hk⟩
    exact ⟨_, spans_homeomorph e he hE, (Finset.card_map _).trans hk⟩

end SkeinStructure.Guts

end
