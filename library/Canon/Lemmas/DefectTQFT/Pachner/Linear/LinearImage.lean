/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.Pachner.Linear.StarringMoves

/-!
# Starrings and linear maps

* `DefectTQFT.Linear.Stellar.map`: a linear map that is injective on complexes joined by starrings
  joins their images.
-/

open Finset

namespace DefectTQFT.Linear

variable {E E' : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E] [AddCommGroup E']
  [Module ℝ E'] [DecidableEq E'] {Z : Set E} {A A' : Chain E}

omit [AddCommGroup E] [Module ℝ E] [DecidableEq E] in
/-- The weights of a vertex. -/
theorem single_mem_weights {F : Finset E} (hF : F ∈ A.support) {v : E} (hv : v ∈ F) :
    Finsupp.single v 1 ∈ weights A :=
  ⟨fun u => Finsupp.single_nonneg.2 zero_le_one u, by simp [mass], F, hF,
    Finsupp.support_single_subset.trans (singleton_subset_iff.2 hv)⟩

omit [DecidableEq E] in
/-- The vertices of a complex lie in it. -/
theorem mem_image_weights {F : Finset E} (hF : F ∈ A.support) {v : E} (hv : v ∈ F) :
    v ∈ point '' weights A :=
  ⟨_, single_mem_weights hF hv, by simp [point]⟩

/-- The image of a starring under a linear map that is injective on the complex. -/
theorem IsStarring.map (h : IsStarring Z A A') (f : E →ₗ[ℝ] E')
    (hf : Set.InjOn f (point '' weights A)) :
    IsStarring ∅ (A.mapDomain (image f)) (A'.mapDomain (image f)) := by
  obtain ⟨e, x, ⟨a, ha, ha₁, hax⟩, -, ⟨F, hF, heF⟩, hxA, hlink, rfl⟩ := h
  set Q := A.support.biUnion id with hQ
  have hQA : ∀ s ∈ A.support, s ⊆ Q := fun s hs => subset_biUnion_of_mem id hs
  have hxQ : x ∉ Q := fun h => by
    obtain ⟨s, hs, hxs⟩ := mem_biUnion.1 h
    exact hxA s hs hxs
  have hn : Set.InjOn f (insert x Q : Finset E) := hf.mono fun v hv => by
    rcases mem_insert.1 hv with rfl | hv
    · rw [← hax, ← point_weigh]
      refine Set.mem_image_of_mem _ ⟨fun u => ?_, (mass_weigh e a).trans ha₁, F, hF,
        (support_weigh e a).trans heF⟩
      by_cases hu : u ∈ e
      · exact (weigh_apply_of_mem a hu).symm ▸ (ha u hu).le
      · exact (weigh_apply_of_notMem a hu).ge
    · obtain ⟨s, hs, hvs⟩ := mem_biUnion.1 hv
      exact mem_image_weights hs hvs
  have hnQ : Set.InjOn f Q := hn.mono (coe_subset.2 (subset_insert x Q))
  have hsupp := support_mapDomain hnQ hQA
  refine ⟨e.image f, f x, ?_, Set.notMem_empty _, ⟨F.image f, ?_, image_subset_image heF⟩,
    fun s hs hxs => ?_, ?_, (starAt_mapDomain hn hQA (heF.trans (hQA F hF)) hxQ).symm⟩
  · have he : Set.InjOn f e := hnQ.mono (coe_subset.2 (heF.trans (hQA F hF)))
    have h₁ : ∀ v ∈ e, a (Function.invFunOn f e (f v)) = a v := fun v hv =>
      congrArg a (he.leftInvOn_invFunOn hv)
    refine ⟨a ∘ Function.invFunOn f e, fun q hq => ?_, ?_, ?_⟩
    · obtain ⟨v, hv, rfl⟩ := mem_image.1 hq
      exact (ha v hv).trans_eq (h₁ v hv).symm
    · rw [sum_image he, ← ha₁]
      exact sum_congr rfl h₁
    · rw [sum_image he, ← hax, map_sum]
      exact sum_congr rfl fun v hv => by rw [map_smul, Function.comp_apply, h₁ v hv]
  · exact hsupp ▸ mem_image_of_mem _ hF
  · obtain ⟨s, hsA, rfl⟩ := mem_image.1 (hsupp ▸ hs)
    obtain ⟨v, hv, hvx⟩ := mem_image.1 hxs
    have := hn (mem_insert_of_mem (hQA s hsA hv)) (mem_insert_self x Q) hvx
    exact hxA s hsA (this ▸ hv)
  · rw [bd_mapDomain fun s hs => hnQ.mono (coe_subset.2 (hQA s hs))]
    have hbd : ∀ s ∈ (bd A).support, s ⊆ Q := fun s hs => by
      obtain ⟨F, hF, q, -, rfl⟩ := exists_of_mem_support_bd hs
      exact (erase_subset q F).trans (hQA F hF)
    refine link_vanish fun s hs hes => ?_
    obtain ⟨s, hsA, rfl⟩ := mem_image.1 (support_mapDomain hnQ hbd ▸ hs)
    have hes' : e ⊆ s := fun v hv => by
      obtain ⟨u, hu, huv⟩ := mem_image.1 (hes (mem_image_of_mem f hv))
      exact hnQ (hbd s hsA hu) (hQA F hF (heF hv)) huv ▸ hu
    have : s \ e ∈ (link e (bd A)).support :=
      mem_support_link.2 ⟨disjoint_sdiff, by rwa [union_sdiff_of_subset hes']⟩
    simp [hlink] at this

/-- The images of complexes joined by starrings under a linear map that is injective on them. -/
theorem Stellar.map (h : Stellar Z A A') (f : E →ₗ[ℝ] E') (hf : Set.InjOn f (point '' weights A)) :
    Stellar ∅ (A.mapDomain (image f)) (A'.mapDomain (image f)) := by
  suffices point '' weights A' = point '' weights A ∧ (Set.InjOn f (point '' weights A) →
      Stellar ∅ (A.mapDomain (image f)) (A'.mapDomain (image f))) from this.2 hf
  clear hf
  induction h with
  | rel _ _ h => exact ⟨h.image_eq, fun hf => .rel _ _ (h.map f hf)⟩
  | refl _ => exact ⟨rfl, fun _ => .refl _⟩
  | symm _ _ _ ih => exact ⟨ih.1.symm, fun hf => (ih.2 (ih.1 ▸ hf)).symm⟩
  | trans _ _ _ _ _ ih ih' =>
    exact ⟨ih'.1.trans ih.1, fun hf => (ih.2 hf).trans _ _ _ (ih'.2 (ih.1.symm ▸ hf))⟩

end DefectTQFT.Linear
