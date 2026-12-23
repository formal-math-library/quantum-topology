/-
Discs on a sphere in space and what they leave of it.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Alexander.Discs
import Canon.Lemmas.Jordan.Arc
import Canon.Lemmas.Jordan.Theta

/-!
# Discs on a sphere

A disc does not separate the sphere, and neither do two disjoint discs.  A connected part of a
sphere off a Jordan curve lies in one of the two discs that the curve bounds there.

## Main results

* `LowDimensionalTopology.Tower.subset_or_subset_of_discs`: a connected part off the rim is on one side.
* `LowDimensionalTopology.Tower.isPreconnected_sdiff_discs`: two discs do not separate the sphere.

This file contains auxiliary lemmas only.
-/

open Set Metric Function
open scoped OnePoint

noncomputable section

namespace LowDimensionalTopology.Tower

variable {U D D' Z Z' : Set Space3}

/-- A compact set on which all logarithms exist does not separate a sphere. -/
theorem isPreconnected_sdiff_of_isLogTrivial (hU : Nonempty (U ≃ₜ sphere (0 : Space3) 1))
    {K : Set Space3} (hK : IsCompact K) (hKU : K ⊆ U) (hlog : Jordan.IsLogTrivial K) :
    IsPreconnected (U \ K) := by
  rcases (U \ K).eq_empty_or_nonempty with h | ⟨p, hpU, hpK⟩
  · rw [h]
    exact isPreconnected_empty
  obtain ⟨e⟩ := hU
  obtain ⟨s, hs⟩ := Jordan.exists_homeomorph_onePoint_sphere (e ⟨p, hpU⟩)
  set φ : OnePoint ℂ ≃ₜ U := s.trans e.symm
  have hφ : (φ OnePoint.infty : Space3) = p := by simp [φ, hs]
  set ι : ℂ → Space3 := fun z => (φ z : Space3)
  have hιc : Continuous ι :=
    continuous_subtype_val.comp (φ.continuous.comp OnePoint.continuous_coe)
  have hιi : Injective ι :=
    Subtype.val_injective.comp (φ.injective.comp OnePoint.coe_injective)
  set K₀ := ι ⁻¹' K
  have hsurj : ∀ y ∈ U, y = p ∨ y ∈ range ι := fun y hy => by
    obtain ⟨x, hx⟩ := φ.surjective ⟨y, hy⟩
    induction x using OnePoint.rec with
    | infty => exact Or.inl (by rw [← hφ, hx])
    | coe z => exact Or.inr ⟨z, by simp [ι, hx]⟩
  have himg : ι '' K₀ = K := image_preimage_eq_iff.2 fun y hy =>
    (hsurj y (hKU hy)).resolve_left fun h => hpK (h ▸ hy)
  have hemb : Topology.IsEmbedding ι := Topology.IsEmbedding.subtypeVal.comp
    (φ.isEmbedding.comp OnePoint.isOpenEmbedding_coe.isEmbedding)
  have hK₀ : IsCompact K₀ := hemb.isInducing.isCompact_iff.2 (himg.symm ▸ hK)
  have hlog₀ : Jordan.IsLogTrivial K₀ := fun f hf hf0 => by
    have hinv : ContinuousOn (invFunOn ι K₀) (ι '' K₀) :=
      Jordan.continuousOn_invFunOn hK₀ hιc.continuousOn hιi.injOn
    have hmaps : MapsTo (invFunOn ι K₀) (ι '' K₀) K₀ := (surjOn_image ι K₀).mapsTo_invFunOn
    have h := hlog (f ∘ invFunOn ι K₀) (himg ▸ hf.comp hinv hmaps)
      fun y hy => hf0 _ (hmaps (himg.symm ▸ hy))
    refine (h.comp hιc.continuousOn fun z hz => hz).congr fun z hz => ?_
    exact congrArg f (hιi.injOn.leftInvOn_invFunOn (show z ∈ K₀ from hz)).symm
  have hconn : IsPreconnected ((↑) '' K₀ᶜ : Set (OnePoint ℂ)) :=
    (hlog₀.isPreconnected_compl hK₀).image _ OnePoint.continuous_coe.continuousOn
  have hinf : OnePoint.infty ∈ closure ((↑) '' K₀ᶜ : Set (OnePoint ℂ)) := by
    have h := OnePoint.denseRange_coe (X := ℂ) OnePoint.infty
    rw [← image_univ, ← union_compl_self K₀, image_union, closure_union] at h
    refine h.resolve_left ?_
    rw [((hK₀.image OnePoint.continuous_coe).isClosed).closure_eq]
    rintro ⟨z, -, hz⟩
    exact OnePoint.coe_ne_infty z hz
  have hall := hconn.subset_closure (subset_insert OnePoint.infty _)
    (insert_subset hinf subset_closure)
  have : (fun x => (φ x : Space3)) '' insert OnePoint.infty ((↑) '' K₀ᶜ) = U \ K := by
    rw [image_insert_eq, hφ, image_image]
    refine Subset.antisymm (insert_subset ⟨hpU, hpK⟩ ?_) fun y hy => ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨(φ z).2, hz⟩
    · rcases hsurj y hy.1 with h | ⟨z, rfl⟩
      exacts [Or.inl h, Or.inr ⟨z, hy.2, rfl⟩]
  exact this ▸ hall.image _ (continuous_subtype_val.comp φ.continuous).continuousOn

/-- On a disc all logarithms exist. -/
theorem IsDiscWithRim.isLogTrivial (h : IsDiscWithRim D Z) : Jordan.IsLogTrivial D := by
  obtain ⟨j, hj, hji, rfl, -⟩ := h
  exact Jordan.isLogTrivial_image (isCompact_closedBall 0 1) (convex_closedBall 0 1) hj hji

/-- A connected set on a sphere that misses a Jordan curve lies in one of its two discs. -/
theorem subset_or_subset_of_discs {X₁ X₂ S : Set Space3} (h₁ : IsDiscWithRim X₁ Z)
    (h₂ : IsDiscWithRim X₂ Z) (hmeet : X₁ ∩ X₂ = Z) (hS : IsPreconnected S)
    (hSU : S ⊆ X₁ ∪ X₂) (hSZ : Disjoint S Z) : S ⊆ X₁ ∨ S ⊆ X₂ :=
  isPreconnected_iff_subset_of_disjoint_closed.1 hS X₁ X₂ h₁.isCompact.isClosed
    h₂.isCompact.isClosed hSU (by rw [hmeet]; exact hSZ.inter_eq)

/-- Two disjoint discs do not separate a sphere. -/
theorem isPreconnected_sdiff_discs (h : IsDiscWithRim D Z) (h' : IsDiscWithRim D' Z')
    (hU : Nonempty (U ≃ₜ sphere (0 : Space3) 1)) (hsub : D ∪ D' ⊆ U) (hdisj : Disjoint D D') :
    IsPreconnected (U \ (D ∪ D')) :=
  isPreconnected_sdiff_of_isLogTrivial hU (h.isCompact.union h'.isCompact) hsub fun f hf hf0 =>
    (h.isLogTrivial f (hf.mono subset_union_left) fun z hz => hf0 z (Or.inl hz)).union
      h.isCompact.isClosed h'.isCompact.isClosed
      (by rw [hdisj.inter_eq]; exact isPreconnected_empty)
      (h'.isLogTrivial f (hf.mono subset_union_right) fun z hz => hf0 z (Or.inr hz))

end LowDimensionalTopology.Tower
