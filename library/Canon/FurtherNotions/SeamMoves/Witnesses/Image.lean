/-
Homeomorphisms of a surface carry the moves of its markings to moves.
-/
import Canon.Lemmas.BordismPresentation.Markings.Lego.Joined
import Canon.FurtherNotions.SeamMoves

/-!
# Images of moves

A homeomorphism which preserves the orientation and fixes the boundary carries each move to a move
of the same kind.

## Main results

* `FurtherNotions.SeamMoves.isBraidingMove_image`, `isAssociativityMove_image`, `isDehnTwistMove_image`,
  `isSMove_image`.
-/

open scoped Manifold ContDiff
open Metric Set Surface Surface.Planar FurtherTheory BordismPresentation

noncomputable section

namespace FurtherNotions.SeamMoves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {𝒢 : GraphFamily} {M M' N N' : FurtherTheory.Marking X 𝒢}
  {g : homeoGroup X.orientation (∅ : Set S)} {φ : ℂ → S}

/-- Agreement outside a subsurface is carried along. -/
theorem agreeOutside_image {U : Set S} (hM : Marking.IsImage (g : S ≃ₜ S) M N)
    (hM' : Marking.IsImage (g : S ≃ₜ S) M' N') (h : Marking.AgreeOutside U M M') :
    Marking.AgreeOutside ((g : S ≃ₜ S) '' U) N N' := by
  have hinj : Function.Injective fun A : Set S => (g : S ≃ₜ S) '' A :=
    image_injective.2 (g : S ≃ₜ S).injective
  have hout : ∀ D : Set (Set S), {c ∈ (fun c => (g : S ≃ₜ S) '' c) '' D | ¬ c ⊆ (g : S ≃ₜ S) '' U} =
      (fun c => (g : S ≃ₜ S) '' c) '' {c ∈ D | ¬ c ⊆ U} := by
    intro D
    ext c
    constructor
    · rintro ⟨⟨d, hd, rfl⟩, hdU⟩
      exact ⟨d, ⟨hd, fun hs => hdU (image_mono hs)⟩, rfl⟩
    · rintro ⟨d, ⟨hd, hdU⟩, rfl⟩
      exact ⟨⟨d, hd, rfl⟩, fun hs => hdU ((image_subset_image_iff (g : S ≃ₜ S).injective).1 hs)⟩
  have had : ∀ {K L : FurtherTheory.Marking X 𝒢},
      Marking.IsImage (g : S ≃ₜ S) K L → K.IsAdapted U → L.IsAdapted ((g : S ≃ₜ S) '' U) := by
    rintro K L h ⟨D, hD, hU⟩
    exact ⟨_, h.1 ▸ image_mono hD, isCutComponent_image g hU⟩
  obtain ⟨h1, h2, hc, hp, he, hd⟩ := h
  refine ⟨had hM h1, had hM' h2, ?_, ?_, ?_, ?_⟩
  · rw [hM.1, hM'.1, hout, hout, hc]
  · rw [hM.2.1, hM'.2.1, ← image_sdiff (g : S ≃ₜ S).injective,
      ← image_sdiff (g : S ≃ₜ S).injective, hp]
  · rw [hM.2.2.1, hM'.2.2.1, seamsIn_image, seamsIn_image, ← image_sdiff hinj, ← image_sdiff hinj,
      he]
  · rw [hM.2.2.2, hM'.2.2.2, seamsIn_image, seamsIn_image, ← image_sdiff hinj, ← image_sdiff hinj,
      hd]

/-- Charts of a piece with its graph are carried along. -/
theorem hasGraph_image (hM : Marking.IsImage (g : S ≃ₜ S) M N) {R : ℝ} {a : Finset ℂ}
    {G D : Set (Set ℂ)} (h : HasGraph M φ R a G D) : HasGraph N ((g : S ≃ₜ S) ∘ φ) R a G D := by
  have him : ∀ T : Set (Set ℂ), (fun A => (g : S ≃ₜ S) '' A) '' ((fun s => φ '' s) '' T) =
      (fun s => ((g : S ≃ₜ S) ∘ φ) '' s) '' T := fun T => by
    rw [image_image]
    exact image_congr fun s _ => (image_comp _ _ _).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [hM.1, hM.2.1, ← image_points_union]
    exact isPieceChart_comp g h.1
  · rw [image_comp, hM.2.2.1, seamsIn_image, h.2.1, him]
  · rw [image_comp, hM.2.2.2, seamsIn_image, h.2.2, him]

/-- Charts of a sphere with four holes with its cut are carried along. -/
theorem hasCutAt_image (hM : Marking.IsImage (g : S ≃ₜ S) M N) {b : ℂ} (h : HasCutAt M φ b) :
    HasCutAt N ((g : S ≃ₜ S) ∘ φ) b := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hinj : Function.Injective fun A : Set S => (g : S ≃ₜ S) '' A :=
    image_injective.2 (g : S ≃ₜ S).injective
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hM.1, hM.2.1, ← image_points_union, image_comp, ← image_singleton, ← image_sdiff hinj]
    exact isPieceChart_comp g h1
  · rw [image_comp, hM.1]
    exact mem_image_of_mem _ h2
  · rw [hM.2.1]
    exact mem_image_of_mem _ h3
  · rw [hM.2.2.1, image_comp]
    rintro _ ⟨A, hA, rfl⟩
    exact (disjoint_image_iff (g : S ≃ₜ S).injective).2 (h4 A hA)
  · rw [hM.2.2.2, image_comp, seamsIn_image]
    rintro _ ⟨A, hA, rfl⟩
    exact mem_image_of_mem _ (h5 A hA)

/-- Braiding moves are carried to braiding moves. -/
theorem isBraidingMove_image (hM : Marking.IsImage (g : S ≃ₜ S) M N)
    (hM' : Marking.IsImage (g : S ≃ₜ S) M' N') (h : IsBraidingMove M M') : IsBraidingMove N N' := by
  obtain ⟨G, D, φ, hG, h1, h2, h3⟩ := h
  exact ⟨G, D, _, hG, hasGraph_image hM h1, hasGraph_image hM' h2,
    image_comp _ φ _ ▸ agreeOutside_image hM hM' h3⟩

/-- Associativity moves are carried to associativity moves. -/
theorem isAssociativityMove_image (hM : Marking.IsImage (g : S ≃ₜ S) M N)
    (hM' : Marking.IsImage (g : S ≃ₜ S) M' N') (h : IsAssociativityMove M M') :
    IsAssociativityMove N N' := by
  obtain ⟨φ, h1, h2, h3⟩ := h
  exact ⟨_, hasCutAt_image hM h1, hasCutAt_image hM' h2,
    image_comp _ φ _ ▸ agreeOutside_image hM hM' h3⟩

section Twist

/-- The curves of a twist move are carried to such curves of the image. -/
theorem mem_or_coboundAnnulus_image {c : Set S} (hM : Marking.IsImage (g : S ≃ₜ S) M N)
    (hc : c ∈ M.curves ∨ ∃ d, IsBoundaryCircle I d ∧ CoboundAnnulus c d) :
    (g : S ≃ₜ S) '' c ∈ N.curves ∨
      ∃ d, IsBoundaryCircle I d ∧ CoboundAnnulus ((g : S ≃ₜ S) '' c) d := by
  refine hc.imp (fun hc => hM.1 ▸ mem_image_of_mem _ hc) fun ⟨d, hd, hcd⟩ => ⟨d, hd, ?_⟩
  have h1 := CoboundAnnulus.image hcd (e := (g : S ≃ₜ S)) (g : S ≃ₜ S).isEmbedding
  rwa [image_eq_of_subset_boundary g (subset_boundary_of_isBoundaryCircle hd)] at h1

variable [T2Space S]

/-- Twist moves are carried to twist moves. -/
theorem isDehnTwistMove_image (hM : Marking.IsImage (g : S ≃ₜ S) M N)
    (hM' : Marking.IsImage (g : S ≃ₜ S) M' N') (h : IsDehnTwistMove M M') :
    IsDehnTwistMove N N' := by
  obtain ⟨c, t, hc, ht, hi⟩ := h
  exact ⟨(g : S ≃ₜ S) '' c, g * t * g⁻¹, mem_or_coboundAnnulus_image hM hc,
    Markings.isLeftDehnTwist_conj g ht, by simpa [mul_assoc] using (hM.symm.trans hi).trans hM'⟩

/-- A twist move is the inverse of a left-handed twist about a curve of its end. -/
theorem isDehnTwistMove_iff_inverse : IsDehnTwistMove M M' ↔
    ∃ (c : Set S) (t : homeoGroup X.orientation (∅ : Set S)),
      (c ∈ M'.curves ∨ ∃ d, IsBoundaryCircle I d ∧ CoboundAnnulus c d) ∧
        IsLeftDehnTwist X.orientation c (HomeoMod.mk t) ∧
          Marking.IsImage (t : S ≃ₜ S)⁻¹ M' M := by
  constructor
  · rintro ⟨c, t, hc, ht, hi⟩
    exact ⟨(t : S ≃ₜ S) '' c, t, mem_or_coboundAnnulus_image hi hc,
      by simpa using Markings.isLeftDehnTwist_conj t ht, hi.symm⟩
  · rintro ⟨c, t, hc, ht, hi⟩
    have hi' : Marking.IsImage ((t⁻¹ : homeoGroup X.orientation (∅ : Set S)) : S ≃ₜ S) M' M := hi
    exact ⟨_, t, mem_or_coboundAnnulus_image hi' hc,
      by simpa using Markings.isLeftDehnTwist_conj t⁻¹ ht, by simpa using hi.symm⟩

end Twist

/-- S-moves are carried to S-moves. -/
theorem isSMove_image [T2Space S] (hM : Marking.IsImage (g : S ≃ₜ S) M N)
    (hM' : Marking.IsImage (g : S ≃ₜ S) M' N') (h : IsSMove M M') : IsSMove N N' := by
  obtain ⟨c, hc, G, D, φ, hG, hφ, hl, hr, s, t, hs, ht, hi⟩ := h
  refine ⟨(g : S ≃ₜ S) '' c, hM.1 ▸ mem_image_of_mem _ hc, G, D, _, hG, hasGraph_image hM hφ,
    mem_image_of_mem _ hl, mem_image_of_mem _ hr, g * s * g⁻¹, g * t * g⁻¹,
    Markings.isLeftDehnTwist_conj g hs, ?_, ?_⟩
  · rw [image_comp]
    exact Markings.isLeftDehnTwist_conj g ht
  · simpa [mul_assoc] using (hM'.symm.trans hi).trans hM

end FurtherNotions.SeamMoves
