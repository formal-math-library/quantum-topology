/-
Moves of markings and homeomorphisms.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Image

/-!
# Moves and homeomorphisms

A homeomorphism of an e-surface carries each move between markings to a move of the same kind.
-/

open scoped Manifold ContDiff
open Metric Set Surface.Planar FurtherTheory BordismPresentation
open BordismPresentation.Markings hiding IsJoined
open Surface hiding Marking MarkingClass

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {M N : Marking X} (h : homeoGroup X.orientation (∅ : Set S))

theorem IsZMove.image (hMN : IsZMove M N) :
    IsZMove (MaximalMarkings.image h M) (MaximalMarkings.image h N) := by
  have hi : Function.Injective fun A : Set S => (h : S ≃ₜ S) '' A :=
    (h : S ≃ₜ S).injective.image_injective
  obtain ⟨hc, hp, he, A, hA, B, hB, hd⟩ := hMN
  refine ⟨by rw [curves_image, curves_image, hc], by rw [points_image, points_image, hp],
    by rw [edges_image, edges_image, he], _, distinguished_image h M ▸ mem_image_of_mem _ hA,
    (h : S ≃ₜ S) '' B, ?_, ?_⟩
  · rwa [distinguished_image, hi.mem_set_image]
  · rw [distinguished_image, distinguished_image, hd, image_insert_eq, image_sdiff hi,
      image_singleton]

theorem IsBMove.image (hMN : IsBMove M N) :
    IsBMove (MaximalMarkings.image h M) (MaximalMarkings.image h N) := by
  obtain ⟨φ, hU, hM, hN⟩ := hMN
  exact ⟨(h : S ≃ₜ S) ∘ φ, image_comp (h : S ≃ₜ S) φ _ ▸ agreeOutside_image h hU,
    isDrawnBelow_image h hM, isDrawnBelow_image h hN⟩

theorem IsSMove.image [T2Space S] (hMN : IsSMove M N) :
    IsSMove (MaximalMarkings.image h M) (MaximalMarkings.image h N) := by
  obtain ⟨c, hc, φ, hφ, hl, hr, s, t, hs, ht, hi⟩ := hMN
  refine ⟨(h : S ≃ₜ S) '' c, curves_image h M ▸ mem_image_of_mem _ hc, (h : S ≃ₜ S) ∘ φ,
    isDrawnBelow_image h hφ, mem_image_of_mem _ hl, mem_image_of_mem _ hr, h * s * h⁻¹,
    h * t * h⁻¹, isLeftDehnTwist_conj h hs, ?_, ?_⟩
  · rw [image_comp]
    exact isLeftDehnTwist_conj h ht
  · have := ((isImage_image h N).symm.trans hi).trans (isImage_image h M)
    simpa [mul_assoc] using this

/-- The image of a maximal marking under a homeomorphism, up to isotopy. -/
def imageClass (a : MaximalMarkingClass X) : MaximalMarkingClass X :=
  ⟨Quotient.map (MaximalMarkings.image h) (fun _ _ => equiv_image h) a.1, by
    obtain ⟨_, M, rfl, hM⟩ := a
    refine ⟨MaximalMarkings.image h M, rfl, fun U hU => ?_⟩
    rw [curves_image] at hU
    obtain ⟨V, hV, rfl⟩ := exists_piece_of_image h hU
    obtain ⟨n, hn, hT⟩ := hM V hV
    exact ⟨n, hn, hT.of_homeomorph ((h : S ≃ₜ S).image V)⟩⟩

theorem imageClass_inv (a : MaximalMarkingClass X) : imageClass h⁻¹ (imageClass h a) = a := by
  obtain ⟨_, M, rfl, hM⟩ := a
  exact Subtype.ext (congrArg (⟦·⟧) (eq_image h⁻¹ (isImage_image h M).symm).symm)

/-- Homeomorphisms carry moves to moves. -/
theorem map_imageClass_mem_moves [T2Space S] {e : Sym2 (MaximalMarkingClass X)} (he : e ∈ moves X) :
    e.map (imageClass h) ∈ moves X := by
  have key {r : Marking X → Marking X → Prop} (hr : ∀ {M N}, r M N →
      r (MaximalMarkings.image h M) (MaximalMarkings.image h N)) (he : e ∈ joinedPairs r) :
      e.map (imageClass h) ∈ joinedPairs r := by
    obtain ⟨a, b, rfl, M, N, hMN, ha, hb⟩ := he
    have h' {M : Marking X} {a : MaximalMarkingClass X} (ha : ⟦M⟧ = a.toMarkingClass) :
        ⟦MaximalMarkings.image h M⟧ = (imageClass h a).toMarkingClass :=
      congrArg (Quotient.map (MaximalMarkings.image h) fun _ _ => equiv_image h) ha
    exact ⟨_, _, Sym2.map_mk _ _ _, _, _, hr hMN, h' ha, h' hb⟩
  refine he.imp (key fun h' => ?_) (key fun h' => ?_)
  · exact h'.imp (.image h) (.imp (isFMove_image h) (isAMove_image h))
  · exact h'.imp (.image h) (.image h)

end FurtherTheorems.MaximalMarkings
