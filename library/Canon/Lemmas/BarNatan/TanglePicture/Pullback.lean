/-
Orientations of tangle diagrams along isotopies.
-/
import Canon.Lemmas.BarNatan.ArcPicture.Direction
import Canon.Lemmas.BarNatan.TanglePicture.Oriented

/-!
# Orientations of tangle diagrams along isotopies

Planar isotopy of oriented tangle diagrams is an equivalence relation.  An isotopy of tangle
diagrams carries the orientations of the one diagram to those of the other.

## Main results

* `BarNatan.OrientedTanglePicture.exists_isIsotopic`
-/

open Set Metric Filter Topology Jordan
open scoped Real

noncomputable section

namespace BarNatan

/-- An isotopy of tangle diagrams carries the pieces of strands to the pieces of strands. -/
theorem TanglePicture.IsIsotopic.image_mem_pieces_iff {k : ℕ} {D D' : TanglePicture k} {f : ℂ ≃ₜ ℂ}
    (h : D.IsIsotopic D' f) {A : Set ℂ} : f '' A ∈ D'.pieces ↔ A ∈ D.pieces := by
  have : (f '' ·) '' D.pieces = D'.pieces := by
    rw [pieces, pieces, ← h.2.2.2.1, ← h.2.2.2.2.1, ← image_sdiff f.injective, image_image,
      image_image]
    exact image_congr fun z hz => f.image_connectedComponentIn hz
  rw [← this, f.injective.image_injective.mem_set_image]

namespace OrientedTanglePicture

variable {s : List Bool} {D D' D'' : OrientedTanglePicture s} {f g : ℂ ≃ₜ ℂ}

theorem Isotopic.refl (D : OrientedTanglePicture s) : D.Isotopic D :=
  ⟨.refl ℂ, .refl _, fun _ _ => .of_forall fun _ => .rfl, by simp⟩

theorem Isotopic.symm (h : D.Isotopic D') : D'.Isotopic D := by
  obtain ⟨f, h, hs, hc⟩ := h
  refine ⟨f.symm, h.symm, ?_, ?_⟩
  · rw [← h.2.2.2.2.1]
    rintro _ ⟨p, hp, rfl⟩
    have hf' := f.symm.continuous.tendsto (f p)
    rw [f.symm_apply_apply] at hf'
    filter_upwards [hf'.eventually (hs p hp)] with z hz
    rwa [f.apply_symm_apply, iff_comm] at hz
  · rw [← hc, image_image]
    refine (image_congr fun A _ => ?_).trans (image_id' _)
    exact f.toEquiv.symm_image_image A

theorem Isotopic.trans (h : D.Isotopic D') (h' : D'.Isotopic D'') : D.Isotopic D'' := by
  obtain ⟨f, h, hs, hc⟩ := h
  obtain ⟨g, h', hs', hc'⟩ := h'
  refine ⟨f.trans g, h.trans h', fun p hp => ?_, ?_⟩
  · filter_upwards [hs p hp, f.continuous.continuousAt.eventually
      (hs' (f p) (h.2.2.2.2.1 ▸ mem_image_of_mem f hp))] with z hz hz'
    exact hz'.trans hz
  · rw [← hc', ← hc, image_image]
    exact image_congr fun A _ => image_comp g f A

/-- **An isotopy carries orientations**: if a tangle diagram without orientation is isotopic to an
oriented one, it has an orientation that the isotopy carries to the given one. -/
theorem exists_isIsotopic {D₀ : TanglePicture s.length} (hD : D₀.IsIsotopic D.toTanglePicture f) :
    ∃ D' : OrientedTanglePicture s, D'.toTanglePicture = D₀ ∧ D'.IsIsotopic D f := by
  obtain ⟨hf, hB, h1, hC, hX, hO⟩ := id hD
  have hcurve : ∀ z, f z ∈ D.curve ↔ z ∈ D₀.curve := fun z => by
    rw [← hC, f.injective.mem_set_image]
  refine ⟨{ D₀ with
    starts := f ⁻¹' D.starts
    counterclockwise := (f '' ·) ⁻¹' D.counterclockwise
    exists_directed_axes := fun p hp => ?_
    exists_ends := ?_
    closed_or_directed := fun A hA => ?_
    counterclockwise_subset := fun A hA => ?_ }, rfl, hD, fun p hp => .of_forall fun z => .rfl, ?_⟩
  · obtain ⟨e, hpe, he0, he⟩ := D.exists_directed_axes (f p) (hX ▸ mem_image_of_mem f hp)
    obtain ⟨U, hUO, hU, hpU⟩ := _root_.mem_nhds_iff.1 (hO p hp)
    refine ⟨(f.toOpenPartialHomeomorph.trans e).restrOpen U hU, ⟨⟨trivial, hpe⟩, hpU⟩, he0,
      fun z hz => ?_⟩
    obtain ⟨h1, h2, h3⟩ := he (f z) hz.1.2
    rw [hcurve] at h1 h3
    exact ⟨h1, (hUO hz.2).symm.trans h2, h3⟩
  · obtain ⟨g, hg0, hg1, hg⟩ := exists_orderIso_of_isotopicB hf hB h1
    have hg1 : g (2 * π) = 2 * π := by simpa [hg0] using hg1 0
    obtain ⟨θ, hθ, hθ'⟩ := D.exists_ends
    refine ⟨g.symm ∘ θ, g.symm.strictMono.comp hθ, fun q => ?_⟩
    obtain ⟨h2, h3, h4⟩ := hθ' q
    have h5 : f (Circle.exp (g.symm (θ q))) = Circle.exp (θ q) := by rw [hg, g.apply_symm_apply]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · exact g.lt_symm_apply.2 (hg0.trans_lt h2.1)
    · exact g.symm_apply_lt.2 (h2.2.trans_eq hg1.symm)
    · rw [← hcurve]
      exact h5 ▸ h3
    · rw [← h4, ← h5]
      rfl
  · refine (D.closed_or_directed (f '' A) (hD.image_mem_pieces_iff.2 hA)).imp (fun h2 => ?_)
      fun h2 => ⟨?_, ?_⟩
    · rw [← f.toEquiv.symm_image_image A]
      exact h2.image f.symm
    · rw [← f.preimage_image A, ← preimage_inter, ← f.image_symm]
      exact h2.1.image _ f.symm.continuous.continuousOn
    · rw [← f.preimage_image A, ← preimage_sdiff, ← f.image_symm]
      exact h2.2.image _ f.symm.continuous.continuousOn
  · obtain ⟨h2, h3⟩ := D.counterclockwise_subset hA
    refine ⟨hD.image_mem_pieces_iff.1 h2, ?_⟩
    rw [← f.toEquiv.symm_image_image A]
    exact h3.image f.symm
  · exact image_preimage_eq _ (Equiv.Set.congr f.toEquiv).surjective

end OrientedTanglePicture

end BarNatan
