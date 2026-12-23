/-
Double branched coverings and homeomorphisms of the covering space and of the base.
-/
import Canon.Manifold3.BranchedCover
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-!
# Double branched coverings and homeomorphisms

A double branched covering stays one when it is preceded by a homeomorphism of the covering
space, and when it is followed by a homeomorphism of the base, the branch set being replaced by
its image.

* `BranchedCover.isDoubleBranchedCover_comp_homeomorph`
* `BranchedCover.isDoubleBranchedCover_homeomorph_comp`
-/

open Set Topology Manifold3

namespace BranchedCover

variable {M M' X Y : Type*} [TopologicalSpace M] [TopologicalSpace M'] [TopologicalSpace X]
  [TopologicalSpace Y] {p : M → X} {B : Set X}

/-- A double branched covering preceded by a homeomorphism onto its covering space is a double
covering branched along the same set. -/
theorem isDoubleBranchedCover_comp_homeomorph (h : IsDoubleBranchedCover p B) (g : M' ≃ₜ M) :
    IsDoubleBranchedCover (p ∘ g) B := by
  refine ⟨fun x hx => (h.1 x hx).comp_homeomorph g, fun b hb => ?_⟩
  obtain ⟨e, e', hbs, hs, ht, hcomm, hB⟩ := h.2 b hb
  refine ⟨g.toOpenPartialHomeomorph.trans e, e', hbs, ?_, ?_, fun y hy => ?_, hB⟩
  · rw [OpenPartialHomeomorph.trans_source, hs]
    ext y
    simp
  · rw [OpenPartialHomeomorph.trans_target, ht]
    ext y
    simp
  · have hy' : g y ∈ e.source := by
      rw [OpenPartialHomeomorph.trans_source] at hy
      exact hy.2
    simpa using hcomm (g y) hy'

/-- A double branched covering followed by a homeomorphism of its base is a double covering
branched along the image of the branch set. -/
theorem isDoubleBranchedCover_homeomorph_comp (h : IsDoubleBranchedCover p B) (g : X ≃ₜ Y) :
    IsDoubleBranchedCover (g ∘ p) (g '' B) := by
  have hmem : ∀ x : Y, x ∈ g '' B ↔ g.symm x ∈ B := fun x =>
    ⟨by rintro ⟨b, hb, rfl⟩; simpa using hb, fun hx => ⟨g.symm x, hx, by simp⟩⟩
  refine ⟨fun y hy => ?_, ?_⟩
  · have hx : g.symm y ∉ B := fun hx => hy ((hmem y).2 hx)
    simpa using (h.1 _ hx).homeomorph_comp g
  · rintro _ ⟨b, hb, rfl⟩
    obtain ⟨e, e', hbs, hs, ht, hcomm, hB⟩ := h.2 b hb
    refine ⟨e, g.symm.toOpenPartialHomeomorph.trans e', by simp [hbs], ?_, ?_, fun y hy => ?_,
      fun x hx => ?_⟩
    · rw [OpenPartialHomeomorph.trans_source, hs]
      ext y
      simp
    · rw [OpenPartialHomeomorph.trans_target, ht]
      ext y
      simp
    · simpa using hcomm y hy
    · have hx' : g.symm x ∈ e'.source := by
        simpa [OpenPartialHomeomorph.trans_source] using hx
      rw [hmem]
      simpa using hB (g.symm x) hx'

end BranchedCover
