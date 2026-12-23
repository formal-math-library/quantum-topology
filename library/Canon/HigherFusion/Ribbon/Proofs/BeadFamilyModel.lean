import Canon.HigherFusion.Ribbon.Proofs.BeadBaseSmoothing
import Canon.HigherFusion.Ribbon.Proofs.BeadHeightSmoothing
import Canon.HigherFusion.Ribbon.Proofs.BeadTangComparison

/-!
# Smooth families of tangles with beads model continuous ones

A roomy family of tangles with beads over an extended simplex, smooth on some faces, deforms,
keeping them, to a smooth one: a collar is collapsed, the intervals are made smooth away from the
beads, the height becomes a function of the times, the tangles are smoothed under it and last the
function is smoothed.  So smooth families with beads restrict to the continuous ones by a weak
equivalence.

## Main definitions

* `HigherFusion.Bead.beadFamilyModel S c K`: the model of families.

## Main results

* `HigherFusion.Bead.isWeakEquivalence_smoothBeadRestrict`
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism HigherBord
open TangleGeneral TangleGeneral.Continuous
open scoped unitInterval

noncomputable section

namespace HigherFusion.Bead

variable {S : Type} [TopologicalSpace S] {K : Fin (2 + 1) → ℕ} {c l : ℕ}

/-- Shrinking keeps smooth families with beads. -/
theorem IsSmoothBeadFamily.shrink {v : ExtSimplex l → TangMember (beadPlane S) K}
    (hv : IsSmoothBeadFamily c v) (e : Fin (l + 1) → ℝ) :
    IsSmoothBeadFamily c fun s ↦ (v s).shrink (ExtSimplex.affine e s) :=
  ⟨(tangModel (beadPlane S) K).isSmooth_shrink hv.1 e,
    hv.2.1.shrink (FamilyModel.affineMap e), fun p hp ↦ by
      obtain ⟨N, H, hN, hpN, hH, hHv⟩ := hv.2.2 p hp
      exact ⟨N, H, hN, hpN, hH, fun q hq ↦ isHeight_congr_label rfl (hHv q hq)⟩⟩

/-- **Smoothing.** A roomy family with beads, smooth on some faces, deforms to a roomy smooth one,
keeping it there. -/
theorem exists_beadSmoothing (F : Finset (Fin (l + 1)))
    {v : ExtSimplex l → TangMember (beadPlane S) K} (hv : IsBeadFamily c v)
    (hr : IsRoomyFamily fun s ↦ (v s).base)
    (hF : ∀ j ∈ F, ∀ (m : ℕ) (f : Fin (m + 1) →o Fin (l + 1)), j ∉ range f →
      IsSmoothBeadFamily c (v ∘ ExtSimplex.map f)) :
    ∃ (w : ExtSimplex l → TangMember (beadPlane S) K) (W : _), IsKeptMove c F v w W ∧
      IsSmoothBeadFamily c w ∧ IsRoomyFamily fun s ↦ (w s).base := by
  have hFb : IsSmoothOnFaces 1 F fun s ↦ (v s).base := fun j hj m f hf ↦ (hF j hj m f hf).1.2
  obtain ⟨v₁, W₁, U, h₁, hr₁, hU, hFU, hg₁⟩ := exists_collapsed hv hr hF
  obtain ⟨v₂, W₂, h₂, hr₂, hI₂, hg₂⟩ :=
    exists_smoothIntervals h₁.isBeadFamily_stop hr₁ (h₁.isSmoothOnFaces hFb) hg₁
  obtain ⟨W₁₂, h₁₂⟩ := h₁.trans h₂
  obtain ⟨v₃, W₃, H, h₃, hb₃, hH₃⟩ := exists_straightHeight h₂.isBeadFamily_stop hU hFU hg₂
  obtain ⟨W₁₃, h₁₃⟩ := h₁₂.trans h₃
  obtain ⟨v₄, W₄, h₄, hr₄, ⟨p, hp⟩, hH₄⟩ := exists_smoothBase h₁₃.isBeadFamily_stop
    (by simpa only [hb₃] using hr₂) (h₁₃.isSmoothOnFaces hFb)
    (by simpa only [hb₃] using hI₂) hH₃
  obtain ⟨W₁₄, h₁₄⟩ := h₁₃.trans h₄
  obtain ⟨v₅, W₅, h₅, hb₅, hs₅⟩ := exists_smoothHeight (F := F) h₁₄.isBeadFamily_stop hp
    (fun j hj m f hf ↦ by
      have he : v₄ ∘ ExtSimplex.map f = v ∘ ExtSimplex.map f := funext fun t ↦
        h₁₄.stop_eq hj (ExtSimplex.map_eq_zero_of_notMem_range t hf)
      rw [he]
      exact (hF j hj m f hf).2.2) hH₄
  obtain ⟨W, hW⟩ := h₁₄.trans h₅
  exact ⟨v₅, W, hW, ⟨⟨hW.isBeadFamily_stop.isTangFamily, p, hp.trans (funext fun s ↦ (hb₅ s).symm)⟩,
    hW.isBeadFamily_stop, hs₅⟩, by simpa only [hb₅] using hr₄⟩

/-- **The model of families of tangles with beads.** -/
def beadFamilyModel (S : Type) [TopologicalSpace S] (c : ℕ) (K : Fin (2 + 1) → ℕ) :
    FamilyModel where
  Member := TangMember (beadPlane S) K
  IsFamily v := IsBeadFamily c v
  isFamily_comp hv φ := hv.comp φ
  isFamily_glue C hC hcov hv := gluesFamilies_beadModel S c C hC hcov hv
  IsSmooth v := IsSmoothBeadFamily c v
  isFamily_of_isSmooth hv := hv.2.1
  isSmooth_comp hv f := hv.comp f
  IsRoomy v := IsRoomyFamily fun s ↦ (v s).base
  isRoomy_comp hv φ := hv.comp φ
  isRoomy_glue C hC hcov hv := IsRoomyFamily.of_closedCover C hC hcov hv
  shrink := TangMember.shrink
  shrink_zero := (tangModel (beadPlane S) K).shrink_zero
  isFamily_shrink hv θ := hv.shrink θ
  isSmooth_shrink hv e := hv.shrink e
  isRoomy_shrink_one hv := hv.isTangFamily.isMemberFamily.isRoomyFamily_shrink_one
  isRoomy_shrink hv hr θ := hv.isTangFamily.isMemberFamily.isRoomyFamily_shrink hr θ
  exists_smoothing {_ v} F hv hr hF := by
    obtain ⟨w, W, hW, hw, hwr⟩ := exists_beadSmoothing F hv hr hF
    refine ⟨W, hW.isBeadFamily, hW.start, ?_, ?_, hW.keep⟩
    · simpa only [hW.stop] using hw
    · simpa only [hW.stop] using hwr

/-- **Smooth families with beads model continuous ones.** -/
theorem isWeakEquivalence_smoothBeadRestrict (S : Type) [TopologicalSpace S] (c : ℕ)
    (d : (Fin (2 + 1) → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence (smoothBeadRestrict S c d) :=
  (HigherCat.Bridge.isWeakEquivalence_iff _).1
    (beadFamilyModel S c fun i ↦ (d.unop i).len).isWeakEquivalence_restrict

end HigherFusion.Bead

end
