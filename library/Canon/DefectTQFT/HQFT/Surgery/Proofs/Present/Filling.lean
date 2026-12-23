/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Closed.Drawn
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Extend.Present
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Extend.Push
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Present.Labels

/-!
# Surgery presentations of closed connected fillings

The manifold of a closed connected filling is surgery on a drawn closed braid.  The graph of the
filling is pushed off the link and drawn together with it.

## Main results

* `ShortProofs.SurgeryHQFT.nonempty_surgeryPresentation`: every closed connected filling has a
  surgery presentation.
-/

open Set CategoryTheory TensorCat DefectTQFT HQFT FieldTheoryResults.SurgeryHQFT

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] {S : BraidedGCrossed k G C}
  {φ : FundamentalGroup.Concat X x ≃* G} [PathConnectedSpace X]

/-- **A closed connected filling has a surgery presentation.** -/
theorem nonempty_surgeryPresentation (P : Filling S φ) (h : IsEmpty P.surface.M)
    (hc : ConnectedSpace P.bare.W) : Nonempty (SurgeryPresentation P) := by
  -- the manifold with the empty graph and the constant map
  let W : XCobordism.{0} X x 2 := P.bare.map (ContinuousMap.const PUnit x) rfl
  let P₀ : Filling S φ := ofCobordism S φ W P.isEmpty₀
  obtain ⟨n, w, hw⟩ := exists_isXBraidSurgery_cobordism φ W P.isEmpty₀ h hc
  obtain ⟨Q, -⟩ := exists_surgeryPresentation_ofCobordism (S := S) φ W P.isEmpty₀ h hc hw
  have : IsEmpty (Fin P₀.graph.coupons) := ⟨fun c => c.elim0⟩
  have : IsEmpty P₀.graph.Arc := ⟨fun a => a.1.elim0⟩
  rcases Nat.eq_zero_or_pos P.graph.coupons with hP | hP
  · have : IsEmpty (Fin P.graph.coupons) := by rw [hP]; infer_instance
    have : IsEmpty P.graph.Arc := ⟨fun a => isEmptyElim a.1⟩
    let B : GraphBraid P :=
      { slots := Q.slots
        components := Q.components
        word := Q.word
        first := 0
        first_add_ports := by simp [Filling.ports]
        slot := isEmptyElim
        slot_eq := isEmptyElim
        turns := isEmptyElim
        turns_pos := isEmptyElim
        turns_end := isEmptyElim
        turns_between := isEmptyElim
        componentSlot := Q.componentSlot
        componentSlot_off := fun _ => isEmptyElim
        componentSlot_unique := Q.componentSlot_unique
        cover := fun i => Or.inr ((Q.cover i).resolve_left fun ⟨a, _⟩ => isEmptyElim a)
        link := Q.link
        link_eq := Q.link_eq
        tube := Q.tube
        surgery := Q.surgery
        isSurgeryMap := Q.isSurgeryMap
        coupon_eq := isEmptyElim
        arc := isEmptyElim
        isSpaceBox_arc := isEmptyElim
        arc_eq := isEmptyElim }
    exact B.nonempty_surgeryPresentation ⟨Q.framing_eq, isEmptyElim⟩
  · let ι : BoxInclusion P₀ P.graph :=
      { index := isEmptyElim
        index_injective := isEmptyElim
        size_eq := isEmptyElim
        perm_eq := isEmptyElim
        coupon_eq := isEmptyElim
        arc_eq := isEmptyElim }
    obtain ⟨L⟩ := nonempty_pushedLift Q h ι
    obtain ⟨Q', -⟩ := exists_presentation_bands
      (L.bands h P.map P.map_basepoint P.colouring) (Nat.add_pos_left hP _)
    exact ⟨Q'⟩

end ShortProofs.SurgeryHQFT

end
