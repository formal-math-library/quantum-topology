/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.PresentationLayout

/-!
# The runs of the strands of a presentation

Two slots are in one run of the strands between coupons exactly when one arc or component passes
through both, and every arc and component passes through a slot.

## Main results

* `SurgeryPresentation.eqvGen_strandStep_iff`: the runs are the arcs and components.
* `SurgeryPresentation.exists_topAt_eq`: every arc and component has a slot.
-/

open CategoryTheory TensorCat DefectTQFT HQFT
open Braid (strandPerm)

universe w w' v' v u

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT.SurgeryPresentation

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {P : Filling S φ}
  (Q : SurgeryPresentation P)

/-- The label at a slot as an entry of the row above the word. -/
theorem getElem?_layerTop_map_snd (i : Fin Q.slots) :
    (layerTop P.drawnInputs Q.shift Q.segments)[i.val]?.map Prod.snd = some (Q.topAt i).2 := by
  rw [List.getElem?_eq_getElem (by rw [Q.length_eq]; exact i.isLt), Option.map_some]
  rfl

/-- **Every arc and component of the link passes through a slot.** -/
theorem exists_topAt_eq (c : P.graph.Arc ⊕ Fin Q.components) : ∃ i, (Q.topAt i).2 = c :=
  have ⟨b, hb, _⟩ := Q.exists_chain c
  ⟨b, Option.some_injective _ ((Q.getElem?_layerTop_map_snd b).symm.trans hb)⟩

/-- **Slots of one run of strands carry one arc or component, and conversely.** -/
theorem eqvGen_strandStep_iff {i i' : Fin Q.slots} :
    Relation.EqvGen (fun a b : Fin Q.slots => strandPerm Q.word a = b ∧
        b ∉ Set.range Q.layout.slot) i i' ↔ (Q.topAt i).2 = (Q.topAt i').2 := by
  constructor
  · intro h
    induction h with
    | rel a b hab => rw [Q.topAt_snd a, hab.1, Q.bottomAt_eq_topAt hab.2]
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  · intro e
    obtain ⟨b, -, -, hb⟩ := Q.exists_chain (Q.topAt i).2
    have key : ∀ s : Fin Q.slots, (Q.topAt s).2 = (Q.topAt i).2 →
        Relation.EqvGen (fun a b : Fin Q.slots => strandPerm Q.word a = b ∧
          b ∉ Set.range Q.layout.slot) b s := fun s hs => by
      obtain ⟨j, rfl, hj⟩ := hb s (by rw [Q.getElem?_layerTop_map_snd, hs])
      clear hs
      induction j with
      | zero => exact .refl _
      | succ j ih =>
        refine (ih fun j' h₀ h₁ => hj j' h₀ (h₁.trans (Nat.le_succ j))).trans _ _ _
          (.rel _ _ ⟨by rw [pow_succ', Equiv.Perm.mul_apply], ?_⟩)
        rintro ⟨a, ha⟩
        exact (Q.isPassing_iff _).1 (hj (j + 1) j.succ_pos le_rfl) a
          ((Q.layout_slot a).symm.trans ha)
    exact ((key i rfl).symm _ _).trans _ _ _ (key i' e.symm)

end FieldTheoryResults.SurgeryHQFT.SurgeryPresentation

end
