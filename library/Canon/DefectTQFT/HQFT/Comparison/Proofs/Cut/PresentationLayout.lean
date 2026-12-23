/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.Exterior.Layout
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Assembly.Presentation.Gauge
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Proofs.Algebra.PresentationChains

/-!
# The layout and the rows of a presentation

The coupons and arcs of a surgery presentation are a layout on its slots.  The rows above and
below its word, read as a group element and a degree for each slot, follow the word with the slots
as labels and agree where no arc starts.

## Main definitions

* `FieldTheoryResults.SurgeryHQFT.SurgeryPresentation.layout`: the layout.
* `FieldTheoryResults.SurgeryHQFT.SurgeryPresentation.topAt`, `bottomAt`: the labels at a slot.
* `FieldTheoryResults.SurgeryHQFT.SurgeryPresentation.slotDegree`: the degree at a slot.

## Main results

* `SurgeryPresentation.bottomAt_eq_topAt`: off the coupons the rows agree.
* `SurgeryPresentation.wordRow_bottomAt`: the row below follows the word to the row above.
-/

open CategoryTheory TensorCat DefectTQFT HQFT
open Braid (strandPerm)
open DefectTQFT.SurgeryHQFT (length_wordRow)

universe w w' v' v u

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT.SurgeryPresentation

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {P : Filling S φ}
  (Q : SurgeryPresentation P)

theorem slot_injective : Function.Injective Q.slot := fun a a' e => by
  have h := Q.label_slot a
  rw [e, Q.label_slot a'] at h
  simpa using h.symm

/-- **The layout of a presentation.** -/
def layout : CutExterior.Layout Q.word where
  coupons := P.graph.coupons
  first := P.firstSlot Q.segments
  size := P.graph.size
  size_pos := P.graph.size_pos
  first_add_le c := by
    have h := (Q.slot ⟨c, P.graph.size c - 1, Nat.sub_lt (P.graph.size_pos c) one_pos⟩).isLt
    rw [Q.slot_eq] at h
    have := P.graph.size_pos c
    dsimp only at h
    omega
  apart c c' hc := by
    by_contra h
    push Not at h
    have := P.graph.size_pos c
    have := P.graph.size_pos c'
    have e := congrArg Sigma.fst (Q.slot_injective
      (a₁ := ⟨c, max (P.firstSlot Q.segments c) (P.firstSlot Q.segments c') -
        P.firstSlot Q.segments c, by omega⟩)
      (a₂ := ⟨c', max (P.firstSlot Q.segments c) (P.firstSlot Q.segments c') -
        P.firstSlot Q.segments c', by omega⟩) (Fin.ext (by
      simp only [Q.slot_eq]
      omega)))
    exact hc e
  next := P.graph.perm
  turns := Q.turns
  turns_pos := Q.turns_pos
  turns_end a :=
    (congrArg (fun i : Fin Q.slots => (((strandPerm Q.word) ^ Q.turns a) i : ℕ))
      (Fin.ext (Q.slot_eq a).symm)).trans
      ((congrArg Fin.val (Q.turns_end a)).trans (Q.slot_eq _))
  turns_between a i h₀ h₁ a' e := by
    refine Q.turns_between a i h₀ h₁ a' (Fin.ext ?_)
    rw [Q.slot_eq a', ← e]
    exact congrArg (fun j : Fin Q.slots => (((strandPerm Q.word) ^ i) j : ℕ))
      (Fin.ext (Q.slot_eq a))

/-- The slots of the inputs in the layout are those of the presentation. -/
theorem layout_slot (a : P.graph.Arc) : Q.layout.slot a = Q.slot a :=
  Fin.ext (Q.slot_eq a).symm

theorem length_layerBottom :
    (layerBottom P.drawnOutputs Q.shift Q.segments).length = Q.slots := by
  have h := Q.length_eq
  rwa [← Q.row_eq, length_wordRow] at h

/-- The label of a slot above the word. -/
def topAt (i : Fin Q.slots) : G × (P.graph.Arc ⊕ Fin Q.components) :=
  (layerTop P.drawnInputs Q.shift Q.segments)[i.val]'(by rw [Q.length_eq]; exact i.isLt)

/-- The label of a slot below the word. -/
def bottomAt (i : Fin Q.slots) : G × (P.graph.Arc ⊕ Fin Q.components) :=
  (layerBottom P.drawnOutputs Q.shift Q.segments)[i.val]'(by
    rw [Q.length_layerBottom]; exact i.isLt)

/-- The degree of the arc or component at a slot. -/
def slotDegree (i : Fin Q.slots) : G :=
  Sum.elim P.colouring.degree Q.linkDegree (Q.topAt i).2

/-- **Off the inputs of the coupons the two rows agree.** -/
theorem bottomAt_eq_topAt {i : Fin Q.slots} (hi : i ∉ Set.range Q.layout.slot) :
    Q.bottomAt i = Q.topAt i := by
  have hlen : ∀ c, (P.drawnInputs (l := Q.components) c).length =
      (P.drawnOutputs (l := Q.components) c).length :=
    fun c => by rw [P.length_drawnInputs, P.length_drawnOutputs]
  have h := getElem?_layer_of_isPassing P.drawnInputs P.drawnOutputs Q.shift hlen Q.segments i
    ((Q.isPassing_iff i).2 fun a e => hi ⟨a, (Q.layout_slot a).trans e⟩)
  rw [List.getElem?_eq_getElem (by rw [Q.length_eq]; exact i.isLt),
    List.getElem?_eq_getElem (by rw [Q.length_layerBottom]; exact i.isLt)] at h
  exact (Option.some_injective _ h).symm

/-- The label above is that below where the strand comes from. -/
theorem topAt_snd (i : Fin Q.slots) :
    (Q.topAt i).2 = (Q.bottomAt (strandPerm Q.word i)).2 := by
  have h := getElem?_wordRow_snd (d := Sum.elim P.colouring.degree Q.linkDegree) Q.word
    (layerBottom P.drawnOutputs Q.shift Q.segments) Q.length_layerBottom i
  rw [Q.row_eq, List.getElem?_eq_getElem (by rw [Q.length_eq]; exact i.isLt),
    List.getElem?_eq_getElem (by rw [Q.length_layerBottom]; exact Fin.isLt _)] at h
  simpa [topAt, bottomAt] using h

/-- **The row below follows the word to the row above**, with the slots as labels. -/
theorem wordRow_bottomAt :
    wordRow (fun j => Q.slotDegree ((strandPerm Q.word).symm j)) Q.word
        (List.ofFn fun j => ((Q.bottomAt j).1, j)) =
      List.ofFn fun i => ((Q.topAt i).1, strandPerm Q.word i) := by
  set d' : Fin Q.slots → G := fun j => Q.slotDegree ((strandPerm Q.word).symm j)
  set r := List.ofFn fun j : Fin Q.slots => ((Q.bottomAt j).1, j)
  have hr : r.length = Q.slots := List.length_ofFn
  have hmap := DefectTQFT.SurgeryHQFT.OpenBook.wordRow_map
      (Sum.elim P.colouring.degree Q.linkDegree) d' 1
    (fun j => (Q.bottomAt j).2) (fun j => by
      simp only [d', slotDegree, Pi.one_apply, one_mul, inv_one, mul_one]
      rw [Q.topAt_snd, Equiv.apply_symm_apply]) Q.word r
  rw [show r.map (fun p => (p.1 * (1 : Fin Q.slots → G) p.2, (Q.bottomAt p.2).2)) =
      layerBottom P.drawnOutputs Q.shift Q.segments from
    List.ext_getElem (by simp [r, Q.length_layerBottom]) fun j _ _ => by simp [r, bottomAt],
    Q.row_eq] at hmap
  have hlen : (wordRow d' Q.word r).length = Q.slots := by rw [length_wordRow, hr]
  refine List.ext_getElem (by simp [hlen]) fun j hj hj' => ?_
  have hj₀ : j < Q.slots := hlen ▸ hj
  rw [List.getElem_ofFn]
  refine Prod.ext ?_ ?_
  · have e := congrArg (·[j]?) hmap
    simp only [List.getElem?_map, List.getElem?_eq_getElem hj,
      List.getElem?_eq_getElem (show j < _ from Q.length_eq.symm ▸ hj₀), Option.map_some,
      Option.some.injEq, Pi.one_apply, mul_one] at e
    exact (congrArg Prod.fst e).symm
  · have h := getElem?_wordRow_snd (d := d') Q.word r hr ⟨j, hj₀⟩
    rw [List.getElem?_eq_getElem hj,
      List.getElem?_eq_getElem (hr.symm ▸ Fin.isLt _), List.getElem_ofFn] at h
    simpa using h

end FieldTheoryResults.SurgeryHQFT.SurgeryPresentation

end
