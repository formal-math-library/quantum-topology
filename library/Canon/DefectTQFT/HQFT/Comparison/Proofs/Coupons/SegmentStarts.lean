/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Coupons.SegsProduct
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.PresentationLayout
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.TurnedRow
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rows.StrandProduct

/-!
# The segments and the rim above the word of a presentation

The segments of the level of the coupons of a presentation begin at the first slots of their
coupons and fill its slots.  In a labelled row above the word the side of the rim that is not
trivial undoes the product of the strands.

## Main results

* `SurgeryPresentation.segStart_segments`, `segStart_segments_length`: the slots of segments.
* `SurgeryPresentation.rimRelation_front`: the rim closes the product of the strands.
-/

open CategoryTheory TensorCat DefectTQFT HQFT Set Function
open DefectTQFT.TetraSystem DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
open DefectTQFT.BookPage (rimOf)
open FieldTheoryResults.BookStages (rimDegree)
open FieldTheoryResults.CouponRows (segStart)

universe w w' v' v u

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {P : Filling S φ} {l : ℕ}

theorem segStart_eq_firstSlot : ∀ (segs : List (Fin P.graph.coupons ⊕ (G × (P.graph.Arc ⊕ Fin l)))),
    (segs.filterMap Sum.getLeft?).Nodup → ∀ (i : Fin segs.length) (c : Fin P.graph.coupons),
      segs.get i = .inl c → segStart P.graph.size segs i = P.firstSlot segs c
  | [], _, i, _, _ => i.elim0
  | s :: r, hnd, ⟨0, _⟩, c, h => by
    obtain rfl : s = .inl c := h
    simp [segStart, Filling.firstSlot]
  | .inl c' :: r, hnd, ⟨i + 1, hi⟩, c, h => by
    have hc : c ∈ r.filterMap Sum.getLeft? :=
      List.mem_filterMap.2
        ⟨_, List.get_mem r ⟨i, Nat.lt_of_succ_lt_succ hi⟩, by simp at h; simp [h]⟩
    obtain ⟨hc', hnd'⟩ : c' ∉ r.filterMap Sum.getLeft? ∧ (r.filterMap Sum.getLeft?).Nodup := by
      simpa using hnd
    rw [FieldTheoryResults.CouponRows.segStart_cons_succ, Sum.elim_inl, Filling.firstSlot,
      if_neg fun e : c' = c => hc' (e ▸ hc)]
    exact congrArg _ (segStart_eq_firstSlot r hnd' ⟨i, _⟩ c h)
  | .inr b :: r, hnd, ⟨i + 1, hi⟩, c, h => by
    rw [FieldTheoryResults.CouponRows.segStart_cons_succ, Sum.elim_inr, Filling.firstSlot]
    exact congrArg _ (segStart_eq_firstSlot r (by simpa [List.filterMap_cons] using hnd)
      ⟨i, Nat.lt_of_succ_lt_succ hi⟩ c h)

theorem length_layerTop_eq_segStart (shift : Fin P.graph.coupons → G) :
    ∀ segs : List (Fin P.graph.coupons ⊕ (G × (P.graph.Arc ⊕ Fin l))),
      segStart P.graph.size segs segs.length = (layerTop P.drawnInputs shift segs).length
  | [] => rfl
  | .inl c :: r => by
    rw [List.length_cons, FieldTheoryResults.CouponRows.segStart_cons_succ,
      length_layerTop_eq_segStart shift r, layerTop, List.length_append, List.length_map,
      Filling.length_drawnInputs, Sum.elim_inl]
  | .inr b :: r => by
    rw [List.length_cons, FieldTheoryResults.CouponRows.segStart_cons_succ,
      length_layerTop_eq_segStart shift r, layerTop, List.length_append, List.length_singleton,
      Sum.elim_inr]

namespace SurgeryPresentation

variable (Q : SurgeryPresentation P)

/-- The segments begin at the first slots of their coupons. -/
theorem segStart_segments (i : Fin Q.segments.length) (c : Fin P.graph.coupons)
    (h : Q.segments.get i = .inl c) :
    segStart P.graph.size Q.segments i = P.firstSlot Q.segments c :=
  segStart_eq_firstSlot Q.segments
    (Q.segments_perm.nodup_iff.2 (List.nodup_finRange _)) i c h

/-- The segments fill the slots. -/
theorem segStart_segments_length :
    segStart P.graph.size Q.segments Q.segments.length = Q.slots :=
  (length_layerTop_eq_segStart Q.shift Q.segments).trans Q.length_eq

/-- **The rim of the labelled row above the word closes the product of its strands.** -/
theorem rimRelation_front {η : PathDegree (punctured Q.slots) G}
    (h : IsRowLabelledAt Q.word η (fun k => (Q.topAt k).1) Q.slotDegree) :
    (rimDegree (rimOf (pageEdge Q.word η)) 5)⁻¹ *
          (rimDegree (rimOf (pageEdge Q.word η)) 4)⁻¹ *
        (rimDegree (rimOf (pageEdge Q.word η)) 3)⁻¹ *
        ((layerTop P.drawnInputs Q.shift Q.segments).map fun s =>
          (strandDegree (Sum.elim P.colouring.degree Q.linkDegree) s)⁻¹).reverse.prod *
      ((rimDegree (rimOf (pageEdge Q.word η)) 2)⁻¹⁻¹ *
        (rimDegree (rimOf (pageEdge Q.word η)) 1)⁻¹⁻¹) =
      (rimDegree (rimOf (pageEdge Q.word η)) 0)⁻¹ := by
  have hrow := mul_eq_prod_strandDegree_mul h.isRow.2
  rw [h.legs_eq, h.rimOf_eq] at hrow
  have hlist : (List.ofFn fun i => ((Q.topAt i).1, i)).map (strandDegree Q.slotDegree) =
      (layerTop P.drawnInputs Q.shift Q.segments).map
        (strandDegree (Sum.elim P.colouring.degree Q.linkDegree)) :=
    List.ext_getElem (by simp [Q.length_eq]) fun j _ _ => by
      simp [strandDegree, slotDegree, topAt]
  rw [hlist] at hrow
  simp only [one_mul] at hrow
  have hrev : ∀ l : List (G × (P.graph.Arc ⊕ Fin Q.components)),
      (l.map fun s => (strandDegree (Sum.elim P.colouring.degree Q.linkDegree) s)⁻¹).reverse.prod =
        (l.map (strandDegree (Sum.elim P.colouring.degree Q.linkDegree))).prod⁻¹ := fun l => by
    rw [List.prod_inv_reverse, List.map_map]
    rfl
  simp only [h.rimDegree_pageEdge (p := 0) (by decide), h.rimDegree_pageEdge (p := 1) (by decide),
    h.rimDegree_pageEdge (p := 2) (by decide), h.rimDegree_pageEdge (p := 3) (by decide),
    h.rimDegree_pageEdge (p := 4) (by decide), inv_one, mul_one, hrev]
  rw [← mul_inv_rev]
  exact inv_eq_one.2 hrow.symm

end SurgeryPresentation

end FieldTheoryResults.SurgeryHQFT

end
