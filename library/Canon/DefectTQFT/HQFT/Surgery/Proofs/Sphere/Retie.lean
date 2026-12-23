/-
A presentation with the labels of its link moved by elements.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Assembly.Presentation.Gauge
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Proofs.Algebra.DrawnColours

/-!
# Retied presentations

The element of a label of a link component may be multiplied by an element of the component if its
degree is conjugated by the same element: strands keep their degrees, so this is again a
presentation, on the same drawing.

## Main definitions

* `ShortProofs.SurgeryHQFT.retiedPresentation`: the presentation.

## Main results

* `ShortProofs.SurgeryHQFT.drawnTrace_retiedPresentation_one`: retied by ones, the same invariant.
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT Braid
open FieldTheoryResults.SurgeryHQFT

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- Passing strands renamed leave the first slots of the coupons. -/
theorem firstSlot_map_passing (P : Filling S φ) {α β : Type*} (f : α → β) :
    ∀ (segs : List (Fin P.graph.coupons ⊕ α)) (c : Fin P.graph.coupons),
      P.firstSlot (segs.map (Sum.map id f)) c = P.firstSlot segs c
  | [], _ => rfl
  | .inl c' :: r, c => by
    simp [Filling.firstSlot, firstSlot_map_passing P f r c]
  | .inr _ :: r, c => by
    simp [Filling.firstSlot, firstSlot_map_passing P f r c]

variable {P : Filling S φ} (Q : SurgeryPresentation P) (t : Fin Q.components → G)

/-- A label with the element of its component on the right. -/
def retieLabel (a : G × (P.graph.Arc ⊕ Fin Q.components)) :
    G × (P.graph.Arc ⊕ Fin Q.components) :=
  (a.1 * Sum.elim (fun _ => 1) t a.2, a.2)

/-- The degree that keeps the strands of a retied component. -/
def retieDegree (c : Fin Q.components) : G :=
  (t c)⁻¹ * Q.linkDegree c * t c

/-- Retied labels have the degrees of the labels. -/
theorem strandDegree_retieLabel (a : G × (P.graph.Arc ⊕ Fin Q.components)) :
    strandDegree (Sum.elim P.colouring.degree (retieDegree Q t)) (retieLabel Q t a) =
      strandDegree (Sum.elim P.colouring.degree Q.linkDegree) a := by
  obtain ⟨g, a | c⟩ := a <;> simp [strandDegree, retieLabel, retieDegree, mul_assoc]

/-- A row of the coupons whose labels are on arcs is not retied. -/
theorem map_retieLabel_drawn (s : G) (l : List (G × P.graph.Arc)) :
    ((l.map (Prod.map id Sum.inl)).map (moveLabel s)).map (retieLabel Q t) =
      (l.map (Prod.map id Sum.inl)).map (moveLabel s) := by
  simp [List.map_map, Function.comp_def, retieLabel, moveLabel]

/-- The row above the word, retied. -/
theorem layerTop_retie : ∀ segs : List (Fin P.graph.coupons ⊕ (G × (P.graph.Arc ⊕ Fin Q.components))),
    layerTop P.drawnInputs Q.shift (segs.map (Sum.map id (retieLabel Q t))) =
      (layerTop P.drawnInputs Q.shift segs).map (retieLabel Q t)
  | [] => rfl
  | .inl c :: r => by
    simp only [List.map_cons, Sum.map_inl, id_eq, layerTop, List.map_append, layerTop_retie r]
    rw [Filling.drawnInputs, map_retieLabel_drawn]
  | .inr _ :: r => by
    simp only [List.map_cons, Sum.map_inr, layerTop, List.map_append, List.map_nil,
      layerTop_retie r]

/-- The row below the word, retied. -/
theorem layerBottom_retie :
    ∀ segs : List (Fin P.graph.coupons ⊕ (G × (P.graph.Arc ⊕ Fin Q.components))),
      layerBottom P.drawnOutputs Q.shift (segs.map (Sum.map id (retieLabel Q t))) =
        (layerBottom P.drawnOutputs Q.shift segs).map (retieLabel Q t)
  | [] => rfl
  | .inl c :: r => by
    simp only [List.map_cons, Sum.map_inl, id_eq, layerBottom, List.map_append, layerBottom_retie r]
    rw [Filling.drawnOutputs, map_retieLabel_drawn]
  | .inr _ :: r => by
    simp only [List.map_cons, Sum.map_inr, layerBottom, List.map_append, List.map_nil,
      layerBottom_retie r]

/-- **The retied presentation.** -/
def retiedPresentation : SurgeryPresentation P :=
  { Q with
    segments := Q.segments.map (Sum.map id (retieLabel Q t))
    segments_perm := by
      have h : (Q.segments.map (Sum.map id (retieLabel Q t))).filterMap Sum.getLeft? =
          Q.segments.filterMap Sum.getLeft? := by
        rw [List.filterMap_map]
        congr 1
        funext a
        cases a <;> rfl
      exact h ▸ Q.segments_perm
    linkDegree := retieDegree Q t
    length_eq := by rw [layerTop_retie, List.length_map, Q.length_eq]
    row_eq := by
      rw [layerTop_retie, layerBottom_retie, ← Q.row_eq]
      exact DefectTQFT.SurgeryHQFT.OpenBook.wordRow_map
        (Sum.elim P.colouring.degree (retieDegree Q t))
        (Sum.elim P.colouring.degree Q.linkDegree) (Sum.elim (fun _ => 1) t) id
        (fun a => by
          rcases a with a | c <;> simp [retieDegree, mul_assoc]) Q.word _
    slot_eq := fun a => by rw [firstSlot_map_passing, Q.slot_eq]
    componentSlot_label := fun c => by
      obtain ⟨g, hg⟩ := Q.componentSlot_label c
      exact ⟨g * t c, by rw [layerTop_retie, List.getElem?_map, hg]; rfl⟩
    coupon_eq := fun c q hq => by rw [firstSlot_map_passing]; exact Q.coupon_eq c q hq
    meridian := fun i => by
      obtain ⟨p, a, ha, hp, e⟩ := Q.meridian i
      exact ⟨p, retieLabel Q t a, by rw [layerTop_retie, List.getElem?_map, ha]; rfl, hp,
        e.trans (strandDegree_retieLabel Q t a).symm⟩
    shift_eq := fun c => by
      obtain ⟨p, hp, e⟩ := Q.shift_eq c
      exact ⟨p, by simpa only [firstSlot_map_passing] using hp, e⟩ }

variable [RightRigidCategory C] [PivotalCategoryB C]

/-- **Retied by ones a presentation has the invariant of the drawing.** -/
theorem drawnTrace_retiedPresentation_one {A : P.graph.Arc → C}
    (hA : ∀ a, S.grading.component (P.colouring.degree a) (A a)) {B : Fin Q.components → C}
    (hB : ∀ c, S.grading.component (Q.linkDegree c) (B c))
    (hB' : ∀ c, S.grading.component ((retiedPresentation Q fun _ => 1).linkDegree c) (B c))
    (f : ∀ c, rowObj S A (P.colouring.inputs c) ⟶ rowObj S A (P.colouring.outputs c)) :
    (retiedPresentation Q fun _ => 1).drawnTrace hA hB' f = Q.drawnTrace hA hB f := by
  have key : ∀ {d d' : P.graph.Arc ⊕ Fin Q.components → G}
      {segs segs' : List (Fin P.graph.coupons ⊕ (G × (P.graph.Arc ⊕ Fin Q.components)))}
      (_ : d = d') (_ : segs = segs') (hd hd' h h'),
      couponBraidTrace S (Sum.elim A B) P.drawnInputs P.drawnOutputs Q.shift (Q.arcHom B f)
          d hd Q.word segs h =
        couponBraidTrace S (Sum.elim A B) P.drawnInputs P.drawnOutputs Q.shift (Q.arcHom B f)
          d' hd' Q.word segs' h' := by
    rintro d _ segs _ rfl rfl hd hd' h h'
    rfl
  refine key (funext fun a => ?_) ?_ _ _ _ _
  · rcases a with a | c <;> simp [retiedPresentation, retieDegree]
  · simp only [retiedPresentation]
    refine (List.map_congr_left fun a _ => ?_).trans (List.map_id _)
    rcases a with c | ⟨g, a | c⟩ <;> simp [retieLabel]

end ShortProofs.SurgeryHQFT

end
