/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rim.ImageLabels
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Proofs.Algebra.DrawnColours

/-!
# Fillings with other colours

Other colours of the same degrees on the arcs, with morphisms of the new rows at the coupons, give
a filling with the same surface and the same surgery presentations.

## Main definitions

* `ShortProofs.SurgeryHQFT.recolour`, `recolourPresentation`: the filling and its presentations.
* `ShortProofs.SurgeryHQFT.graphImageRecolour`: images of recoloured graphs.

## Main results

* `ShortProofs.SurgeryHQFT.value_recolourPresentation`: the values of the new presentations.
* `ShortProofs.SurgeryHQFT.rowMap_of_map`: morphisms of colours along the image of a row.
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT DefectTQFT.SurgeryHQFT HQFT
open FieldTheoryResults.SurgeryHQFT FurtherProofs.HQFTComparison

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- The filling with the colours `A` and the morphisms `f` in place of those of `P`. -/
def recolour (P : Filling S φ) (A : P.graph.Arc → C)
    (hA : ∀ a, S.grading.component (P.colouring.degree a) (A a))
    (f : ∀ c, rowObj S A (P.colouring.inputs c) ⟶ rowObj S A (P.colouring.outputs c)) :
    Filling S φ :=
  { P with colouring := { P.colouring with colour := A, colour_mem := hA, hom := f } }

/-- The slots of the coupons do not depend on the colours. -/
theorem firstSlot_recolour (P : Filling S φ) (A : P.graph.Arc → C)
    (hA : ∀ a, S.grading.component (P.colouring.degree a) (A a))
    (f : ∀ c, rowObj S A (P.colouring.inputs c) ⟶ rowObj S A (P.colouring.outputs c))
    {α : Type*} : ∀ (segs : List (Fin P.graph.coupons ⊕ α)) (c : Fin P.graph.coupons),
      (recolour P A hA f).firstSlot segs c = P.firstSlot segs c
  | [], _ => rfl
  | .inl c' :: r, c =>
    congrArg (fun t => if c' = c then 0 else P.graph.size c' + t) (firstSlot_recolour P A hA f r c)
  | .inr _ :: r, c => congrArg (1 + ·) (firstSlot_recolour P A hA f r c)

/-- A presentation of a filling presents the recoloured one. -/
def recolourPresentation {P : Filling S φ} (Q : SurgeryPresentation P) (A : P.graph.Arc → C)
    (hA : ∀ a, S.grading.component (P.colouring.degree a) (A a))
    (f : ∀ c, rowObj S A (P.colouring.inputs c) ⟶ rowObj S A (P.colouring.outputs c)) :
    SurgeryPresentation (recolour P A hA f) where
  slots := Q.slots
  components := Q.components
  word := Q.word
  segments := Q.segments
  segments_perm := Q.segments_perm
  shift := Q.shift
  linkDegree := Q.linkDegree
  length_eq := Q.length_eq
  row_eq := Q.row_eq
  slot := Q.slot
  slot_eq a := (Q.slot_eq a).trans
    (congrArg (· + (a.2 : ℕ)) (firstSlot_recolour P A hA f Q.segments a.1).symm)
  turns := Q.turns
  turns_pos := Q.turns_pos
  turns_end := Q.turns_end
  turns_between := Q.turns_between
  componentSlot := Q.componentSlot
  componentSlot_label := Q.componentSlot_label
  componentSlot_unique := Q.componentSlot_unique
  cover := Q.cover
  link := Q.link
  link_eq := Q.link_eq
  tube := Q.tube
  framing_eq := Q.framing_eq
  surgery := Q.surgery
  isSurgeryMap := Q.isSurgeryMap
  coupon_eq c q hq := (Q.coupon_eq c q hq).trans
    (congrArg (fun t => Q.surgery (Knot.stereoInv (drawnCoupon Q.slots t (P.graph.size c) q)))
      (firstSlot_recolour P A hA f Q.segments c).symm)
  arc_eq := Q.arc_eq
  viewed := Q.viewed
  homotopy := Q.homotopy
  viewed_high := Q.viewed_high
  meridian := Q.meridian
  shift_eq c := (firstSlot_recolour P A hA f Q.segments c).symm ▸ Q.shift_eq c

/-- The value of a presentation with other colours is the sum of the invariants of the drawing
with these colours. -/
theorem value_recolourPresentation [RightRigidCategory C] [PivotalCategoryB C] {P : Filling S φ}
    (Q : SurgeryPresentation P) (A : P.graph.Arc → C)
    (hA : ∀ a, S.grading.component (P.colouring.degree a) (A a))
    (f : ∀ c, rowObj S A (P.colouring.inputs c) ⟶ rowObj S A (P.colouring.outputs c))
    (D : k) (N : G → ℕ) (R : ∀ a, Fin (N a) → C) (hR : ∀ a i, S.grading.component a (R a i)) :
    (recolourPresentation Q A hA f).value D N R hR =
      D ^ (-(Q.components : ℤ) - 1) * ∑ l : ∀ c, Fin (N (Q.linkDegree c)),
        (∏ c, PivotalCategoryB.scalarDim k (R _ (l c))) *
          Q.drawnTrace hA (fun c => hR _ (l c)) f :=
  rfl

/-- The image of a graph is one of the graphs with other colours, when these correspond. -/
def graphImageRecolour {P Q : Filling S φ} {j : P.bare.W → Q.bare.W} (F : P.GraphImage Q j)
    {A : P.graph.Arc → C} {hA : ∀ a, S.grading.component (P.colouring.degree a) (A a)}
    {f : ∀ c, rowObj S A (P.colouring.inputs c) ⟶ rowObj S A (P.colouring.outputs c)}
    {B : Q.graph.Arc → C} {hB : ∀ a, S.grading.component (Q.colouring.degree a) (B a)}
    {g : ∀ c, rowObj S B (Q.colouring.inputs c) ⟶ rowObj S B (Q.colouring.outputs c)}
    (hcolour : ∀ a, B (arcImage F a) = A a)
    (hhom : ∀ c, ∃ h h', g (F.index c) = eqToHom h ≫ f c ≫ eqToHom h') :
    (recolour P A hA f).GraphImage (recolour Q B hB g) j where
  index := F.index
  index_injective := F.index_injective
  size_eq := F.size_eq
  perm_eq := F.perm_eq
  coupon_eq := F.coupon_eq
  arc_eq := F.arc_eq
  map_eq := F.map_eq
  arcTrack_eq := F.arcTrack_eq
  couponTrack_eq := F.couponTrack_eq
  colour_eq := hcolour
  hom_eq := hhom

/-- The object of the image of a row is that of the row, when the colours correspond. -/
theorem rowObj_of_map {ι ι' : Type} {e : ι → ι'} {r : List (G × ι)} {r' : List (G × ι')}
    (hr : r' = r.map (Prod.map id e)) {V : ι' → C} {W : ι → C} (hV : ∀ a, V (e a) = W a) :
    rowObj S V r' = rowObj S W r := by
  subst hr
  obtain rfl : (fun a => V (e a)) = W := funext hV
  exact rowObj_map S V e r

/-- Morphisms of colours along the image of a row are those along the row, when they
correspond. -/
theorem rowMap_of_map {ι ι' : Type} {e : ι → ι'} {r : List (G × ι)} {r' : List (G × ι')}
    (hr : r' = r.map (Prod.map id e)) {V V' : ι' → C} {W W' : ι → C}
    (hV : ∀ a, V (e a) = W a) (hV' : ∀ a, V' (e a) = W' a) (φ : ∀ a, V a ⟶ V' a)
    (ψ : ∀ a, W a ⟶ W' a) (h : ∀ a, φ (e a) = eqToHom (hV a) ≫ ψ a ≫ eqToHom (hV' a).symm) :
    rowMap S r' (fun _ => φ) =
      eqToHom (rowObj_of_map hr hV) ≫ rowMap S r (fun _ => ψ) ≫
        eqToHom (rowObj_of_map hr hV').symm := by
  subst hr
  obtain rfl : (fun a => V (e a)) = W := funext hV
  obtain rfl : (fun a => V' (e a)) = W' := funext hV'
  obtain rfl : (fun a => φ (e a)) = ψ := funext fun a => by simpa using h a
  rw [← rowMap_map_assoc]
  simp

end ShortProofs.SurgeryHQFT

end
