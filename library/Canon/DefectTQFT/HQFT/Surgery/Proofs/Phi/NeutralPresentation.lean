/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Phi.NeutralFilling
import Canon.Lemmas.RibbonDiagram.RowComparison
import Canon.Lemmas.ShortProofs.SurgeryHQFT.Bridge.Proofs.Colours
import Canon.Lemmas.TensorCat.FullSubcategory
import Canon.Lemmas.TensorCat.SubcategoryModular

/-!
# Presentations of neutral fillings

A presentation of a filling presents the neutral filling of a second colouring with the same
drawing, the group elements forgotten.  Its value in the neutral component with reversed braiding
is the formula for the second colouring.

## Main definitions

* `ShortProofs.SurgeryHQFT.SurgeryPresentation.toNeutral`: the presentation.

## Main results

* `ShortProofs.SurgeryHQFT.value_toNeutral`: its value.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT FieldTheoryResults.SurgeryHQFT
open DefectTQFT.GModular (neutralBraided)
open RibbonDiagramB (arrow_comp_congr arrow_tensor_congr)

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {k : Type w} [Field k] {G : Type w'} [Group G]

section Rows

variable {ι : Type} {m : ℕ}

/-- Forgetting commutes with moving. -/
theorem forgetLabel_moveLabel (g : G) (g' : PUnit.{1}) (a : G × ι) :
    forgetLabel (moveLabel g a) = moveLabel g' (forgetLabel a) :=
  Prod.ext (Subsingleton.elim _ _) rfl

/-- Forgetting commutes with a crossing. -/
theorem crossRow_map_forgetLabel (d : ι → G) (d' : ι → PUnit.{1}) : ∀ i e (r : List (G × ι)),
    crossRow d' i e (r.map forgetLabel) = (crossRow d i e r).map forgetLabel
  | 0, true, _ :: _ :: _ =>
    List.cons_eq_cons.2 ⟨Prod.ext (Subsingleton.elim _ _) rfl, rfl⟩
  | 0, false, _ :: _ :: _ =>
    List.cons_eq_cons.2 ⟨rfl, List.cons_eq_cons.2 ⟨Prod.ext (Subsingleton.elim _ _) rfl, rfl⟩⟩
  | i + 1, e, _ :: r => congrArg (_ :: ·) (crossRow_map_forgetLabel d d' i e r)
  | _ + 1, _, [] => rfl
  | 0, true, [] => rfl
  | 0, true, [_] => rfl
  | 0, false, [] => rfl
  | 0, false, [_] => rfl

/-- Forgetting commutes with a word. -/
theorem wordRow_map_forgetLabel (d : ι → G) (d' : ι → PUnit.{1}) {n : ℕ} :
    ∀ (w : List (Fin (n - 1) × Bool)) (r : List (G × ι)),
      wordRow d' w (r.map forgetLabel) = (wordRow d w r).map forgetLabel
  | [], _ => rfl
  | a :: w, r => by
    rw [wordRow, wordRow, wordRow_map_forgetLabel d d' w r, crossRow_map_forgetLabel d]

/-- Forgetting commutes with moving a row. -/
theorem map_forgetLabel_move (g : G) (g' : PUnit.{1}) (r : List (G × ι)) :
    (r.map forgetLabel).map (moveLabel g') = (r.map (moveLabel g)).map forgetLabel := by
  simp only [List.map_map]
  exact List.map_congr_left fun a _ => (forgetLabel_moveLabel g g' a).symm

variable (inputs outputs : Fin m → List (G × ι)) (shift : Fin m → G) (shift' : Fin m → PUnit.{1})

/-- Forgetting commutes with the row above a level. -/
theorem layerTop_map_forgetLabel : ∀ segs : List (Fin m ⊕ (G × ι)),
    layerTop (fun c => (inputs c).map forgetLabel) shift' (segs.map (Sum.map id forgetLabel)) =
      (layerTop inputs shift segs).map forgetLabel
  | [] => rfl
  | .inl c :: r => by
    simp only [layerTop, List.map_cons, Sum.map_inl, id, List.map_append]
    rw [layerTop_map_forgetLabel r, map_forgetLabel_move (shift c)]
  | .inr a :: r => by
    simp only [layerTop, List.map_cons, Sum.map_inr, List.map_append, List.map_nil]
    rw [layerTop_map_forgetLabel r]

/-- Forgetting commutes with the row below a level. -/
theorem layerBottom_map_forgetLabel : ∀ segs : List (Fin m ⊕ (G × ι)),
    layerBottom (fun c => (outputs c).map forgetLabel) shift'
        (segs.map (Sum.map id forgetLabel)) = (layerBottom outputs shift segs).map forgetLabel
  | [] => rfl
  | .inl c :: r => by
    simp only [layerBottom, List.map_cons, Sum.map_inl, id, List.map_append]
    rw [layerBottom_map_forgetLabel r, map_forgetLabel_move (shift c)]
  | .inr a :: r => by
    simp only [layerBottom, List.map_cons, Sum.map_inr, List.map_append, List.map_nil]
    rw [layerBottom_map_forgetLabel r]

end Rows

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] {S : BraidedGCrossed k G C}

section Morphisms

variable {ι : Type} (V : ι → RevNeutral S)

omit [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C] in
/-- Inverses of isomorphisms that are equal as arrows. -/
theorem arrow_inv_congr {X Y X' Y' : C} (e : X ≅ Y) (e' : X' ≅ Y')
    (h : Arrow.mk e.hom = Arrow.mk e'.hom) : Arrow.mk e.inv = Arrow.mk e'.inv := by
  obtain rfl : X = X' := congrArg (fun φ : Arrow C => φ.left) h
  obtain rfl : Y = Y' := congrArg (fun φ : Arrow C => φ.right) h
  obtain rfl : e = e' := Iso.ext (Arrow.mk_injective _ _ h)
  rfl

/-- The underlying morphism of a crossing over the trivial group is the reversed crossing. -/
theorem arrow_crossHom_revNeutral (d : ι → G) (d' : ι → PUnit.{1})
    (hV : ∀ a, (revNeutralCrossed S).grading.component (d' a) (V a)) :
    ∀ i e (r : List (G × ι)),
      Arrow.mk (crossHom (revNeutralCrossed S) d' V hV i e (r.map forgetLabel)).hom =
        Arrow.mk (revCrossHom (fun a => (V a).obj) S d (fun a => (V a).property) i e r)
  | 0, true, a :: b :: r => by
    let Z := rowObj (revNeutralCrossed S) V (r.map forgetLabel)
    change Arrow.mk ((α_ (V a.2).obj (V b.2).obj Z.obj).inv ≫
      ((S.trivialBraiding (V b.2).obj (V b.2).property (V a.2).obj).inv ≫
        𝟙 (V b.2).obj ▷ (V a.2).obj) ▷ Z.obj ≫
      (α_ (V b.2).obj (V a.2).obj Z.obj).hom) = _
    rw [id_whiskerRight, Category.comp_id, revCrossHom]
    exact congrArg (fun W => Arrow.mk ((α_ (V a.2).obj (V b.2).obj W).inv ≫
      (S.trivialBraiding (V b.2).obj (V b.2).property (V a.2).obj).inv ▷ W ≫
      (α_ (V b.2).obj (V a.2).obj W).hom)) (rowObj_revNeutral_obj S V r)
  | 0, false, a :: b :: r => by
    let Z := rowObj (revNeutralCrossed S) V (r.map forgetLabel)
    change Arrow.mk ((α_ (V a.2).obj (V b.2).obj Z.obj).inv ≫
      ((𝟙 (V a.2).obj ≫ 𝟙 (V a.2).obj) ▷ (V b.2).obj ≫
        (S.trivialBraiding (V a.2).obj (V a.2).property (V b.2).obj).hom) ▷ Z.obj ≫
      (α_ (V b.2).obj (V a.2).obj Z.obj).hom) = _
    rw [Category.comp_id, id_whiskerRight, Category.id_comp, revCrossHom]
    exact congrArg (fun W => Arrow.mk ((α_ (V a.2).obj (V b.2).obj W).inv ≫
      (S.trivialBraiding (V a.2).obj (V a.2).property (V b.2).obj).hom ▷ W ≫
      (α_ (V b.2).obj (V a.2).obj W).hom)) (rowObj_revNeutral_obj S V r)
  | i + 1, e, a :: r => by
    change Arrow.mk ((V a.2).obj ◁
      (crossHom (revNeutralCrossed S) d' V hV i e (r.map forgetLabel)).hom) = _
    rw [revCrossHom, ← id_tensorHom, ← id_tensorHom]
    exact arrow_tensor_congr rfl (arrow_crossHom_revNeutral d d' hV i e r)
  | _ + 1, _, [] => rfl
  | 0, true, [] => rfl
  | 0, true, [_] => rfl
  | 0, false, [] => rfl
  | 0, false, [_] => rfl

/-- The underlying morphism of a word over the trivial group is that for the reversed braiding. -/
theorem arrow_wordHom_revNeutral (d : ι → G) (d' : ι → PUnit.{1})
    (hV : ∀ a, (revNeutralCrossed S).grading.component (d' a) (V a)) {n : ℕ} :
    ∀ (w : List (Fin (n - 1) × Bool)) (r : List (G × ι)),
      Arrow.mk (wordHom (revNeutralCrossed S) d' V hV w (r.map forgetLabel)).hom =
        Arrow.mk (revWordHom (fun a => (V a).obj) S d (fun a => (V a).property) w r)
  | [], r => congrArg (fun Z => Arrow.mk (𝟙 Z)) (rowObj_revNeutral_obj S V r)
  | a :: w, r => by
    rw [wordHom, revWordHom]
    refine arrow_comp_congr (arrow_wordHom_revNeutral d d' hV w r) ?_
    exact (congrArg (fun r' => Arrow.mk (crossHom (revNeutralCrossed S) d' V hV a.1.val a.2 r').hom)
      (wordRow_map_forgetLabel d d' w r)).trans (arrow_crossHom_revNeutral V d d' hV _ _ _)

/-- The comparison of rows side by side. -/
theorem arrow_rowAppendIso_revNeutral : ∀ r r' : List (G × ι),
    Arrow.mk (rowAppendIso (revNeutralCrossed S) V (r.map forgetLabel)
        (r'.map forgetLabel)).hom.hom =
      Arrow.mk (neutralRowAppendIso (fun a => (V a).obj) r r').hom
  | [], r' => congrArg (fun Z => Arrow.mk (λ_ Z).inv) (rowObj_revNeutral_obj S V r')
  | a :: r, r' => by
    rw [neutralRowAppendIso]
    refine arrow_comp_congr ?_ (congrArg₂ (fun U W => Arrow.mk (α_ (V a.2).obj U W).inv)
      (rowObj_revNeutral_obj S V r) (rowObj_revNeutral_obj S V r'))
    change Arrow.mk ((V a.2).obj ◁ (rowAppendIso (revNeutralCrossed S) V (r.map forgetLabel)
      (r'.map forgetLabel)).hom.hom) = _
    rw [whiskerLeftIso_hom, ← id_tensorHom, ← id_tensorHom]
    exact arrow_tensor_congr rfl (arrow_rowAppendIso_revNeutral r r')

/-- Moving a row over the trivial group does nothing. -/
theorem arrow_rowMoveIso_revNeutral (g : PUnit.{1}) : ∀ r : List (G × ι),
    Arrow.mk (rowMoveIso (revNeutralCrossed S) V g (r.map forgetLabel)).hom.hom =
      Arrow.mk (𝟙 (neutralRowObj (fun a => (V a).obj) r))
  | [] => rfl
  | a :: r => by
    change Arrow.mk ((𝟙 (V a.2).obj ⊗ₘ
      (rowMoveIso (revNeutralCrossed S) V g (r.map forgetLabel)).hom.hom) ≫
        𝟙 ((V a.2).obj ⊗ (rowObj (revNeutralCrossed S) V (r.map forgetLabel)).obj)) = _
    exact ((congrArg Arrow.mk (Category.comp_id _)).trans
      (arrow_tensor_congr rfl (arrow_rowMoveIso_revNeutral g r))).trans
        (congrArg Arrow.mk (id_tensorHom_id _ _))

variable {m : ℕ} (inputs outputs : Fin m → List (G × ι)) (shift : Fin m → G)
  (inputs' outputs' : Fin m → List (PUnit.{1} × ι)) (shift' : Fin m → PUnit.{1})
  (f : ∀ c, neutralRowObj (fun a => (V a).obj) (inputs c) ⟶
    neutralRowObj (fun a => (V a).obj) (outputs c))
  (f' : ∀ c, rowObj (revNeutralCrossed S) V (inputs' c) ⟶
    rowObj (revNeutralCrossed S) V (outputs' c))

/-- The underlying morphism of a level over the trivial group is that of the second colouring. -/
theorem arrow_layerHom_revNeutral (hin : ∀ c, inputs' c = (inputs c).map forgetLabel)
    (hout : ∀ c, outputs' c = (outputs c).map forgetLabel)
    (hf : ∀ c, Arrow.mk (f' c).hom = Arrow.mk (f c)) :
    ∀ segs : List (Fin m ⊕ (G × ι)),
      Arrow.mk (layerHom (revNeutralCrossed S) V inputs' outputs' shift' f'
          (segs.map (Sum.map id forgetLabel))).hom =
        Arrow.mk (neutralLayerHom (fun a => (V a).obj) inputs outputs shift f segs) := by
  obtain rfl : inputs' = fun c => (inputs c).map forgetLabel := funext hin
  obtain rfl : outputs' = fun c => (outputs c).map forgetLabel := funext hout
  intro segs
  induction segs with
  | nil => rfl
  | cons s r ih =>
    have happ : ∀ {l l' : List (PUnit.{1} × ι)} {o o' : List (G × ι)}, l = o.map forgetLabel →
        l' = o'.map forgetLabel →
        Arrow.mk (rowAppendIso (revNeutralCrossed S) V l l').hom.hom =
            Arrow.mk (neutralRowAppendIso (fun a => (V a).obj) o o').hom ∧
          Arrow.mk (rowAppendIso (revNeutralCrossed S) V l l').inv.hom =
            Arrow.mk (neutralRowAppendIso (fun a => (V a).obj) o o').inv := by
      rintro _ _ o o' rfl rfl
      exact ⟨arrow_rowAppendIso_revNeutral V o o', arrow_inv_congr
        ((ObjectProperty.ι _).mapIso (rowAppendIso (revNeutralCrossed S) V _ _)) _
        (arrow_rowAppendIso_revNeutral V o o')⟩
    have ht := layerTop_map_forgetLabel inputs shift shift' r
    have hb := layerBottom_map_forgetLabel outputs shift shift' r
    rcases s with c | a
    · have hti := map_forgetLabel_move (shift c) (shift' c) (inputs c)
      have hto := map_forgetLabel_move (shift c) (shift' c) (outputs c)
      rw [neutralLayerHom]
      refine arrow_comp_congr (happ hti ht).1 (arrow_comp_congr
        (arrow_tensor_congr ?_ ih) (happ hto hb).2)
      have hinv := arrow_inv_congr
        ((ObjectProperty.ι _).mapIso (rowMoveIso (revNeutralCrossed S) V (shift' c)
          ((outputs c).map forgetLabel))) (Iso.refl _)
        (arrow_rowMoveIso_revNeutral V (shift' c) (outputs c))
      refine (arrow_comp_congr (arrow_rowMoveIso_revNeutral V (shift' c) (inputs c))
        (arrow_comp_congr (hf c) hinv)).trans ?_
      rw [arrow_mk_eqToHom_comp]
      simp
    · rw [neutralLayerHom]
      refine arrow_comp_congr (happ (o := [a]) rfl ht).1
        (arrow_comp_congr (arrow_tensor_congr ?_ ih) (happ (o := [a]) rfl hb).2)
      rfl

end Morphisms

variable {X : Type v'} [TopologicalSpace X] {x : X} {φ : FundamentalGroup.Concat X x ≃* G}
  {P : Filling S φ}

section Presentation

variable (A : NeutralDecoration P)

/-- The first slots are those of the filling. -/
theorem firstSlot_neutral {α β : Type*} (g : α → β) :
    ∀ (r : List (Fin P.graph.coupons ⊕ α)) (c : Fin P.graph.coupons),
      (neutralFilling P A).firstSlot (r.map (Sum.map id g)) c = P.firstSlot r c
  | [], _ => rfl
  | .inl c' :: r, c => by
    change (if c' = c then 0 else
      P.graph.size c' + (neutralFilling P A).firstSlot (r.map (Sum.map id g)) c) =
        if c' = c then 0 else P.graph.size c' + P.firstSlot r c
    rw [firstSlot_neutral g r c]
  | .inr _ :: r, c => congrArg (1 + ·) (firstSlot_neutral g r c)

/-- The drawn inputs of the neutral filling forget the group elements. -/
theorem drawnInputs_neutral {l : ℕ} (c : Fin P.graph.coupons) :
    (neutralFilling P A).drawnInputs (l := l) c = (P.drawnInputs c).map forgetLabel := by
  change (List.ofFn fun i => (PUnit.unit.{1}, (⟨c, i⟩ : P.graph.Arc))).map (Prod.map id Sum.inl) =
    ((P.colouring.inputs c).map (Prod.map id Sum.inl)).map forgetLabel
  rw [← map_forgetLabel_inputs P c, List.map_map, List.map_map]
  rfl

/-- The drawn outputs of the neutral filling forget the group elements. -/
theorem drawnOutputs_neutral {l : ℕ} (c : Fin P.graph.coupons) :
    (neutralFilling P A).drawnOutputs (l := l) c = (P.drawnOutputs c).map forgetLabel := by
  change (List.ofFn fun j => (PUnit.unit.{1}, P.graph.perm.symm ⟨c, j⟩)).map
      (Prod.map id Sum.inl) =
    ((P.colouring.outputs c).map (Prod.map id Sum.inl)).map forgetLabel
  rw [← map_forgetLabel_outputs P c, List.map_map, List.map_map]
  rfl

variable (Q : SurgeryPresentation P)

/-- The row above the level of the neutral filling. -/
theorem layerTop_neutral : layerTop (neutralFilling P A).drawnInputs (fun _ => 1)
      (Q.segments.map (Sum.map id forgetLabel)) =
    (layerTop P.drawnInputs Q.shift Q.segments).map forgetLabel := by
  rw [show (neutralFilling P A).drawnInputs (l := Q.components) =
    fun c => (P.drawnInputs c).map forgetLabel from funext (drawnInputs_neutral A)]
  exact layerTop_map_forgetLabel _ _ _ _

/-- The row below the level of the neutral filling. -/
theorem layerBottom_neutral : layerBottom (neutralFilling P A).drawnOutputs (fun _ => 1)
      (Q.segments.map (Sum.map id forgetLabel)) =
    (layerBottom P.drawnOutputs Q.shift Q.segments).map forgetLabel := by
  rw [show (neutralFilling P A).drawnOutputs (l := Q.components) =
    fun c => (P.drawnOutputs c).map forgetLabel from funext (drawnOutputs_neutral A)]
  exact layerBottom_map_forgetLabel _ _ _ _

/-- A presentation of a filling presents the neutral filling of a second colouring. -/
def SurgeryPresentation.toNeutral : SurgeryPresentation (neutralFilling P A) where
  slots := Q.slots
  components := Q.components
  word := Q.word
  segments := Q.segments.map (Sum.map id forgetLabel)
  segments_perm := by
    have h : (Q.segments.map (Sum.map id forgetLabel)).filterMap Sum.getLeft? =
        Q.segments.filterMap Sum.getLeft? := by
      rw [List.filterMap_map]
      exact List.filterMap_congr fun s _ => by rcases s with c | a <;> rfl
    exact h ▸ Q.segments_perm
  shift _ := 1
  linkDegree _ := 1
  length_eq := (congrArg List.length (layerTop_neutral A Q)).trans
    ((List.length_map _).trans Q.length_eq)
  row_eq := ((congrArg (wordRow _ Q.word) (layerBottom_neutral A Q)).trans
    ((wordRow_map_forgetLabel (Sum.elim P.colouring.degree Q.linkDegree) _ _ _).trans
      (congrArg (List.map forgetLabel) Q.row_eq))).trans (layerTop_neutral A Q).symm
  slot := Q.slot
  slot_eq a := (Q.slot_eq a).trans
    (congrArg (· + (a.2 : ℕ)) (firstSlot_neutral A forgetLabel _ _).symm)
  turns := Q.turns
  turns_pos := Q.turns_pos
  turns_end := Q.turns_end
  turns_between := Q.turns_between
  componentSlot := Q.componentSlot
  componentSlot_label c := by
    obtain ⟨t, ht⟩ := Q.componentSlot_label c
    exact ⟨PUnit.unit, (congrArg (fun r : List _ => r[(Q.componentSlot c : ℕ)]?)
      (layerTop_neutral A Q)).trans
        (List.getElem?_map.trans (congrArg (Option.map forgetLabel) ht))⟩
  componentSlot_unique := Q.componentSlot_unique
  cover := Q.cover
  link := Q.link
  link_eq := Q.link_eq
  tube := Q.tube
  framing_eq := Q.framing_eq
  surgery := Q.surgery
  isSurgeryMap := Q.isSurgeryMap
  coupon_eq c q hq := (Q.coupon_eq c q hq).trans (congrArg
    (fun n => Q.surgery (Knot.stereoInv (drawnCoupon Q.slots n (P.graph.size c) q)))
      (firstSlot_neutral A forgetLabel _ _).symm)
  arc_eq := Q.arc_eq
  viewed := .const _ PUnit.unit
  homotopy := .refl _
  viewed_high _ _ _ := rfl
  meridian i := by
    obtain ⟨p, a, ha, hp, -⟩ := Q.meridian i
    exact ⟨Path.refl _, forgetLabel a, (congrArg (fun r : List _ => r[(i : ℕ)]?)
      (layerTop_neutral A Q)).trans
        (List.getElem?_map.trans (congrArg (Option.map forgetLabel) ha)),
      fun s => ⟨(hp s).1, rfl⟩, rfl⟩
  shift_eq c := by
    obtain ⟨p, hp, -⟩ := Q.shift_eq c
    erw [firstSlot_neutral A forgetLabel Q.segments c]
    exact ⟨Path.refl _, fun s => ⟨(hp s).1, rfl⟩, rfl⟩

end Presentation

variable [RightRigidCategory C] [PivotalCategoryB C]

omit [MonoidalPreadditive C] in
/-- Endomorphisms that are equal as arrows have equal traces. -/
theorem scalarTrace_congr_arrow {Y Z : C} {f : Y ⟶ Y} {g : Z ⟶ Z}
    (h : Arrow.mk f = Arrow.mk g) :
    PivotalCategoryB.scalarTrace k f = PivotalCategoryB.scalarTrace k g := by
  obtain rfl : Y = Z := congrArg (fun φ : Arrow C => φ.left) h
  rw [Arrow.mk_injective _ _ h]

omit [MonoidalPreadditive C] [RightRigidCategory C] [PivotalCategoryB C] in
/-- The underlying morphism of a conjugate by equalities. -/
theorem arrow_hom_conj {Y Y' Z Z' : RevNeutral S} (h : Y = Y') (g : Y' ⟶ Z') (h' : Z' = Z) :
    Arrow.mk (eqToHom h ≫ g ≫ eqToHom h').hom = Arrow.mk g.hom := by
  subst h h'
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- **The invariant over the trivial group is the trace for the reversed braiding.** -/
theorem couponBraidTrace_revNeutral {ι : Type} (V : ι → RevNeutral S) {W : ι → C}
    (e : (fun a => (V a).obj) = W) (hW : ∀ a, S.grading.component 1 (W a)) {m : ℕ}
    (inputs outputs : Fin m → List (G × ι)) (shift : Fin m → G)
    {inputs' outputs' : Fin m → List (PUnit.{1} × ι)} (shift' : Fin m → PUnit.{1})
    (hin : ∀ c, inputs' c = (inputs c).map forgetLabel)
    (hout : ∀ c, outputs' c = (outputs c).map forgetLabel)
    (f : ∀ c, neutralRowObj W (inputs c) ⟶ neutralRowObj W (outputs c))
    (f' : ∀ c, rowObj (revNeutralCrossed S) V (inputs' c) ⟶
      rowObj (revNeutralCrossed S) V (outputs' c))
    (hf : ∀ c, Arrow.mk (f' c).hom = Arrow.mk (f c)) (d : ι → G) (d' : ι → PUnit.{1})
    (hV : ∀ a, (revNeutralCrossed S).grading.component (d' a) (V a)) {n : ℕ}
    (w : List (Fin (n - 1) × Bool)) (segs : List (Fin m ⊕ (G × ι)))
    (h : wordRow d w (layerBottom outputs shift segs) = layerTop inputs shift segs)
    (h' : wordRow d' w (layerBottom outputs' shift' (segs.map (Sum.map id forgetLabel))) =
      layerTop inputs' shift' (segs.map (Sum.map id forgetLabel))) :
    letI := neutralBraided S
    letI := S.grading.componentRigid
    letI : PivotalCategoryB (RevNeutral S) :=
      (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
    couponBraidTrace (revNeutralCrossed S) V inputs' outputs' shift' f' d' hV w
        (segs.map (Sum.map id forgetLabel)) h' =
      revTrace W S d hW inputs outputs shift f w segs h := by
  subst e
  obtain rfl : inputs' = fun c => (inputs c).map forgetLabel := funext hin
  obtain rfl : outputs' = fun c => (outputs c).map forgetLabel := funext hout
  let _ := neutralBraided S
  let _ := S.grading.componentRigid
  let _ : PivotalCategoryB (RevNeutral S) :=
    (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
  refine (endScalar_fullSubcategory k (S.grading.component 1) _).trans ?_
  refine scalarTrace_congr_arrow (k := k) (arrow_comp_congr ?_ (arrow_comp_congr ?_
    (arrow_layerHom_revNeutral V inputs outputs shift _ _ shift' f f' (fun _ => rfl) (fun _ => rfl)
      hf segs)))
  · exact (congrArg (fun r => Arrow.mk (wordHom (revNeutralCrossed S) d' V hV w r).hom)
      (layerBottom_map_forgetLabel outputs shift shift' segs)).trans
      (arrow_wordHom_revNeutral V d d' hV _ _)
  · have key : ∀ {Y Z : RevNeutral S} {A B : C} (q : Y = Z) (q' : A = B), Y.obj = A →
        Arrow.mk (eqToHom q).hom = Arrow.mk (eqToHom q') := by
      intro Y Z A B q q' hA
      subst q hA q'
      rfl
    refine key _ _ ?_
    rw [layerBottom_map_forgetLabel outputs shift shift' segs, wordRow_map_forgetLabel d d']
    exact rowObj_revNeutral_obj S V _

/-- **The value of the neutral presentation** is the formula of the second colouring. -/
theorem value_toNeutral (Q : SurgeryPresentation P) (A : NeutralDecoration P) (D : k) {N : ℕ}
    (I : Fin N → C) (hI : ∀ i, S.grading.component 1 (I i)) :
    letI := neutralBraided S
    letI := S.grading.componentRigid
    letI : PivotalCategoryB (RevNeutral S) :=
      (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
    (SurgeryPresentation.toNeutral A Q).value D (fun _ => N)
        (fun _ i => (⟨I i, hI i⟩ : RevNeutral S)) (fun _ _ => Or.inl rfl) =
      revValue Q A D I hI := by
  let _ := neutralBraided S
  let _ := S.grading.componentRigid
  let _ : PivotalCategoryB (RevNeutral S) :=
    (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
  unfold FieldTheoryResults.SurgeryHQFT.SurgeryPresentation.value revValue
  refine congrArg₂ (· * ·) rfl (Finset.sum_congr rfl fun l _ => congrArg₂ (· * ·)
    (Finset.prod_congr rfl fun c _ => endScalar_fullSubcategory k (S.grading.component 1) _) ?_)
  refine couponBraidTrace_revNeutral _ (funext fun a => by rcases a with a | a <;> rfl) _ _ _ _ _
    (drawnInputs_neutral A) (drawnOutputs_neutral A) _ _ (fun c => ?_) _ _ _ _ _ _ _
  exact (arrow_hom_conj _ _ _).trans
    ((arrow_mk_eqToHom_comp _ _ _).trans (arrow_mk_eqToHom_comp _ _ _).symm)

end ShortProofs.SurgeryHQFT

end
