/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rim.ImageLabels
import Canon.DefectTQFT.HQFT.Surgery.Proofs.ArcImage
import Canon.Lemmas.DefectTQFT.GModular.Neutral
import Canon.Lemmas.ShortProofs.SurgeryHQFT.Product.RevTrace
import Canon.Lemmas.TensorCat.GCrossed.SelfExtension
import Canon.Lemmas.TensorCat.RevBraided

/-!
# The neutral filling of a second colouring

A second colouring of the graph of a filling by objects of degree `1` colours the same graph over
the point in the neutral component with reversed braiding.  Images of graphs with corresponding
second colourings give images of these fillings, and second colourings are carried along images.

## Main definitions

* `ShortProofs.SurgeryHQFT.neutralFilling`: the filling over the point.
* `ShortProofs.SurgeryHQFT.GraphImage.IsCorresponding`: second colourings carried to each other.
* `ShortProofs.SurgeryHQFT.GraphImage.toNeutral`: the image of the neutral fillings.

## Main results

* `ShortProofs.SurgeryHQFT.exists_isCorresponding`: colourings carried along a surjective image.
* `ShortProofs.SurgeryHQFT.exists_isCorresponding_union`: colourings carried along a union.
* `ShortProofs.SurgeryHQFT.exists_isCorresponding_restrict`: colourings restricted to a piece.
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT FieldTheoryResults.SurgeryHQFT
open DefectTQFT.GModular (neutralBraided)
open FurtherProofs.HQFTComparison (arcImage exists_arcImage inputs_image outputs_image)

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

/-- The loops of the point. -/
def pointConcat : FundamentalGroup.Concat PUnit.{1} PUnit.unit ≃* PUnit.{1} where
  toFun _ := PUnit.unit
  invFun _ := 1
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := rfl
  map_mul' _ _ := rfl

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C]

/-- The objects of degree `1`, with reversed braiding. -/
abbrev RevNeutral (S : BraidedGCrossed k G C) : Type u :=
  RevBraided (S.grading.component 1).FullSubcategory

variable [MonoidalPreadditive C]

/-- The neutral component with reversed braiding, as a crossed category over the trivial group. -/
abbrev revNeutralCrossed (S : BraidedGCrossed k G C) :
    BraidedGCrossed k PUnit.{1} (RevNeutral S) :=
  letI := neutralBraided S
  BraidedGCrossed.overPUnit k (RevNeutral S)

/-- Forgetting the group element of a label. -/
abbrev forgetLabel {ι : Type} : G × ι → PUnit.{1} × ι :=
  Prod.map (fun _ => PUnit.unit) id

variable (S : BraidedGCrossed k G C)

/-- A row over the trivial group is the product of the underlying colours. -/
theorem rowObj_revNeutral_obj {ι : Type} (V : ι → RevNeutral S) : ∀ r : List (G × ι),
    (rowObj (revNeutralCrossed S) V (r.map forgetLabel)).obj =
      neutralRowObj (fun a => (V a).obj) r
  | [] => rfl
  | a :: r => congrArg ((V a.2).obj ⊗ ·) (rowObj_revNeutral_obj V r)

variable {S} {X : Type v'} [TopologicalSpace X] {x : X} {φ : FundamentalGroup.Concat X x ≃* G}

section Filling

variable (P : Filling S φ) (A : NeutralDecoration P)

/-- The colours of a second colouring in the neutral component. -/
def revColour (a : P.graph.Arc) : RevNeutral S :=
  ⟨A.colour a, A.colour_mem a⟩

omit [MonoidalPreadditive C] in
/-- The inputs over the trivial group. -/
theorem map_forgetLabel_inputs (c : Fin P.graph.coupons) :
    (P.colouring.inputs c).map forgetLabel =
      List.ofFn fun i => (PUnit.unit.{1}, (⟨c, i⟩ : P.graph.Arc)) := by
  simp [Colouring.inputs, List.map_ofFn, Function.comp_def]

omit [MonoidalPreadditive C] in
/-- The outputs over the trivial group. -/
theorem map_forgetLabel_outputs (c : Fin P.graph.coupons) :
    (P.colouring.outputs c).map forgetLabel =
      List.ofFn fun j => (PUnit.unit.{1}, P.graph.perm.symm ⟨c, j⟩) := by
  simp [Colouring.outputs, List.map_ofFn, Function.comp_def]

/-- The row of the inputs in the neutral component. -/
theorem rowObj_inputs_obj (c : Fin P.graph.coupons) :
    (rowObj (revNeutralCrossed S) (revColour P A)
      (List.ofFn fun i => (PUnit.unit.{1}, (⟨c, i⟩ : P.graph.Arc)))).obj =
      neutralRowObj A.colour (P.colouring.inputs c) := by
  rw [← map_forgetLabel_inputs]
  exact rowObj_revNeutral_obj S _ _

/-- The row of the outputs in the neutral component. -/
theorem rowObj_outputs_obj (c : Fin P.graph.coupons) :
    (rowObj (revNeutralCrossed S) (revColour P A)
      (List.ofFn fun j => (PUnit.unit.{1}, P.graph.perm.symm ⟨c, j⟩))).obj =
      neutralRowObj A.colour (P.colouring.outputs c) := by
  rw [← map_forgetLabel_outputs]
  exact rowObj_revNeutral_obj S _ _

/-- The colouring over the point by a second colouring. -/
def neutralColouring :
    Colouring (revNeutralCrossed S) pointConcat P.graph (.const _ PUnit.unit) where
  arcTrack _ := Path.refl _
  couponTrack _ := Path.refl _
  degree _ := 1
  degree_eq a := by
    obtain ⟨y, p, l, hp, hl, -⟩ := P.colouring.degree_eq a
    exact ⟨PUnit.unit, Path.refl _, Path.refl _, fun s => ⟨(hp s).1, rfl⟩,
      fun s => ⟨(hl s).1, rfl⟩, rfl⟩
  colour := revColour P A
  colour_mem _ := Or.inl rfl
  inElem _ _ := 1
  inElem_eq c i := by
    obtain ⟨p, hp, -⟩ := P.colouring.inElem_eq c i
    exact ⟨Path.refl _, fun s => ⟨(hp s).1, rfl⟩, rfl⟩
  outElem _ _ := 1
  outElem_eq c j := by
    obtain ⟨y, p, q, hp, hq, -⟩ := P.colouring.outElem_eq c j
    exact ⟨PUnit.unit, Path.refl _, Path.refl _, fun s => ⟨(hp s).1, rfl⟩,
      fun s => ⟨(hq s).1, rfl⟩, rfl⟩
  hom c := ObjectProperty.homMk
    (eqToHom (rowObj_inputs_obj P A c) ≫ A.hom c ≫ eqToHom (rowObj_outputs_obj P A c).symm)

/-- The filling over the point coloured by a second colouring. -/
def neutralFilling : Filling (revNeutralCrossed S) pointConcat where
  bare := P.bare
  isEmpty₀ := P.isEmpty₀
  graph := P.graph
  map := .const _ PUnit.unit
  map_basepoint _ _ _ := rfl
  colouring := neutralColouring P A

end Filling

section Images

variable {P Q : Filling S φ} {j : P.bare.W → Q.bare.W}

/-- Second colourings carried to each other by an image of graphs. -/
structure GraphImage.IsCorresponding (F : P.GraphImage Q j) (A : NeutralDecoration P)
    (B : NeutralDecoration Q) : Prop where
  colour_eq : ∀ a, B.colour (arcImage F a) = A.colour a
  hom_eq : ∀ c, ∃ h h', B.hom (F.index c) = eqToHom h ≫ A.hom c ≫ eqToHom h'

omit [MonoidalPreadditive C] in
/-- The underlying morphisms of equal morphisms up to equalities. -/
theorem exists_eq_conj_of_hom {X Y X' Y' : RevNeutral S} (f : X ⟶ Y) (g : X' ⟶ Y')
    (hX : X' = X) (hY : Y = Y') (h : g.hom = eqToHom (congrArg (fun Z => Z.obj) hX) ≫ f.hom ≫
      eqToHom (congrArg (fun Z => Z.obj) hY)) :
    ∃ h h', g = eqToHom h ≫ f ≫ eqToHom h' := by
  subst hX hY
  exact ⟨rfl, rfl, ObjectProperty.hom_ext _ (by simpa using h)⟩

omit [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] in
/-- Conjugates of conjugates by equalities. -/
theorem conj_congr {X₁ X₂ X₃ X₄ Y₁ Y₂ Y₃ Y₄ : C} (f : X₁ ⟶ Y₁) (a : X₂ = X₃) (b : X₃ = X₁)
    (c : Y₁ = Y₃) (d : Y₃ = Y₂) (a' : X₂ = X₄) (b' : X₄ = X₁) (c' : Y₁ = Y₄) (d' : Y₄ = Y₂) :
    eqToHom a ≫ (eqToHom b ≫ f ≫ eqToHom c) ≫ eqToHom d =
      eqToHom a' ≫ (eqToHom b' ≫ f ≫ eqToHom c') ≫ eqToHom d' := by
  subst a b c d a' c'
  simp

/-- **An image of graphs carrying second colourings is one of the neutral fillings.** -/
def GraphImage.toNeutral (F : P.GraphImage Q j) {A : NeutralDecoration P}
    {B : NeutralDecoration Q} (hAB : GraphImage.IsCorresponding F A B) :
    (neutralFilling P A).GraphImage (neutralFilling Q B) j where
  index := F.index
  index_injective := F.index_injective
  size_eq := F.size_eq
  perm_eq := F.perm_eq
  coupon_eq := F.coupon_eq
  arc_eq := F.arc_eq
  map_eq _ _ _ := rfl
  arcTrack_eq _ _ := rfl
  couponTrack_eq _ _ := rfl
  colour_eq a := ObjectProperty.FullSubcategory.ext (hAB.colour_eq a)
  hom_eq c := by
    obtain ⟨h, h', e⟩ := hAB.hom_eq c
    refine exists_eq_conj_of_hom (S := S) _ _ ?_ ?_ ?_
    · exact ObjectProperty.FullSubcategory.ext
        ((rowObj_inputs_obj Q B _).trans (h.trans (rowObj_inputs_obj P A c).symm))
    · exact ObjectProperty.FullSubcategory.ext
        ((rowObj_outputs_obj P A c).trans (h'.trans (rowObj_outputs_obj Q B _).symm))
    · show eqToHom _ ≫ B.hom (F.index c) ≫ eqToHom _ =
        eqToHom _ ≫ (eqToHom _ ≫ A.hom c ≫ eqToHom _) ≫ eqToHom _
      rw [e]
      exact conj_congr _ _ _ _ _ _ _ _ _

omit [MonoidalPreadditive C] in
/-- Colours that extend a second colouring extend it on rows. -/
theorem neutralRowObj_image (F : P.GraphImage Q j) (A : NeutralDecoration P)
    {V : Q.graph.Arc → C} (hV : ∀ a, V (arcImage F a) = A.colour a) (c : Fin P.graph.coupons) :
    neutralRowObj V (Q.colouring.inputs (F.index c)) =
        neutralRowObj A.colour (P.colouring.inputs c) ∧
      neutralRowObj V (Q.colouring.outputs (F.index c)) =
        neutralRowObj A.colour (P.colouring.outputs c) := by
  rw [inputs_image F, outputs_image F, neutralRowObj_map, neutralRowObj_map, funext hV]
  exact ⟨rfl, rfl⟩

omit [MonoidalPreadditive C] in
/-- The morphisms of a second colouring can be put on the image of a graph. -/
theorem exists_hom_image (F : P.GraphImage Q j) (A : NeutralDecoration P)
    {V : Q.graph.Arc → C} (hV : ∀ a, V (arcImage F a) = A.colour a)
    (f₀ : ∀ c, neutralRowObj V (Q.colouring.inputs c) ⟶
      neutralRowObj V (Q.colouring.outputs c)) :
    ∃ f : ∀ c, neutralRowObj V (Q.colouring.inputs c) ⟶
        neutralRowObj V (Q.colouring.outputs c),
      (∀ c, ∃ h h', f (F.index c) = eqToHom h ≫ A.hom c ≫ eqToHom h') ∧
        ∀ c ∉ range F.index, f c = f₀ c := by
  classical
  refine ⟨fun c' => if h : c' ∈ range F.index then
      eqToHom ((congrArg (fun c => neutralRowObj V (Q.colouring.inputs c)) h.choose_spec.symm).trans
          (neutralRowObj_image F A hV h.choose).1) ≫ A.hom h.choose ≫
        eqToHom ((neutralRowObj_image F A hV h.choose).2.symm.trans
          (congrArg (fun c => neutralRowObj V (Q.colouring.outputs c)) h.choose_spec))
    else f₀ c', fun c => ?_, fun c hc => dif_neg hc⟩
  refine ⟨(neutralRowObj_image F A hV c).1, (neutralRowObj_image F A hV c).2.symm, ?_⟩
  have h : F.index c ∈ range F.index := mem_range_self c
  refine (dif_pos h).trans ?_
  have key : ∀ (c₀ : Fin P.graph.coupons), c₀ = c → ∀ hi ho,
      eqToHom hi ≫ A.hom c₀ ≫ eqToHom ho =
        eqToHom (neutralRowObj_image F A hV c).1 ≫ A.hom c ≫
          eqToHom (neutralRowObj_image F A hV c).2.symm := by
    rintro _ rfl _ _
    rfl
  exact key _ (F.index_injective h.choose_spec) _ _

omit [MonoidalPreadditive C] in
/-- **A second colouring is carried along an image that meets every coupon.** -/
theorem exists_isCorresponding (F : P.GraphImage Q j) (hF : Function.Surjective F.index)
    (A : NeutralDecoration P) : ∃ B, GraphImage.IsCorresponding F A B := by
  have hs : ∀ b, ∃ a, arcImage F a = b := fun b => exists_arcImage F b (hF _)
  choose e he using hs
  have hV : ∀ a, A.colour (e (arcImage F a)) = A.colour a := fun a =>
    congrArg A.colour (arcImage_injective F (he _))
  obtain ⟨f, hf, -⟩ := exists_hom_image F A (V := fun b => A.colour (e b)) hV fun _ => 0
  exact ⟨⟨_, fun b => A.colour_mem _, f⟩, hV, hf⟩

omit [MonoidalPreadditive C] in
/-- **Second colourings of two pieces are carried to their union.** -/
theorem exists_isCorresponding_union {P' : Filling S φ} {j' : P'.bare.W → Q.bare.W}
    (F : P.GraphImage Q j) (F' : P'.GraphImage Q j')
    (hc : IsCompl (range F.index) (range F'.index)) (A : NeutralDecoration P)
    (A' : NeutralDecoration P') :
    ∃ B, GraphImage.IsCorresponding F A B ∧ GraphImage.IsCorresponding F' A' B := by
  classical
  have hs : ∀ b, ∃ a : P.graph.Arc ⊕ P'.graph.Arc, Sum.elim (arcImage F) (arcImage F') a = b :=
    fun b => by
      rcases (hc.sup_eq_top.ge (Set.mem_univ b.1) : b.1 ∈ range F.index ∪ range F'.index) with
        h | h
      · obtain ⟨a, ha⟩ := exists_arcImage F b h
        exact ⟨.inl a, ha⟩
      · obtain ⟨a, ha⟩ := exists_arcImage F' b h
        exact ⟨.inr a, ha⟩
  choose e he using hs
  have hdisj : ∀ a a', arcImage F a ≠ arcImage F' a' := fun a a' h =>
    hc.disjoint.ne_of_mem (mem_range_self a.1) (mem_range_self a'.1) (congrArg Sigma.fst h)
  have hinj : Function.Injective (Sum.elim (arcImage F) (arcImage F')) := by
    rintro (a | a) (b | b) h
    exacts [congrArg _ (arcImage_injective F h), (hdisj _ _ h).elim, (hdisj _ _ h.symm).elim,
      congrArg _ (arcImage_injective F' h)]
  let V : Q.graph.Arc → C := fun b => Sum.elim A.colour A'.colour (e b)
  have hV : ∀ a, V (arcImage F a) = A.colour a := fun a => by
    show Sum.elim _ _ (e _) = _
    rw [hinj (a₁ := e (arcImage F a)) (a₂ := .inl a) (he _)]
    rfl
  have hV' : ∀ a, V (arcImage F' a) = A'.colour a := fun a => by
    show Sum.elim _ _ (e _) = _
    rw [hinj (a₁ := e (arcImage F' a)) (a₂ := .inr a) (he _)]
    rfl
  obtain ⟨f', hf', -⟩ := exists_hom_image F' A' (V := V) hV' fun _ => 0
  obtain ⟨f, hf, hrest⟩ := exists_hom_image F A (V := V) hV f'
  refine ⟨⟨V, fun b => ?_, f⟩, ⟨hV, hf⟩, hV', fun c => ?_⟩
  · show S.grading.component 1 (Sum.elim _ _ (e b))
    rcases e b with a | a
    exacts [A.colour_mem a, A'.colour_mem a]
  · obtain ⟨h, h', he'⟩ := hf' c
    exact ⟨h, h', (hrest _ (Set.disjoint_right.1 hc.disjoint (mem_range_self c))).trans he'⟩

omit [MonoidalPreadditive C] in
/-- **A second colouring restricts to the piece of an image.** -/
theorem exists_isCorresponding_restrict (F : P.GraphImage Q j) (B : NeutralDecoration Q) :
    ∃ A, GraphImage.IsCorresponding F A B := by
  have hr : ∀ c,
      neutralRowObj B.colour (Q.colouring.inputs (F.index c)) =
          neutralRowObj (fun a => B.colour (arcImage F a)) (P.colouring.inputs c) ∧
        neutralRowObj B.colour (Q.colouring.outputs (F.index c)) =
          neutralRowObj (fun a => B.colour (arcImage F a)) (P.colouring.outputs c) := fun c => by
    rw [inputs_image F, outputs_image F, neutralRowObj_map, neutralRowObj_map]
    exact ⟨rfl, rfl⟩
  refine ⟨⟨_, fun a => B.colour_mem _,
    fun c => eqToHom (hr c).1.symm ≫ B.hom (F.index c) ≫ eqToHom (hr c).2⟩, fun _ => rfl,
      fun c => ⟨(hr c).1, (hr c).2.symm, ?_⟩⟩
  simp

end Images

end ShortProofs.SurgeryHQFT

end
