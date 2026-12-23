import Canon.Bridge.Proofs.CGP.SlicedWord
import Canon.Other.Proofs.Lemmas.Knot.Tangle.MapColoursMoves
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RenormalizedInvariant

/-!
# A closed word cut at one of its colours

The coupons of a closed word of slices get right nested rows. A colour of a line of the word
gives a cut word, and the closure of the expression of the cut word has the bracketed class of the
closed word.

## Main results

* `RibbonDiagramB.OtherBridge.rowsValue_closure`
* `RibbonDiagramB.OtherBridge.exists_cutExpression`
-/

universe v u

open CategoryTheory MonoidalCategory RibbonGraphB

noncomputable section

namespace RibbonDiagramB.OtherBridge

open Canon Canon.SlicedTangle Canon.SlicedTangle.DiagramCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The expression of a word between two single upward ends, between the bare ends. -/
def endExpression {V : C} (T : SlicedTangle C (BracketedColour C) [(V, true)] [(V, true)]) :
    RibbonDiagramB C (FreeMonoidalCategory.of (V, true)) (FreeMonoidalCategory.of (V, true)) :=
  (RibbonDiagramB.struct (nestSingle (V, true)).inv).comp
    ((rowsExpression T.slices T.isPath).comp (RibbonDiagramB.struct (nestSingle (V, true)).hom))

/-- **The bracketed class of the closure of a cut word is that of the closed word.** -/
theorem rowsValue_closure {V : C}
    (T : SlicedTangle C (BracketedColour C) [(V, true)] [(V, true)]) :
    rowsReading.value (closure (endExpression T)) =
      homMk (X := 𝟙_ _) (Y := 𝟙_ _) T.closeUp := by
  let P : DiagramCategory C (BracketedColour C) := ⟨[(V, true)]⟩
  let Q : DiagramCategory C (BracketedColour C) := ⟨[(V, false)]⟩
  let f : P ⟶ P := homMk T
  have h1 : rowsReading.value (endExpression T) = f := by
    refine (value_conj (fun {_ _} box => box) _ _ _ f rfl rfl (lineRow_eq (ends_nest _))
      (lineRow_eq (ends_nest _)) (rowsValue_rowsExpression T)).trans ?_
    exact (Category.id_comp _).trans (Category.comp_id _)
  have key : ∀ g : P ⟶ P,
      ((g ≫ (RibbonCategory.twist P).hom) ⊗ₘ 𝟙 Q) ≫ (β_ P Q).hom ≫
        (generatorHom (.cap (V, false)) : Q ⊗ P ⟶ 𝟙_ _) =
      g ▷ Q ≫ (generatorHom (.cap (V, true)) : P ⊗ Q ⟶ 𝟙_ _) := fun g => by
    rw [tensorHom_id, comp_whiskerRight, Category.assoc]
    exact congrArg (g ▷ Q ≫ ·) (generatorHom_cap_up V).symm
  refine Eq.trans (congrArg ((generatorHom (.cup (V, true)) : 𝟙_ _ ⟶ P ⊗ Q) ≫ ·)
    ((congrArg (fun g : P ⟶ P => ((g ≫ (RibbonCategory.twist P).hom) ⊗ₘ 𝟙 Q) ≫ (β_ P Q).hom ≫
      (generatorHom (.cap (V, false)) : Q ⊗ P ⟶ 𝟙_ _)) h1).trans (key f))) ?_
  exact homMk_eq_of_slices (by
    simp [SlicedTangle.closeUp, SlicedTangle.comp, SlicedTangle.whiskerRight, ofGenerator, Q,
      TangleEnd.flip])

section Bracket

variable [BraidedCategory C] [RibbonCategory C]

/-- A colour of coupons with right nested rows. -/
def bracketBox {s t : List (TangleEnd C)} (f : CouponColour C s t) :
    BracketedColour C (s.map (Prod.map _root_.id _root_.id))
      (t.map (Prod.map _root_.id _root_.id)) where
  source := nest s
  target := nest t
  ends_source := (ends_nest s).trans (List.map_id s).symm
  ends_target := (ends_nest t).trans (List.map_id t).symm
  colour := (lineIso (nest s)).inv ≫ eqToHom (congrArg evalFunctor.obj (line_nest s)) ≫
    (f : endsObject (_root_.id : C → C) s ⟶ endsObject (_root_.id : C → C) t) ≫
      eqToHom (congrArg evalFunctor.obj (line_nest t)).symm ≫ (lineIso (nest t)).hom

/-- Forgetting the nested rows gives the coupon back. -/
theorem forget_bracketBox {s t : List (TangleEnd C)} (f : CouponColour C s t) :
    (Generator.coupon (forgetBox (bracketBox f)) : Generator C (CouponColour C)) =
      Generator.coupon f := by
  have key : ∀ {s' t' : List (TangleEnd C)} (hs : ends (nest s) = s') (ht : ends (nest t) = t'),
      (Generator.coupon (forgetBox ⟨nest s, nest t, hs, ht, (bracketBox f).colour⟩) :
        Generator C (CouponColour C)) = Generator.coupon f := by
    intro s' t' hs ht
    obtain rfl : s = s' := (ends_nest s).symm.trans hs
    obtain rfl : t = t' := (ends_nest t).symm.trans ht
    refine congrArg Generator.coupon ?_
    show _ ≫ ((lineIso (nest s)).hom ≫ ((lineIso (nest s)).inv ≫ _ ≫ f ≫ _ ≫
      (lineIso (nest t)).hom) ≫ (lineIso (nest t)).inv) ≫ _ = f
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    erw [Category.assoc, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, eqToHom_trans,
      eqToHom_trans_assoc]
    exact (Category.id_comp _).trans (Category.comp_id _)
  exact key _ _

/-- A word with right nested rows at its coupons. -/
abbrev bracketWord {s t : List (TangleEnd C)} (d : SlicedTangle C (CouponColour C) s t) :
    SlicedTangle C (BracketedColour C) (s.map (Prod.map _root_.id _root_.id))
      (t.map (Prod.map _root_.id _root_.id)) :=
  d.mapColours _root_.id (fun {_ _} f => bracketBox f)

/-- Forgetting the nested rows of a word gives the word back. -/
theorem slices_forget_bracketWord {s t : List (TangleEnd C)}
    (d : SlicedTangle C (CouponColour C) s t) :
    (forgetWord (bracketWord d)).slices = d.slices := by
  have key : ∀ x : Slice C (CouponColour C),
      forgetSlice (Slice.mapColours _root_.id (fun {_ _} f => bracketBox f) x) = x := by
    rintro ⟨l, g, r⟩
    have hid : ∀ l : List (TangleEnd C), l.map (Prod.map _root_.id _root_.id) = l :=
      fun l => List.map_id l
    cases g with
    | crossing a b o =>
      show (⟨l.map _, Generator.crossing a b o, r.map _⟩ : Slice C (CouponColour C)) = _
      rw [hid, hid]
    | cup a =>
      show (⟨l.map _, Generator.cup a, r.map _⟩ : Slice C (CouponColour C)) = _
      rw [hid, hid]
    | cap a =>
      show (⟨l.map _, Generator.cap a, r.map _⟩ : Slice C (CouponColour C)) = _
      rw [hid, hid]
    | coupon box =>
      show (⟨l.map _, Generator.coupon (forgetBox (bracketBox box)), r.map _⟩ :
        Slice C (CouponColour C)) = ⟨l, Generator.coupon box, r⟩
      rw [forget_bracketBox, hid, hid]
  show (d.slices.map _).map forgetSlice = d.slices
  rw [List.map_map]
  exact (List.map_congr_left fun x _ => key x).trans (List.map_id _)

omit [BraidedCategory C] [RibbonCategory C] in
/-- Changed colours of a closed up word. -/
theorem slices_mapColours_closeUp {κ : Type*} {K : List (TangleEnd κ) → List (TangleEnd κ) → Type*}
    {σ : C → κ} {g : ∀ {s t : List (TangleEnd C)}, CouponColour C s t →
      K (s.map (Prod.map σ _root_.id)) (t.map (Prod.map σ _root_.id))}
    {V : C} (T : SlicedTangle C (CouponColour C) [(V, true)] [(V, true)]) :
    (T.closeUp.mapColours σ g).slices = (SlicedTangle.closeUp (T.mapColours σ g)).slices := by
  simp only [SlicedTangle.closeUp, SlicedTangle.mapColours, SlicedTangle.comp,
    SlicedTangle.whiskerRight, ofGenerator, List.map_append, map_mapColours_whisker]
  rfl

/-- **A colour of a closed word cuts it: a closure of an expression has the bracketed class of the
word.** -/
theorem exists_cutExpression {I : ObjectProperty C} (d : ClosedRibbonGraphDiagram C)
    (h : HasEdgeColouredIn d I) :
    ∃ (V : C) (_ : I V) (T : RibbonDiagramB C (FreeMonoidalCategory.of (V, true))
        (FreeMonoidalCategory.of (V, true))),
      rowsReading.value (closure T) = homMk (X := 𝟙_ _) (Y := 𝟙_ _) (bracketWord d) := by
  obtain ⟨V, hV, T, hT⟩ := RenormalizedInvariant.exists_isCuttingPresentation d h
  refine ⟨V, hV, endExpression (bracketWord T), (rowsValue_closure (bracketWord T)).trans ?_⟩
  refine Eq.trans (homMk_eq_of_slices (slices_mapColours_closeUp T).symm) ?_
  exact Quotient.sound (Equivalent.mapColours _ _ hT)

end Bracket

end RibbonDiagramB.OtherBridge

end
