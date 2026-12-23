import Canon.DGGPR.StateSpace.Proofs.GraphValue.WordFigures
import Canon.DGGPR.StateSpace.Proofs.RedToBlue.FamilyLabels
import Canon.DGGPR.StateSpace.Proofs.RedToBlue.LastPair

/-!
# Cut graphs of families and their members

A word with a colour for every red cycle is read as a word of families of the labels of the cycles.
The members of its drawing are the drawings of the words with these labels.

## Main definitions

* `Supplements.familyWord`: the word of families.

## Main results

* `Supplements.figure_filledWord`: the members of its drawing.
* `Supplements.figure_lastPair_app`: those of a coupon that makes the last pair.
-/

open CategoryTheory MonoidalCategory RibbonGraphB DGGPR
open Canon Canon.SlicedTangle Lyubashenko Lyubashenko.Bichrome
open LatticeConjectures.Skein (mapSpaceFigure)
open RibbonDiagramB.OtherBridge (BracketedColour bracketBox bracketWord)
open RibbonSkein.OtherBridge (labelArrow lineObjIso)

universe v' u' v u

noncomputable section

namespace Supplements

section Pair

variable {K : Type u'} [Category.{v'} K] [MonoidalCategory K] [RightRigidCategory K] {C : Type u}
  [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {φ : K → C}
  {ψ : Arrow K → Arrow C}

/-- The coupon that makes the last pair, with other colours. -/
theorem figure_lastPair {V : K} : ∀ (m : ℕ) (X : Fin (m + 1) → K)
    {c : V ⟶ RibbonDiagramB.obj (bottomRow 1 (fun _ => X (Fin.last m)) V)}
    {c' : φ V ⟶ RibbonDiagramB.obj (bottomRow 1 (fun _ => φ (X (Fin.last m))) (φ V))}
    (_ : Arrow.mk (c' ≫ (RibbonDiagramB.rowIso
        (bottomRow 1 (fun _ => φ (X (Fin.last m))) (φ V))).inv) =
      ψ (Arrow.mk (c ≫ (RibbonDiagramB.rowIso (bottomRow 1 (fun _ => X (Fin.last m)) V)).inv))),
    (lastPair m (fun j => φ (X j)) (V := φ V) c').figure = recolour φ ψ (lastPair m X c).figure
  | 0, X, _, _, h => recolour_coupon φ ψ (X := .of (V, true))
      (Y := bottomRow 1 (fun _ => X (Fin.last 0)) V)
        ((congrArg Arrow.mk (Category.id_comp _)).trans (h.trans
          (congrArg (fun f => ψ (Arrow.mk f)) (Category.id_comp _).symm)))
  | m + 1, X, _, _, h => recolour_tensor (recolour_id φ ψ
      (.tensor (.of (X 0, false)) (.of (X 0, true)))) (figure_lastPair m (fun j => X j.succ) h)

end Pair

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {F : C}
  (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F) {n : ℕ}

theorem mk_app_lineObjIso (x : Discrete (Fin n → C)) : ∀ s : List (TangleEnd (C ⊕ Fin n)),
    Arrow.mk ((lineObjIso (s.map (Prod.map (cycleFamily C n) _root_.id))).hom.app x) =
        Arrow.mk (lineObjIso (s.map (Prod.map (Sum.elim _root_.id x.as) _root_.id))).hom ∧
      Arrow.mk ((lineObjIso (s.map (Prod.map (cycleFamily C n) _root_.id))).inv.app x) =
        Arrow.mk (lineObjIso (s.map (Prod.map (Sum.elim _root_.id x.as) _root_.id))).inv
  | [] => ⟨rfl, rfl⟩
  | [(c, o)] => by
    obtain _ | _ := c <;> obtain _ | _ := o <;> exact ⟨rfl, rfl⟩
  | (c, o) :: b :: s => by
    obtain _ | _ := c <;> obtain _ | _ := o <;> exact (mk_app_lineObjIso x (b :: s)).imp
      (congrArg fun f : Arrow C => Arrow.mk (𝟙 _ ⊗ₘ f.hom))
      (congrArg fun f : Arrow C => Arrow.mk (𝟙 _ ⊗ₘ f.hom))

/-- The colours of coupons with labels are the members of families. -/
theorem labelArrow_fillBox (x : Discrete (Fin n → C)) {s t : List (TangleEnd (C ⊕ Fin n))}
    (f : CycleBox F n s t) :
    labelArrow (⟨_, _, fillBox i x.as f⟩ : CouponLabel C (CouponColour C)) =
      ((evaluation (Discrete (Fin n → C)) C).obj x).mapArrow.obj (labelArrow
        (⟨_, _, familyBox i f⟩ : CouponLabel (LabelColour (Fin n) C)
          (CouponColour (LabelColour (Fin n) C)))) :=
  (mk_comp_congr (mk_app_lineObjIso x s).1
    (mk_comp_congr (mk_app_familyBox x f) (mk_app_lineObjIso x t).2)).symm

theorem figure_lastPair_app {m : ℕ} {V : C} (y : Fin (m + 1) → C)
    (c : (LabelColour.blue V : LabelColour (Fin (m + 1)) C) ⟶ RibbonDiagramB.obj
      (bottomRow 1 (fun _ => LabelColour.red C (Fin.last m)) (LabelColour.blue V))) :
    (lastPair m y (V := V) (c.app ⟨y⟩)).figure =
      mapSpaceFigure ((evaluation (Discrete (Fin (m + 1) → C)) C).obj ⟨y⟩)
        (lastPair m (LabelColour.red C) c).figure :=
  figure_lastPair (φ := ((evaluation (Discrete (Fin (m + 1) → C)) C).obj ⟨y⟩).obj)
    (ψ := ((evaluation (Discrete (Fin (m + 1) → C)) C).obj ⟨y⟩).mapArrow.obj) m
    (LabelColour.red C) rfl

variable [BraidedCategory C] [Canon.RibbonCategory C] {V : C}
  (W : SlicedTangle (C ⊕ Fin n) (CycleBox F n) (cycleLine n V) [(.inl V, true)])

/-- The opened word with a colour for every cycle as a word of families of the labels, with nested
rows at its coupons. -/
def familyWord : SlicedTangle (LabelColour (Fin n) C) (BracketedColour (LabelColour (Fin n) C))
    (redPairs (List.ofFn (LabelColour.red C)) ++ [(LabelColour.blue V, true)])
    [(LabelColour.blue V, true)] :=
  (bracketWord (W.mapColours (cycleFamily C n) (familyBox i))).copy
    (by rw [List.map_id'', List.map_append, map_redPairs, List.map_ofFn]; · rfl
        exact fun _ => rfl)
    rfl

theorem map_forgetSlice_familyWord :
    (familyWord i W).slices.map RibbonDiagramB.OtherBridge.forgetSlice =
      W.slices.map (Slice.mapColours (cycleFamily C n) (familyBox i)) :=
  RibbonDiagramB.OtherBridge.slices_forget_bracketWord
    (W.mapColours (cycleFamily C n) (familyBox i))

/-- **The labelled cut graphs** are drawn by the members of the drawing of the word of families. -/
theorem figure_filledWord (x : Fin n → C) : (cutExpression (filledWord i x V W)).figure =
    mapSpaceFigure ((evaluation (Discrete (Fin n → C)) C).obj ⟨x⟩)
      (cutExpression (familyWord i W)).figure := by
  refine figure_cutExpression (φ := ((evaluation (Discrete (Fin n → C)) C).obj ⟨x⟩).obj)
    (ψ := ((evaluation (Discrete (Fin n → C)) C).obj ⟨x⟩).mapArrow.obj)
    (X' := LabelColour.red C) (V' := LabelColour.blue V) (X := x) (V := V) (fun _ => rfl) rfl ?_
  refine List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (List.forall₂_map_left_iff.2
    (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun a _ => ?_))))
  exact isRecoloured_mapColours (by rintro (_ | _) <;> rfl)
    (fun f => labelArrow_fillBox i ⟨x⟩ f) a

end Supplements

end
