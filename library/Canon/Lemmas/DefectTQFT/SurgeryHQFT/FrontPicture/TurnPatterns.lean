/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Autonomous.WordEval
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookPicture
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.MoveSlabs
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.Rows

/-!
# Turned coupons in front pictures

Between two rows a front picture has a coupon of two legs below and two above, with turns and at
most one crossing beside it.  From the values of the slabs with one event, between spectators on
the left and the right, the value between the outer rows is the turned coupon between them.  The
value has the form of a slab with one coupon, so a turned coupon may itself be turned.

## Main definitions

* `Autonomous.spanMap`: a morphism between the products of two lists, with factors about it.

## Main results

* `RibbonGraphB.Diagram.hasSlabValue_turnRight`, `hasSlabValue_turnLeft`: one leg turned on each
  side.
* `RibbonGraphB.Diagram.hasSlabValue_saddle`, `hasSlabValue_saddleTurned`: saddles.
* `DefectTQFT.SurgeryHQFT.couponSlab_pair`: the form in which a pair acts on a row.
-/

open CategoryTheory MonoidalCategory Set Autonomous Autonomous.WordCat RibbonGraphB
open TangleB.RibbonCat

universe w v u

noncomputable section

namespace Autonomous

variable {L : Type w} {D : Type u} [Category.{v} D] [MonoidalCategory D] (o : L → D)

/-- A morphism between the products of two lists, with the factors of two more lists about it. -/
abbrev spanMap (l a b r : List L) (g : listObj o a ⟶ listObj o b) :
    listObj o (l ++ (a ++ r)) ⟶ listObj o (l ++ (b ++ r)) :=
  listWhiskerLeft o l ((appIso o a r).hom ≫ g ▷ listObj o r ≫ (appIso o b r).inv)

/-- Morphisms between the same factors compose. -/
theorem spanMap_comp (l a b c r : List L) (g : listObj o a ⟶ listObj o b)
    (g' : listObj o b ⟶ listObj o c) :
    spanMap o l a b r g ≫ spanMap o l b c r g' = spanMap o l a c r (g ≫ g') := by
  simp [spanMap, ← listWhiskerLeft_comp, comp_whiskerRight]

/-- Factors about a morphism may be taken in two steps. -/
theorem spanMap_nest {Lc l l₀ a b r r₀ Rc U V : List L} (g : listObj o a ⟶ listObj o b)
    (hl : l₀ = Lc ++ l) (hr : r₀ = r ++ Rc) (hU : U = l ++ (a ++ r)) (hV : V = l ++ (b ++ r)) :
    spanMap o l₀ a b r₀ g =
      (castIso o (show l₀ ++ (a ++ r₀) = Lc ++ (U ++ Rc) by simp [hl, hr, hU])).hom ≫
      spanMap o Lc U V Rc ((castIso o hU).hom ≫ spanMap o l a b r g ≫
        (castIso o hV.symm).hom) ≫
      (castIso o (show Lc ++ (V ++ Rc) = l₀ ++ (b ++ r₀) by simp [hl, hr, hV])).hom := by
  subst hl hr hU hV
  let S : Sig := ⟨L, Equiv.refl L, PEmpty, PEmpty.elim, PEmpty.elim⟩
  have key : ∀ (m : List L) (r : List L), slabMap (S := S) o m g r = spanMap o m a b r g := by
    intro m r
    induction m with
    | nil => rfl
    | cons x m ih => exact congrArg (o x ◁ ·) ih
  have e : listWhiskerLeft o l ((appIso o a (r ++ Rc)).hom ≫ g ▷ listObj o (r ++ Rc) ≫
        (appIso o b (r ++ Rc)).inv) =
      (castIso o (show l ++ (a ++ (r ++ Rc)) = (l ++ (a ++ r)) ++ Rc by simp)).hom ≫
        (appIso o (l ++ (a ++ r)) Rc).hom ≫ spanMap o l a b r g ▷ listObj o Rc ≫
          (appIso o (l ++ (b ++ r)) Rc).inv ≫
        (castIso o (show (l ++ (b ++ r)) ++ Rc = l ++ (b ++ (r ++ Rc)) by simp)).hom :=
    (key l (r ++ Rc)).symm.trans ((slabMap_append_right (S := S) o l g r Rc _ _).trans (by
      rw [key l r]))
  change listWhiskerLeft o (Lc ++ l) _ = _
  rw [listWhiskerLeft_append, e]
  rw [← Category.assoc ((spanMap o l a b r g) ▷ listObj o Rc), ← Category.assoc (appIso o _ Rc).hom,
    listWhiskerLeft_comp, listWhiskerLeft_comp, listWhiskerLeft_castIso, listWhiskerLeft_castIso]
  simp only [spanMap, castIso_refl, Iso.refl_hom, Category.id_comp, Category.comp_id,
    Category.assoc, castIso_hom_trans, castIso_hom_trans_assoc]

end Autonomous

namespace DefectTQFT.SurgeryHQFT

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [BraidedCategory D]
  [RightRigidCategory D] [Preadditive D]

/-- The coevaluation at a cup of the colour `V`, of sign `d` on the left. -/
abbrev cupPair (θ : 𝟭 D ≅ 𝟭 D) (V : D) (d : Bool) :
    𝟙_ D ⟶ signedObj (V, d) ⊗ signedObj (V, !d) :=
  ((valuation θ V).pairing d).coevaluation'

/-- The evaluation at a cap of the colour `V`, of sign `d` on the right. -/
abbrev capPair (θ : 𝟭 D ≅ 𝟭 D) (V : D) (d : Bool) :
    signedObj (V, !d) ⊗ signedObj (V, d) ⟶ 𝟙_ D :=
  ((valuation θ V).pairing d).evaluation'

variable (θ : 𝟭 D ≅ 𝟭 D) (V W : D) (e f : Bool) (a d : D × Bool)

omit [Preadditive D] in
private theorem turnRight_local
    (t : signedObj a ⊗ signedObj (W, f) ⟶ signedObj (V, e) ⊗ signedObj d) :
    spanMap signedObj [(V, !e), a] [] [(W, f), (W, !f)] []
        ((valuation θ W).gen (.cup f) : listObj signedObj [] ⟶
          listObj signedObj [(W, f), (W, !f)]) ≫
      couponSlab [(V, !e)] [a, (W, f)] [(V, e), d] [(W, !f)] t ≫
      spanMap signedObj [] [(V, !e), (V, e)] [] [d, (W, !f)]
        ((valuation θ V).gen (.cap e) : listObj signedObj [(V, !e), (V, e)] ⟶
          listObj signedObj []) =
      (tensorListIso signedObj [(V, !e), a]).inv ≫
        BookPicture.turnRight t (cupPair θ W f) (capPair θ V e) ≫
        (tensorListIso signedObj [d, (W, !f)]).hom := by
  have hc : ((valuation θ W).gen (.cup f) : listObj signedObj [] ⟶
      listObj signedObj [(W, f), (W, !f)]) =
      cupPair θ W f ≫ signedObj (W, f) ◁ (ρ_ (signedObj (W, !f))).inv := rfl
  have hv : ((valuation θ V).gen (.cap e) : listObj signedObj [(V, !e), (V, e)] ⟶
      listObj signedObj []) =
      signedObj (V, !e) ◁ (ρ_ (signedObj (V, e))).hom ≫ capPair θ V e := rfl
  rw [hc, hv]
  generalize cupPair θ W f = cv
  generalize capPair θ V e = ev
  dsimp [spanMap, couponSlab, BookPicture.turnRight, listWhiskerLeft, tensorListIso,
    tensorListCons, Autonomous.appIso, List.map, Autonomous.listObj, RibbonGraphB.tensorList]
  simp
  monoidal

omit [Preadditive D] in
private theorem saddle_local {p : Bool}
    (t : signedObj a ⊗ signedObj (W, f) ⟶ signedObj d ⊗ signedObj (V, !e)) :
    spanMap signedObj [a, (V, e)] [] [(W, f), (W, !f)] []
        ((valuation θ W).gen (.cup f) : listObj signedObj [] ⟶
          listObj signedObj [(W, f), (W, !f)]) ≫
      crossSlab [a] p (V, e) (W, f) [(W, !f)] ≫
      couponSlab [] [a, (W, f)] [d, (V, !e)] [(V, e), (W, !f)] t ≫
      spanMap signedObj [d] [(V, !e), (V, e)] [] [(W, !f)]
        ((valuation θ V).gen (.cap e) : listObj signedObj [(V, !e), (V, e)] ⟶
          listObj signedObj []) =
      (tensorListIso signedObj [a, (V, e)]).inv ≫
        BookPicture.saddle t (crossMap p (signedObj (V, e)) (signedObj (W, f))) (cupPair θ W f)
          (capPair θ V e) ≫
        (tensorListIso signedObj [d, (W, !f)]).hom := by
  have hc : ((valuation θ W).gen (.cup f) : listObj signedObj [] ⟶
      listObj signedObj [(W, f), (W, !f)]) =
      cupPair θ W f ≫ signedObj (W, f) ◁ (ρ_ (signedObj (W, !f))).inv := rfl
  have hv : ((valuation θ V).gen (.cap e) : listObj signedObj [(V, !e), (V, e)] ⟶
      listObj signedObj []) =
      signedObj (V, !e) ◁ (ρ_ (signedObj (V, e))).hom ≫ capPair θ V e := rfl
  rw [hc, hv]
  generalize cupPair θ W f = cv
  generalize capPair θ V e = ev
  dsimp [spanMap, couponSlab, crossSlab, passMap, BookPicture.saddle, listWhiskerLeft,
    tensorListIso, tensorListCons, Autonomous.appIso, List.map, Autonomous.listObj,
    RibbonGraphB.tensorList]
  rw [crossMap_tensor_right, crossMap_unit_right]
  simp
  monoidal

omit [Preadditive D] in
private theorem turnLeft_local
    (t : signedObj (V, !f) ⊗ signedObj a ⟶ signedObj d ⊗ signedObj (W, !e)) :
    spanMap signedObj [] [] [(V, f), (V, !f)] [a, (W, e)]
        ((valuation θ V).gen (.cup f) : listObj signedObj [] ⟶
          listObj signedObj [(V, f), (V, !f)]) ≫
      couponSlab [(V, f)] [(V, !f), a] [d, (W, !e)] [(W, e)] t ≫
      spanMap signedObj [(V, f), d] [(W, !e), (W, e)] [] []
        ((valuation θ W).gen (.cap e) : listObj signedObj [(W, !e), (W, e)] ⟶
          listObj signedObj []) =
      (tensorListIso signedObj [a, (W, e)]).inv ≫
        BookPicture.turnLeft t (cupPair θ V f) (capPair θ W e) ≫
        (tensorListIso signedObj [(V, f), d]).hom := by
  have hc : ((valuation θ V).gen (.cup f) : listObj signedObj [] ⟶
      listObj signedObj [(V, f), (V, !f)]) =
      cupPair θ V f ≫ signedObj (V, f) ◁ (ρ_ (signedObj (V, !f))).inv := rfl
  have hv : ((valuation θ W).gen (.cap e) : listObj signedObj [(W, !e), (W, e)] ⟶
      listObj signedObj []) =
      signedObj (W, !e) ◁ (ρ_ (signedObj (W, e))).hom ≫ capPair θ W e := rfl
  rw [hc, hv]
  generalize cupPair θ V f = cv
  generalize capPair θ W e = ev
  dsimp [spanMap, couponSlab, BookPicture.turnLeft, listWhiskerLeft, tensorListIso,
    tensorListCons, Autonomous.appIso, List.map, Autonomous.listObj, RibbonGraphB.tensorList]
  simp
  monoidal

omit [Preadditive D] in
private theorem saddleTurned_local {p : Bool}
    (t : signedObj (V, !f) ⊗ signedObj a ⟶ signedObj (W, e) ⊗ signedObj d) :
    spanMap signedObj [] [] [(V, f), (V, !f)] [(W, !e), a]
        ((valuation θ V).gen (.cup f) : listObj signedObj [] ⟶
          listObj signedObj [(V, f), (V, !f)]) ≫
      crossSlab [(V, f)] p (V, !f) (W, !e) [a] ≫
      couponSlab [(V, f), (W, !e)] [(V, !f), a] [(W, e), d] [] t ≫
      spanMap signedObj [(V, f)] [(W, !e), (W, e)] [] [d]
        ((valuation θ W).gen (.cap e) : listObj signedObj [(W, !e), (W, e)] ⟶
          listObj signedObj []) =
      (tensorListIso signedObj [(W, !e), a]).inv ≫
        BookPicture.saddleTurned t (crossMap p (signedObj (V, !f)) (signedObj (W, !e)))
          (cupPair θ V f) (capPair θ W e) ≫
        (tensorListIso signedObj [(V, f), d]).hom := by
  have hc : ((valuation θ V).gen (.cup f) : listObj signedObj [] ⟶
      listObj signedObj [(V, f), (V, !f)]) =
      cupPair θ V f ≫ signedObj (V, f) ◁ (ρ_ (signedObj (V, !f))).inv := rfl
  have hv : ((valuation θ W).gen (.cap e) : listObj signedObj [(W, !e), (W, e)] ⟶
      listObj signedObj []) =
      signedObj (W, !e) ◁ (ρ_ (signedObj (W, e))).hom ≫ capPair θ W e := rfl
  rw [hc, hv]
  generalize cupPair θ V f = cv
  generalize capPair θ W e = ev
  dsimp [spanMap, couponSlab, crossSlab, passMap, BookPicture.saddleTurned, listWhiskerLeft,
    tensorListIso, tensorListCons, Autonomous.appIso, List.map, Autonomous.listObj,
    RibbonGraphB.tensorList]
  rw [crossMap_tensor_right, crossMap_unit_right]
  simp
  monoidal

omit [Preadditive D] in
/-- A crossing of neighbours as a morphism of two factors between the others. -/
theorem crossSlab_eq_spanMap (l : List (D × Bool)) (p : Bool) (y t : D × Bool)
    (r : List (D × Bool)) :
    crossSlab l p y t r = spanMap signedObj l [y, t] [t, y] r (passMap signedObj p y [t] []) := by
  refine congrArg (listWhiskerLeft signedObj l) ?_
  simp only [passMap, crossMap_tensor_right, crossMap_unit_right]
  dsimp [Autonomous.appIso, Autonomous.listObj]
  simp
  monoidal

omit [BraidedCategory D] [Preadditive D] in
/-- A slab of a pair, in the form in which a pair acts on a row. -/
theorem couponSlab_pair (l r : List (D × Bool)) {x y x' y' : D × Bool}
    (g : signedObj x ⊗ signedObj y ⟶ signedObj x' ⊗ signedObj y') :
    couponSlab l [x, y] [x', y'] r g = listWhiskerLeft signedObj l (a := x :: y :: r)
      (b := x' :: y' :: r) ((α_ (signedObj x) (signedObj y) _).inv ≫ g ▷ listObj signedObj r ≫
        (α_ (signedObj x') (signedObj y') _).hom) := by
  refine congrArg (listWhiskerLeft signedObj l) ?_
  dsimp [tensorListIso, tensorListCons, Autonomous.appIso, List.map, Autonomous.listObj,
    RibbonGraphB.tensorList]
  simp

end DefectTQFT.SurgeryHQFT

namespace RibbonGraphB.Diagram

open DefectTQFT DefectTQFT.SurgeryHQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {hθ : TensorCat.IsRibbon θ} {A B : Boundary C} {D : Diagram A B} {S : Finset (ℝ × ℝ)}
  {L : Set ℝ} {P₀ P₁ P₂ P₃ P₄ : D.Row} {Lc Rc : List (C × Bool)} {a d : C × Bool} {V W : C}
  (e f : Bool)

/-- **A turned coupon**: a cup on the right, the coupon, a cap on the left. -/
theorem hasSlabValue_turnRight
    {t : signedObj a ⊗ signedObj (W, f) ⟶ signedObj (V, e) ⊗ signedObj d}
    {u₀ : P₀.word = (Lc ++ [(V, !e), a]) ++ ([] ++ Rc)}
    {v₁ : P₁.word = (Lc ++ [(V, !e), a]) ++ ([(W, f), (W, !f)] ++ Rc)}
    {u₁ : P₁.word = (Lc ++ [(V, !e)]) ++ ([a, (W, f)] ++ ([(W, !f)] ++ Rc))}
    {v₂ : P₂.word = (Lc ++ [(V, !e)]) ++ ([(V, e), d] ++ ([(W, !f)] ++ Rc))}
    {u₂ : P₂.word = Lc ++ ([(V, !e), (V, e)] ++ ([d, (W, !f)] ++ Rc))}
    {v₃ : P₃.word = Lc ++ ([] ++ ([d, (W, !f)] ++ Rc))}
    (hcup : HasSlabValue hθ D S L P₀ P₁ ((castIso signedObj u₀).hom ≫
      cupSlab θ (Lc ++ [(V, !e), a]) W f Rc ≫ (castIso signedObj v₁).inv))
    (hcoupon : HasSlabValue hθ D S L P₁ P₂ ((castIso signedObj u₁).hom ≫
      couponSlab (Lc ++ [(V, !e)]) [a, (W, f)] [(V, e), d] ([(W, !f)] ++ Rc) t ≫
        (castIso signedObj v₂).inv))
    (hcap : HasSlabValue hθ D S L P₂ P₃ ((castIso signedObj u₂).hom ≫
      capSlab θ Lc V e ([d, (W, !f)] ++ Rc) ≫ (castIso signedObj v₃).inv))
    (hL : L ⊆ Ioo 0 1) (h₀ : P₀.height ∈ insert 0 L) (h₁ : P₁.height ∈ L) (h₂ : P₂.height ∈ L)
    (h₃ : P₃.height ∈ insert 1 L) (h₀₁ : P₀.height < P₁.height) (h₁₂ : P₁.height < P₂.height)
    (h₂₃ : P₂.height < P₃.height) (p : P₀.word = Lc ++ ([(V, !e), a] ++ Rc))
    (q : P₃.word = Lc ++ ([d, (W, !f)] ++ Rc)) :
    HasSlabValue hθ D S L P₀ P₃ ((castIso signedObj p).hom ≫
      couponSlab Lc [(V, !e), a] [d, (W, !f)] Rc
        (BookPicture.turnRight t (cupPair θ W f) (capPair θ V e)) ≫
      (castIso signedObj q).inv) := by
  have h := (hcup.trans hcoupon h₁ h₀ (Or.inr h₂) hL h₀₁ h₁₂).trans hcap h₂ h₀ h₃ hL
    (h₀₁.trans h₁₂) h₂₃
  convert h using 1
  have e₀ : cupSlab θ (Lc ++ [(V, !e), a]) W f Rc = _ :=
    spanMap_nest (Lc := Lc) (l := [(V, !e), a]) (a := []) (b := [(W, f), (W, !f)]) (Rc := Rc)
      (r := []) (U := [(V, !e), a])
      (V := [(V, !e), a, (W, f), (W, !f)]) _ _ rfl rfl rfl rfl
  have e₁ : couponSlab (Lc ++ [(V, !e)]) [a, (W, f)] [(V, e), d] ([(W, !f)] ++ Rc) t = _ :=
    spanMap_nest (Lc := Lc) (l := [(V, !e)]) (a := [a, (W, f)]) (b := [(V, e), d]) (Rc := Rc)
      (r := [(W, !f)]) (U := [(V, !e), a, (W, f), (W, !f)])
      (V := [(V, !e), (V, e), d, (W, !f)]) _ _ rfl rfl rfl rfl
  have e₂ : capSlab θ Lc V e ([d, (W, !f)] ++ Rc) = _ :=
    spanMap_nest (Lc := Lc) (l := []) (a := [(V, !e), (V, e)]) (b := []) (Rc := Rc)
      (r := [d, (W, !f)]) (U := [(V, !e), (V, e), d, (W, !f)])
      (V := [d, (W, !f)]) _ _ (List.append_nil Lc).symm rfl rfl rfl
  rw [e₀, e₁, e₂]
  simp only [castIso_inv, Category.assoc, castIso_hom_trans_assoc, castIso_hom_trans,
    castIso_refl, Iso.refl_hom, Category.id_comp, Category.comp_id]
  change (castIso signedObj p).hom ≫ spanMap signedObj Lc _ _ Rc _ ≫ _ = _
  erw [← turnRight_local θ V W e f a d t, ← spanMap_comp, ← spanMap_comp]
  simp only [Category.assoc]
  rfl

/-- **A turned coupon**: a cup on the left, the coupon, a cap on the right. -/
theorem hasSlabValue_turnLeft
    {t : signedObj (V, !f) ⊗ signedObj a ⟶ signedObj d ⊗ signedObj (W, !e)}
    {u₀ : P₀.word = Lc ++ ([] ++ ([a, (W, e)] ++ Rc))}
    {v₁ : P₁.word = Lc ++ ([(V, f), (V, !f)] ++ ([a, (W, e)] ++ Rc))}
    {u₁ : P₁.word = (Lc ++ [(V, f)]) ++ ([(V, !f), a] ++ ([(W, e)] ++ Rc))}
    {v₂ : P₂.word = (Lc ++ [(V, f)]) ++ ([d, (W, !e)] ++ ([(W, e)] ++ Rc))}
    {u₂ : P₂.word = (Lc ++ [(V, f), d]) ++ ([(W, !e), (W, e)] ++ Rc)}
    {v₃ : P₃.word = (Lc ++ [(V, f), d]) ++ ([] ++ Rc)}
    (hcup : HasSlabValue hθ D S L P₀ P₁ ((castIso signedObj u₀).hom ≫
      cupSlab θ Lc V f ([a, (W, e)] ++ Rc) ≫ (castIso signedObj v₁).inv))
    (hcoupon : HasSlabValue hθ D S L P₁ P₂ ((castIso signedObj u₁).hom ≫
      couponSlab (Lc ++ [(V, f)]) [(V, !f), a] [d, (W, !e)] ([(W, e)] ++ Rc) t ≫
        (castIso signedObj v₂).inv))
    (hcap : HasSlabValue hθ D S L P₂ P₃ ((castIso signedObj u₂).hom ≫
      capSlab θ (Lc ++ [(V, f), d]) W e Rc ≫ (castIso signedObj v₃).inv))
    (hL : L ⊆ Ioo 0 1) (h₀ : P₀.height ∈ insert 0 L) (h₁ : P₁.height ∈ L) (h₂ : P₂.height ∈ L)
    (h₃ : P₃.height ∈ insert 1 L) (h₀₁ : P₀.height < P₁.height) (h₁₂ : P₁.height < P₂.height)
    (h₂₃ : P₂.height < P₃.height) (p : P₀.word = Lc ++ ([a, (W, e)] ++ Rc))
    (q : P₃.word = Lc ++ ([(V, f), d] ++ Rc)) :
    HasSlabValue hθ D S L P₀ P₃ ((castIso signedObj p).hom ≫
      couponSlab Lc [a, (W, e)] [(V, f), d] Rc
        (BookPicture.turnLeft t (cupPair θ V f) (capPair θ W e)) ≫
      (castIso signedObj q).inv) := by
  have h := (hcup.trans hcoupon h₁ h₀ (Or.inr h₂) hL h₀₁ h₁₂).trans hcap h₂ h₀ h₃ hL
    (h₀₁.trans h₁₂) h₂₃
  convert h using 1
  have e₀ : cupSlab θ Lc V f ([a, (W, e)] ++ Rc) = _ :=
    spanMap_nest (Lc := Lc) (l := []) (a := []) (b := [(V, f), (V, !f)]) (Rc := Rc)
      (r := [a, (W, e)]) (U := [a, (W, e)]) (V := [(V, f), (V, !f), a, (W, e)]) _ _
      (List.append_nil Lc).symm rfl rfl rfl
  have e₁ : couponSlab (Lc ++ [(V, f)]) [(V, !f), a] [d, (W, !e)] ([(W, e)] ++ Rc) t = _ :=
    spanMap_nest (Lc := Lc) (l := [(V, f)]) (a := [(V, !f), a]) (b := [d, (W, !e)]) (Rc := Rc)
      (r := [(W, e)]) (U := [(V, f), (V, !f), a, (W, e)]) (V := [(V, f), d, (W, !e), (W, e)])
      _ _ rfl rfl rfl rfl
  have e₂ : capSlab θ (Lc ++ [(V, f), d]) W e Rc = _ :=
    spanMap_nest (Lc := Lc) (l := [(V, f), d]) (a := [(W, !e), (W, e)]) (b := []) (Rc := Rc)
      (r := []) (U := [(V, f), d, (W, !e), (W, e)]) (V := [(V, f), d]) _ _ rfl rfl rfl rfl
  rw [e₀, e₁, e₂]
  simp only [castIso_inv, Category.assoc, castIso_hom_trans_assoc, castIso_hom_trans,
    castIso_refl, Iso.refl_hom, Category.id_comp, Category.comp_id]
  change (castIso signedObj p).hom ≫ spanMap signedObj Lc _ _ Rc _ ≫ _ = _
  erw [← turnLeft_local θ V W e f a d t, ← spanMap_comp, ← spanMap_comp]
  simp only [Category.assoc]
  rfl

/-- **A saddle**: a cup on the right, a crossing, the coupon, a cap. -/
theorem hasSlabValue_saddle {x : Bool}
    {t : signedObj a ⊗ signedObj (W, f) ⟶ signedObj d ⊗ signedObj (V, !e)}
    {u₀ : P₀.word = (Lc ++ [a, (V, e)]) ++ ([] ++ Rc)}
    {v₁ : P₁.word = (Lc ++ [a, (V, e)]) ++ ([(W, f), (W, !f)] ++ Rc)}
    {u₁ : P₁.word = (Lc ++ [a]) ++ (V, e) :: (W, f) :: ([(W, !f)] ++ Rc)}
    {v₂ : P₂.word = (Lc ++ [a]) ++ (W, f) :: (V, e) :: ([(W, !f)] ++ Rc)}
    {u₂ : P₂.word = Lc ++ ([a, (W, f)] ++ ([(V, e), (W, !f)] ++ Rc))}
    {v₃ : P₃.word = Lc ++ ([d, (V, !e)] ++ ([(V, e), (W, !f)] ++ Rc))}
    {u₃ : P₃.word = (Lc ++ [d]) ++ ([(V, !e), (V, e)] ++ ([(W, !f)] ++ Rc))}
    {v₄ : P₄.word = (Lc ++ [d]) ++ ([] ++ ([(W, !f)] ++ Rc))}
    (hcup : HasSlabValue hθ D S L P₀ P₁ ((castIso signedObj u₀).hom ≫
      cupSlab θ (Lc ++ [a, (V, e)]) W f Rc ≫ (castIso signedObj v₁).inv))
    (hcross : HasSlabValue hθ D S L P₁ P₂ ((castIso signedObj u₁).hom ≫
      crossSlab (Lc ++ [a]) x (V, e) (W, f) ([(W, !f)] ++ Rc) ≫ (castIso signedObj v₂).inv))
    (hcoupon : HasSlabValue hθ D S L P₂ P₃ ((castIso signedObj u₂).hom ≫
      couponSlab Lc [a, (W, f)] [d, (V, !e)] ([(V, e), (W, !f)] ++ Rc) t ≫
        (castIso signedObj v₃).inv))
    (hcap : HasSlabValue hθ D S L P₃ P₄ ((castIso signedObj u₃).hom ≫
      capSlab θ (Lc ++ [d]) V e ([(W, !f)] ++ Rc) ≫ (castIso signedObj v₄).inv))
    (hL : L ⊆ Ioo 0 1) (h₀ : P₀.height ∈ insert 0 L) (h₁ : P₁.height ∈ L) (h₂ : P₂.height ∈ L)
    (h₃ : P₃.height ∈ L) (h₄ : P₄.height ∈ insert 1 L) (h₀₁ : P₀.height < P₁.height)
    (h₁₂ : P₁.height < P₂.height) (h₂₃ : P₂.height < P₃.height) (h₃₄ : P₃.height < P₄.height)
    (p : P₀.word = Lc ++ ([a, (V, e)] ++ Rc)) (q : P₄.word = Lc ++ ([d, (W, !f)] ++ Rc)) :
    HasSlabValue hθ D S L P₀ P₄ ((castIso signedObj p).hom ≫
      couponSlab Lc [a, (V, e)] [d, (W, !f)] Rc
        (BookPicture.saddle t (crossMap x (signedObj (V, e)) (signedObj (W, f))) (cupPair θ W f)
          (capPair θ V e)) ≫
      (castIso signedObj q).inv) := by
  have h := ((hcup.trans hcross h₁ h₀ (Or.inr h₂) hL h₀₁ h₁₂).trans hcoupon h₂ h₀ (Or.inr h₃) hL
    (h₀₁.trans h₁₂) h₂₃).trans hcap h₃ h₀ h₄ hL ((h₀₁.trans h₁₂).trans h₂₃) h₃₄
  convert h using 1
  have e₀ : cupSlab θ (Lc ++ [a, (V, e)]) W f Rc = _ :=
    spanMap_nest (Lc := Lc) (l := [a, (V, e)]) (a := []) (b := [(W, f), (W, !f)]) (Rc := Rc)
      (r := []) (U := [a, (V, e)]) (V := [a, (V, e), (W, f), (W, !f)]) _ _ rfl rfl rfl rfl
  have e₁ : crossSlab (Lc ++ [a]) x (V, e) (W, f) ([(W, !f)] ++ Rc) = _ :=
    (crossSlab_eq_spanMap (Lc ++ [a]) x (V, e) (W, f) ([(W, !f)] ++ Rc)).trans
      (spanMap_nest (Lc := Lc) (l := [a]) (a := [(V, e), (W, f)]) (b := [(W, f), (V, e)])
        (Rc := Rc) (r := [(W, !f)]) (U := [a, (V, e), (W, f), (W, !f)])
        (V := [a, (W, f), (V, e), (W, !f)]) _ _ rfl rfl rfl rfl)
  have e₂ : couponSlab Lc [a, (W, f)] [d, (V, !e)] ([(V, e), (W, !f)] ++ Rc) t = _ :=
    spanMap_nest (Lc := Lc) (l := []) (a := [a, (W, f)]) (b := [d, (V, !e)]) (Rc := Rc)
      (r := [(V, e), (W, !f)]) (U := [a, (W, f), (V, e), (W, !f)])
      (V := [d, (V, !e), (V, e), (W, !f)]) _ _ (List.append_nil Lc).symm rfl rfl rfl
  have e₃ : capSlab θ (Lc ++ [d]) V e ([(W, !f)] ++ Rc) = _ :=
    spanMap_nest (Lc := Lc) (l := [d]) (a := [(V, !e), (V, e)]) (b := []) (Rc := Rc)
      (r := [(W, !f)]) (U := [d, (V, !e), (V, e), (W, !f)]) (V := [d, (W, !f)]) _ _
      rfl rfl rfl rfl
  rw [e₀, e₁, e₂, e₃]
  simp only [castIso_inv, Category.assoc, castIso_hom_trans_assoc, castIso_hom_trans,
    castIso_refl, Iso.refl_hom, Category.id_comp, Category.comp_id]
  change (castIso signedObj p).hom ≫ spanMap signedObj Lc _ _ Rc _ ≫ _ = _
  erw [← saddle_local θ V W e f a d t, crossSlab_eq_spanMap, ← spanMap_comp, ← spanMap_comp,
    ← spanMap_comp]
  simp only [Category.assoc]
  rfl

/-- **A saddle turned half round**: a cup on the left, a crossing, the coupon, a cap. -/
theorem hasSlabValue_saddleTurned {x : Bool}
    {t : signedObj (V, !f) ⊗ signedObj a ⟶ signedObj (W, e) ⊗ signedObj d}
    {u₀ : P₀.word = Lc ++ ([] ++ ([(W, !e), a] ++ Rc))}
    {v₁ : P₁.word = Lc ++ ([(V, f), (V, !f)] ++ ([(W, !e), a] ++ Rc))}
    {u₁ : P₁.word = (Lc ++ [(V, f)]) ++ (V, !f) :: (W, !e) :: ([a] ++ Rc)}
    {v₂ : P₂.word = (Lc ++ [(V, f)]) ++ (W, !e) :: (V, !f) :: ([a] ++ Rc)}
    {u₂ : P₂.word = (Lc ++ [(V, f), (W, !e)]) ++ ([(V, !f), a] ++ Rc)}
    {v₃ : P₃.word = (Lc ++ [(V, f), (W, !e)]) ++ ([(W, e), d] ++ Rc)}
    {u₃ : P₃.word = (Lc ++ [(V, f)]) ++ ([(W, !e), (W, e)] ++ ([d] ++ Rc))}
    {v₄ : P₄.word = (Lc ++ [(V, f)]) ++ ([] ++ ([d] ++ Rc))}
    (hcup : HasSlabValue hθ D S L P₀ P₁ ((castIso signedObj u₀).hom ≫
      cupSlab θ Lc V f ([(W, !e), a] ++ Rc) ≫ (castIso signedObj v₁).inv))
    (hcross : HasSlabValue hθ D S L P₁ P₂ ((castIso signedObj u₁).hom ≫
      crossSlab (Lc ++ [(V, f)]) x (V, !f) (W, !e) ([a] ++ Rc) ≫ (castIso signedObj v₂).inv))
    (hcoupon : HasSlabValue hθ D S L P₂ P₃ ((castIso signedObj u₂).hom ≫
      couponSlab (Lc ++ [(V, f), (W, !e)]) [(V, !f), a] [(W, e), d] Rc t ≫
        (castIso signedObj v₃).inv))
    (hcap : HasSlabValue hθ D S L P₃ P₄ ((castIso signedObj u₃).hom ≫
      capSlab θ (Lc ++ [(V, f)]) W e ([d] ++ Rc) ≫ (castIso signedObj v₄).inv))
    (hL : L ⊆ Ioo 0 1) (h₀ : P₀.height ∈ insert 0 L) (h₁ : P₁.height ∈ L) (h₂ : P₂.height ∈ L)
    (h₃ : P₃.height ∈ L) (h₄ : P₄.height ∈ insert 1 L) (h₀₁ : P₀.height < P₁.height)
    (h₁₂ : P₁.height < P₂.height) (h₂₃ : P₂.height < P₃.height) (h₃₄ : P₃.height < P₄.height)
    (p : P₀.word = Lc ++ ([(W, !e), a] ++ Rc)) (q : P₄.word = Lc ++ ([(V, f), d] ++ Rc)) :
    HasSlabValue hθ D S L P₀ P₄ ((castIso signedObj p).hom ≫
      couponSlab Lc [(W, !e), a] [(V, f), d] Rc
        (BookPicture.saddleTurned t (crossMap x (signedObj (V, !f)) (signedObj (W, !e)))
          (cupPair θ V f) (capPair θ W e)) ≫
      (castIso signedObj q).inv) := by
  have h := ((hcup.trans hcross h₁ h₀ (Or.inr h₂) hL h₀₁ h₁₂).trans hcoupon h₂ h₀ (Or.inr h₃) hL
    (h₀₁.trans h₁₂) h₂₃).trans hcap h₃ h₀ h₄ hL ((h₀₁.trans h₁₂).trans h₂₃) h₃₄
  convert h using 1
  have e₀ : cupSlab θ Lc V f ([(W, !e), a] ++ Rc) = _ :=
    spanMap_nest (Lc := Lc) (l := []) (a := []) (b := [(V, f), (V, !f)]) (Rc := Rc)
      (r := [(W, !e), a]) (U := [(W, !e), a]) (V := [(V, f), (V, !f), (W, !e), a]) _ _
      (List.append_nil Lc).symm rfl rfl rfl
  have e₁ : crossSlab (Lc ++ [(V, f)]) x (V, !f) (W, !e) ([a] ++ Rc) = _ :=
    (crossSlab_eq_spanMap (Lc ++ [(V, f)]) x (V, !f) (W, !e) ([a] ++ Rc)).trans
      (spanMap_nest (Lc := Lc) (l := [(V, f)]) (a := [(V, !f), (W, !e)])
        (b := [(W, !e), (V, !f)]) (Rc := Rc) (r := [a]) (U := [(V, f), (V, !f), (W, !e), a])
        (V := [(V, f), (W, !e), (V, !f), a]) _ _ rfl rfl rfl rfl)
  have e₂ : couponSlab (Lc ++ [(V, f), (W, !e)]) [(V, !f), a] [(W, e), d] Rc t = _ :=
    spanMap_nest (Lc := Lc) (l := [(V, f), (W, !e)]) (a := [(V, !f), a]) (b := [(W, e), d])
      (Rc := Rc) (r := []) (U := [(V, f), (W, !e), (V, !f), a])
      (V := [(V, f), (W, !e), (W, e), d]) _ _ rfl rfl rfl rfl
  have e₃ : capSlab θ (Lc ++ [(V, f)]) W e ([d] ++ Rc) = _ :=
    spanMap_nest (Lc := Lc) (l := [(V, f)]) (a := [(W, !e), (W, e)]) (b := []) (Rc := Rc)
      (r := [d]) (U := [(V, f), (W, !e), (W, e), d]) (V := [(V, f), d]) _ _ rfl rfl rfl rfl
  rw [e₀, e₁, e₂, e₃]
  simp only [castIso_inv, Category.assoc, castIso_hom_trans_assoc, castIso_hom_trans,
    castIso_refl, Iso.refl_hom, Category.id_comp, Category.comp_id]
  change (castIso signedObj p).hom ≫ spanMap signedObj Lc _ _ Rc _ ≫ _ = _
  erw [← saddleTurned_local θ V W e f a d t, crossSlab_eq_spanMap, ← spanMap_comp,
    ← spanMap_comp, ← spanMap_comp]
  simp only [Category.assoc]
  rfl

end RibbonGraphB.Diagram

end
