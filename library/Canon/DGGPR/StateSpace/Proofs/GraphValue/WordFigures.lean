import Canon.Bridge.Proofs.CGP.Picture.Slices
import Canon.Lemmas.DGGPR.Bichrome.PlatFigure
import Canon.Lyubashenko.Proofs.Bichrome.CutDrawing

/-!
# Words with other colours

The colours of a word of slices may be filled in in two ways, so that the second way is the first
one followed by a map of colours. Then the drawings of the two expressions differ by this map.

## Main results

* `Supplements.figure_rowsExpression`: the drawings of the expressions.
* `Supplements.figure_cutExpression`: those of cut graphs.
-/

open CategoryTheory MonoidalCategory RibbonGraphB DGGPR
open Canon Canon.SlicedTangle Lyubashenko Lyubashenko.Bichrome
open RibbonDiagramB.OtherBridge RibbonSkein.OtherBridge

universe w₂ w₁ v' u' v u

noncomputable section

namespace Supplements

section Rows

variable {K : Type u'} {C : Type u} {φ : K → C}

/-- Nested rows with other colours. -/
theorem mapRow_nest : ∀ s : List (TangleEnd K),
    mapRow φ (nest s) = nest (s.map (Prod.map φ _root_.id))
  | [] => rfl
  | _ :: s => congrArg _ (mapRow_nest s)

theorem mapRow_nest_map {κ : Type w₁} {σ : κ → K} (s : List (TangleEnd κ)) :
    mapRow φ (nest (s.map (Prod.map σ _root_.id))) =
      nest (s.map (Prod.map (φ ∘ σ) _root_.id)) := by
  rw [mapRow_nest, List.map_map]
  rfl

end Rows

section Slices

variable {K : Type u'} [Category.{v'} K] [MonoidalCategory K] [RightRigidCategory K] {C : Type u}
  [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {φ : K → C}
  {ψ : Arrow K → Arrow C}

variable (φ ψ) in
/-- The slice `y` is the slice `x` with other colours. -/
structure IsRecoloured (y : Slice C (BracketedColour C)) (x : Slice K (BracketedColour K)) :
    Prop where
  left : y.left = x.left.map (Prod.map φ _root_.id)
  right : y.right = x.right.map (Prod.map φ _root_.id)
  source : genSource y.gen = mapRow φ (genSource x.gen)
  target : genTarget y.gen = mapRow φ (genTarget x.gen)
  figure : (genExpression y.gen).figure = recolour φ ψ (genExpression x.gen).figure

namespace IsRecoloured

variable {y : Slice C (BracketedColour C)} {x : Slice K (BracketedColour K)}
  (h : IsRecoloured φ ψ y x)

include h

theorem src : y.src = x.src.map (Prod.map φ _root_.id) := by
  rw [Slice.src, Slice.src, ← ends_genSource, ← ends_genSource, h.left, h.right, h.source,
    ends_mapRow, List.map_append, List.map_append]
  rfl

theorem tgt : y.tgt = x.tgt.map (Prod.map φ _root_.id) := by
  rw [Slice.tgt, Slice.tgt, ← ends_genTarget, ← ends_genTarget, h.left, h.right, h.target,
    ends_mapRow, List.map_append, List.map_append]
  rfl

theorem figure_rowsSliceExpression :
    (rowsSliceExpression y).figure = recolour φ ψ (rowsSliceExpression x).figure := by
  have hl : nest y.left = mapRow φ (nest x.left) := h.left ▸ (mapRow_nest _).symm
  have hr : nest y.right = mapRow φ (nest x.right) := h.right ▸ (mapRow_nest _).symm
  have hid : ∀ {X : FreeMonoidalCategory (C × Bool)} {X' : FreeMonoidalCategory (K × Bool)},
      X = mapRow φ X' → (RibbonDiagramB.id X).figure =
        recolour φ ψ (RibbonDiagramB.id X').figure := by
    rintro _ X' rfl
    exact recolour_id φ ψ X'
  refine recolour_comp (recolour_struct_of_eq ?_ ?_ _ _) (recolour_comp (recolour_tensor (hid hl)
    (recolour_tensor h.figure (hid hr))) (recolour_struct_of_eq ?_ ?_ _ _))
  · rw [h.src, mapRow_nest]
  · exact congrArg₂ (fun L R : FreeMonoidalCategory (C × Bool) => L.tensor R) hl
      (congrArg₂ (fun L R : FreeMonoidalCategory (C × Bool) => L.tensor R) h.source hr)
  · exact congrArg₂ (fun L R : FreeMonoidalCategory (C × Bool) => L.tensor R) hl
      (congrArg₂ (fun L R : FreeMonoidalCategory (C × Bool) => L.tensor R) h.target hr)
  · rw [h.tgt, mapRow_nest]

end IsRecoloured

/-- **A word with other colours** is drawn with these colours. -/
theorem figure_rowsExpression {w' : List (Slice C (BracketedColour C))}
    {w : List (Slice K (BracketedColour K))} (h : List.Forall₂ (IsRecoloured φ ψ) w' w) :
    ∀ {s t : List (TangleEnd K)} {s' t' : List (TangleEnd C)} (hw : IsPath s w t)
      (hw' : IsPath s' w' t') (_ : s' = s.map (Prod.map φ _root_.id))
      (_ : t' = t.map (Prod.map φ _root_.id)),
      (rowsExpression w' hw').figure = recolour φ ψ (rowsExpression w hw).figure := by
  induction h with
  | nil =>
    rintro s t _ _ hw hw' rfl rfl
    exact recolour_struct_of_eq (mapRow_nest s).symm (mapRow_nest t).symm _ _
  | cons hx _ ih =>
    rintro s t _ _ hw hw' rfl rfl
    refine recolour_comp (recolour_struct_of_eq (mapRow_nest s).symm ?_ _ _) (recolour_comp
      hx.figure_rowsSliceExpression (ih hw.2 hw'.2 hx.tgt rfl))
    rw [hx.src, mapRow_nest]

/-- **A cut graph with other colours.** -/
theorem figure_cutExpression {n : ℕ} {X' : Fin n → K} {V' : K} {X : Fin n → C} {V : C}
    (hX : ∀ j, X j = φ (X' j)) (hV : V = φ V')
    {W' : SlicedTangle K (BracketedColour K) (redPairs (List.ofFn X') ++ [(V', true)]) [(V', true)]}
    {W : SlicedTangle C (BracketedColour C) (redPairs (List.ofFn X) ++ [(V, true)]) [(V, true)]}
    (h : List.Forall₂ (IsRecoloured φ ψ) W.slices W'.slices) :
    (cutExpression W).figure = recolour φ ψ (cutExpression W').figure := by
  obtain rfl : X = fun j => φ (X' j) := funext hX
  subst hV
  have hs : redPairs (List.ofFn fun j => φ (X' j)) ++ [(φ V', true)] =
      (redPairs (List.ofFn X') ++ [(V', true)]).map (Prod.map φ _root_.id) := by
    rw [List.map_append, map_redPairs, List.map_ofFn]
    rfl
  refine recolour_comp (recolour_struct_of_eq (mapRow_bottomRow n X' V').symm ?_ _ _)
    (recolour_comp (figure_rowsExpression h W'.isPath W.isPath hs rfl)
      (recolour_struct_of_eq ?_ ?_ _ _))
  · rw [mapRow_nest, hs]
  · exact (mapRow_nest [(V', true)]).symm
  · rfl

end Slices

section Filled

variable {K : Type u'} [Category.{v'} K] [MonoidalCategory K] [RightRigidCategory K]
  [BraidedCategory K] [Canon.RibbonCategory K] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [BraidedCategory C] [Canon.RibbonCategory C] {φ : K → C}
  {ψ : Arrow K → Arrow C} {κ : Type w₁} {Q : List (TangleEnd κ) → List (TangleEnd κ) → Type w₂}
  {σ : κ → K} {g : ∀ {s t : List (TangleEnd κ)}, Q s t →
    CouponColour K (s.map (Prod.map σ _root_.id)) (t.map (Prod.map σ _root_.id))}

/-- A coupon with nested rows in other colours. -/
theorem figure_coupon_bracketBox {g' : ∀ {s t : List (TangleEnd κ)}, Q s t →
      CouponColour C (s.map (Prod.map (φ ∘ σ) _root_.id)) (t.map (Prod.map (φ ∘ σ) _root_.id))}
    {s t : List (TangleEnd κ)} {f : Q s t}
    (h : labelArrow (⟨_, _, g' f⟩ : CouponLabel C (CouponColour C)) =
      ψ (labelArrow (⟨_, _, g f⟩ : CouponLabel K (CouponColour K)))) :
    (genExpression (.coupon (bracketBox (g' f)))).figure =
      recolour φ ψ (genExpression (.coupon (bracketBox (g f)))).figure := by
  have key : ∀ {X Y : FreeMonoidalCategory (C × Bool)} {X' Y' : FreeMonoidalCategory (K × Bool)}
      (_ : X = mapRow φ X') (_ : Y = mapRow φ Y') (a : RibbonDiagramB.obj X ⟶ RibbonDiagramB.obj Y)
      (a' : RibbonDiagramB.obj X' ⟶ RibbonDiagramB.obj Y')
      (_ : Arrow.mk ((RibbonDiagramB.rowIso X).hom ≫ a ≫ (RibbonDiagramB.rowIso Y).inv) =
        ψ (Arrow.mk ((RibbonDiagramB.rowIso X').hom ≫ a' ≫ (RibbonDiagramB.rowIso Y').inv))),
      (RibbonDiagramB.coupon X Y a).figure =
        recolour φ ψ (RibbonDiagramB.coupon X' Y' a').figure := by
    rintro _ _ X' Y' rfl rfl a a' h
    exact recolour_coupon φ ψ h
  exact key (mapRow_nest_map s).symm (mapRow_nest_map t).symm _ _
    ((labelArrow_nest (g' f)).symm.trans (h.trans (congrArg ψ (labelArrow_nest (g f)))))

/-- **A word with its colours filled in in two ways**, the second one by a map of colours after the
first one. -/
theorem isRecoloured_mapColours {σ' : κ → C} (hσ : ∀ c, σ' c = φ (σ c))
    {g' : ∀ {s t : List (TangleEnd κ)}, Q s t →
      CouponColour C (s.map (Prod.map σ' _root_.id)) (t.map (Prod.map σ' _root_.id))}
    (h : ∀ {s t : List (TangleEnd κ)} (f : Q s t),
      labelArrow (⟨_, _, g' f⟩ : CouponLabel C (CouponColour C)) =
        ψ (labelArrow (⟨_, _, g f⟩ : CouponLabel K (CouponColour K)))) (x : Slice κ Q) :
    IsRecoloured φ ψ
      ((x.mapColours σ' g').mapColours _root_.id (fun {_ _} f => bracketBox f))
      ((x.mapColours σ g).mapColours _root_.id (fun {_ _} f => bracketBox f)) := by
  obtain rfl : σ' = φ ∘ σ := funext hσ
  obtain ⟨l, c, r⟩ := x
  have hl : ∀ l : List (TangleEnd κ),
      (l.map (Prod.map (φ ∘ σ) _root_.id)).map (Prod.map _root_.id _root_.id) =
        ((l.map (Prod.map σ _root_.id)).map (Prod.map _root_.id _root_.id)).map
          (Prod.map φ _root_.id) := fun l => by
    simp only [List.map_map]
    rfl
  rcases c with ⟨a, b, _ | _⟩ | ⟨a, _ | _⟩ | ⟨a, _ | _⟩ | f
  · exact ⟨hl l, hl r, rfl, rfl, recolour_crossingInv φ ψ (.of (σ b.1, b.2)) (.of (σ a.1, a.2))⟩
  · exact ⟨hl l, hl r, rfl, rfl, recolour_crossing φ ψ (.of (σ a.1, a.2)) (.of (σ b.1, b.2))⟩
  · exact ⟨hl l, hl r, rfl, rfl, recolour_comp (recolour_cup φ ψ (σ a)) (recolour_comp
      (recolour_crossing φ ψ (.of (σ a, true)) (.of (σ a, false))) (recolour_tensor
        (recolour_id φ ψ (.of (σ a, false))) (recolour_twist φ ψ (.of (σ a, true)))))⟩
  · exact ⟨hl l, hl r, rfl, rfl, recolour_cup φ ψ (σ a)⟩
  · exact ⟨hl l, hl r, rfl, rfl, recolour_cap φ ψ (σ a)⟩
  · exact ⟨hl l, hl r, rfl, rfl, recolour_comp (recolour_tensor (recolour_twist φ ψ
      (.of (σ a, true))) (recolour_id φ ψ (.of (σ a, false)))) (recolour_comp
        (recolour_crossing φ ψ (.of (σ a, true)) (.of (σ a, false))) (recolour_cap φ ψ (σ a)))⟩
  · exact ⟨hl l, hl r, (mapRow_nest_map _).symm, (mapRow_nest_map _).symm,
      figure_coupon_bracketBox (h f)⟩

end Filled

end Supplements

end
