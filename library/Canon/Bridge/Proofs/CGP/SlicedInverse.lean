import Canon.Bridge.Proofs.CGP.SlicedIsotopy
import Canon.Other.Proofs.Lemmas.Knot.Tangle.DiagramGenerators

/-!
# Expressions of sliced diagrams

A word of slices is read as an expression in elementary graphs on right nested rows: each slice is
its elementary tangle between parallel strands.  The class of the expression is that of the word.

## Main definitions and results

* `RibbonDiagramB.OtherBridge.nest`: the right nested row of a line of ends.
* `RibbonDiagramB.OtherBridge.wordExpression`: the expression of a word of slices.
* `RibbonDiagramB.OtherBridge.sliced_wordExpression`: its class.
-/

universe v u

open CategoryTheory MonoidalCategory

noncomputable section

namespace RibbonDiagramB.OtherBridge

open Canon Canon.SlicedTangle Canon.SlicedTangle.DiagramCategory
open Canon.RenormalizedInvariant (couponColour)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The right nested row of a line of ends, ended by the empty row. -/
def nest : List (TangleEnd C) → FreeMonoidalCategory (C × Bool)
  | [] => .unit
  | a :: s => (FreeMonoidalCategory.of a).tensor (nest s)

/-- The line of a nested row is the line itself. -/
theorem line_nest : ∀ s : List (TangleEnd C), line (nest s) = ⟨s⟩
  | [] => rfl
  | a :: s => congrArg (point a ⊗ ·) (line_nest s)

/-- The rebracketing of a nested concatenation. -/
def nestAppend : ∀ l m : List (TangleEnd C), nest (l ++ m) ≅ (nest l).tensor (nest m)
  | [], m => (λ_ (nest m)).symm
  | a :: l, m => whiskerLeftIso (FreeMonoidalCategory.of a) (nestAppend l m) ≪≫
      (α_ (FreeMonoidalCategory.of a) (nest l) (nest m)).symm

/-- The nested row of a single end. -/
def nestSingle (a : TangleEnd C) : nest [a] ≅ FreeMonoidalCategory.of a :=
  ρ_ (FreeMonoidalCategory.of a)

/-- The nested row of two ends. -/
def nestPair (a b : TangleEnd C) :
    nest [a, b] ≅ (FreeMonoidalCategory.of a).tensor (FreeMonoidalCategory.of b) :=
  whiskerLeftIso (FreeMonoidalCategory.of a) (nestSingle b)

variable [BraidedCategory C] [RibbonCategory C]

/-- The expression of an elementary tangle. -/
def generatorExpression : ∀ g : Generator C (CouponColour C),
    RibbonDiagramB C (nest g.src) (nest g.tgt)
  | .crossing a b true => (RibbonDiagramB.struct (nestPair a b).hom).comp
      ((RibbonDiagramB.crossing (.of a) (.of b)).comp (RibbonDiagramB.struct (nestPair b a).inv))
  | .crossing a b false => (RibbonDiagramB.struct (nestPair a b).hom).comp
      ((RibbonDiagramB.crossingInv (.of b) (.of a)).comp (RibbonDiagramB.struct (nestPair b a).inv))
  | .cup (V, true) => (RibbonDiagramB.struct (𝟙 FreeMonoidalCategory.unit)).comp
      ((RibbonDiagramB.cup V).comp (RibbonDiagramB.struct (nestPair (V, true) (V, false)).inv))
  | .cup (V, false) => (RibbonDiagramB.struct (𝟙 FreeMonoidalCategory.unit)).comp
      (((RibbonDiagramB.cup V).comp ((RibbonDiagramB.crossing (.of (V, true)) (.of (V, false))).comp
        ((RibbonDiagramB.id (.of (V, false))).tensor (RibbonDiagramB.twist (.of (V, true)))))).comp
          (RibbonDiagramB.struct (nestPair (V, false) (V, true)).inv))
  | .cap (V, false) => (RibbonDiagramB.struct (nestPair (V, false) (V, true)).hom).comp
      ((RibbonDiagramB.cap V).comp (RibbonDiagramB.struct (𝟙 FreeMonoidalCategory.unit)))
  | .cap (V, true) => (RibbonDiagramB.struct (nestPair (V, true) (V, false)).hom).comp
      ((((RibbonDiagramB.twist (.of (V, true))).tensor (RibbonDiagramB.id (.of (V, false)))).comp
        ((RibbonDiagramB.crossing (.of (V, true)) (.of (V, false))).comp (RibbonDiagramB.cap V))).comp
          (RibbonDiagramB.struct (𝟙 FreeMonoidalCategory.unit)))
  | @Generator.coupon _ _ s t box => RibbonDiagramB.coupon (nest s) (nest t)
      ((lineIso (nest s)).inv ≫
        eqToHom (congrArg evalFunctor.obj (line_nest s)) ≫
          (box : endsObject (_root_.id : C → C) s ⟶ endsObject (_root_.id : C → C) t) ≫
        eqToHom (congrArg evalFunctor.obj (line_nest t)).symm ≫
          (lineIso (nest t)).hom)

/-- The expression of a slice: its elementary tangle between parallel strands. -/
def sliceExpression (x : Slice C (CouponColour C)) :
    RibbonDiagramB C (nest x.src) (nest x.tgt) :=
  (RibbonDiagramB.struct ((nestAppend x.left (x.gen.src ++ x.right)).hom ≫
      nest x.left ◁ (nestAppend x.gen.src x.right).hom)).comp
    (((RibbonDiagramB.id (nest x.left)).tensor
        ((generatorExpression x.gen).tensor (RibbonDiagramB.id (nest x.right)))).comp
      (RibbonDiagramB.struct (nest x.left ◁ (nestAppend x.gen.tgt x.right).inv ≫
        (nestAppend x.left (x.gen.tgt ++ x.right)).inv)))

/-- The expression of a word of slices. -/
def wordExpression : ∀ {s t : List (TangleEnd C)} (w : List (Slice C (CouponColour C))),
    IsPath s w t → RibbonDiagramB C (nest s) (nest t)
  | _, _, [], h => RibbonDiagramB.struct (eqToHom (congrArg nest h))
  | _, _, x :: w, h => (RibbonDiagramB.struct (eqToHom (congrArg nest h.1.symm))).comp
      ((sliceExpression x).comp (wordExpression w h.2))

/-- The class of a rebracketing is the equality of the lines. -/
theorem sliced_struct_eq {X Y : FreeMonoidalCategory (C × Bool)} (s : X ⟶ Y) :
    ∃ h, sliced (RibbonDiagramB.struct s) = eqToHom h :=
  exists_project_map_eq_eqToHom s

/-- The class of an expression between two rebracketings. -/
theorem sliced_conj {X X' Y' Y : FreeMonoidalCategory (C × Bool)} (s : X ⟶ X') (s' : Y' ⟶ Y)
    (E : RibbonDiagramB C X' Y') {A B : DiagramCategory C (CouponColour C)} (f : A ⟶ B)
    (p : line X = A) (q : line Y = B) (p' : line X' = A) (q' : line Y' = B)
    (e : sliced E = eqToHom p' ≫ f ≫ eqToHom q'.symm) :
    sliced ((RibbonDiagramB.struct s).comp (E.comp (RibbonDiagramB.struct s'))) =
      eqToHom p ≫ f ≫ eqToHom q.symm := by
  obtain ⟨h, hs⟩ := sliced_struct_eq s
  obtain ⟨h', hs'⟩ := sliced_struct_eq s'
  show sliced (RibbonDiagramB.struct s) ≫ sliced E ≫ sliced (RibbonDiagramB.struct s') = _
  rw [hs, hs', e]
  simp

/-- The class of the expression of an elementary tangle. -/
theorem sliced_generatorExpression : ∀ g : Generator C (CouponColour C),
    sliced (generatorExpression g) =
      eqToHom (line_nest g.src) ≫ generatorHom g ≫ eqToHom (line_nest g.tgt).symm
  | .crossing a b true => sliced_conj _ _ _ _ (line_nest [a, b]) (line_nest [b, a]) rfl rfl
      ((homMk_eq_of_slices rfl).trans ((Category.id_comp _).trans (Category.comp_id _)).symm)
  | .crossing a b false => sliced_conj _ _ _ _ (line_nest [a, b]) (line_nest [b, a]) rfl rfl
      ((homMk_eq_of_slices rfl).trans ((Category.id_comp _).trans (Category.comp_id _)).symm)
  | .cup (V, true) => sliced_conj _ _ _ _ (line_nest []) (line_nest [(V, true), (V, false)]) rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm
  | .cup (V, false) => sliced_conj _ _ _ _ (line_nest []) (line_nest [(V, false), (V, true)]) rfl rfl
      (Eq.trans (Eq.trans (congrArg (_ ≫ _ ≫ ·) (id_tensorHom _ _))
        (generatorHom_cup_down V).symm) ((Category.id_comp _).trans (Category.comp_id _)).symm)
  | .cap (V, false) => sliced_conj _ _ _ _ (line_nest [(V, false), (V, true)]) (line_nest []) rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm
  | .cap (V, true) => sliced_conj _ _ _ _ (line_nest [(V, true), (V, false)]) (line_nest []) rfl rfl
      (Eq.trans (Eq.trans (congrArg (· ≫ _ ≫ _) (tensorHom_id _ _))
        (generatorHom_cap_up V).symm) ((Category.id_comp _).trans (Category.comp_id _)).symm)
  | @Generator.coupon _ _ s t box => by
    refine (eqToHom_comp_coupon_comp_eqToHom (A := ⟨s⟩) (B := ⟨t⟩) (line_nest s)
      (line_nest t).symm box _ ?_).symm
    show (lineIso (nest s)).hom ≫ (_ ≫ _ ≫ _ ≫ _ ≫ _) ≫ (lineIso (nest t)).inv = _
    erw [Category.assoc, Iso.hom_inv_id_assoc, Category.assoc, Category.assoc, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
    rfl

omit [BraidedCategory C] [RibbonCategory C] in
/-- A morphism padded by identities, read through equalities of lines. -/
theorem pad_conj {A B L L' R R' A' B' : DiagramCategory C (CouponColour C)} (hA : A = A')
    (hB : B = B') (hL : L = L') (hR : R = R') {f : A ⟶ B} {g : A' ⟶ B'}
    (e : f = eqToHom hA ≫ g ≫ eqToHom hB.symm) :
    (𝟙 L ⊗ₘ (f ⊗ₘ 𝟙 R)) = eqToHom (by rw [hA, hL, hR]) ≫ L' ◁ (g ▷ R') ≫
      eqToHom (by rw [hB, hL, hR]) := by
  subst hA hB hL hR
  simp [e]

/-- A slice as a morphism: its elementary tangle between parallel strands. -/
abbrev sliceHom (x : Slice C (CouponColour C)) :
    (⟨x.src⟩ : DiagramCategory C (CouponColour C)) ⟶ ⟨x.tgt⟩ :=
  (⟨x.left⟩ : DiagramCategory C (CouponColour C)) ◁
    (generatorHom x.gen ▷ (⟨x.right⟩ : DiagramCategory C (CouponColour C)))

/-- The class of the expression of a slice. -/
theorem sliced_sliceExpression (x : Slice C (CouponColour C)) :
    sliced (sliceExpression x) =
      eqToHom (line_nest x.src) ≫ sliceHom x ≫ eqToHom (line_nest x.tgt).symm :=
  sliced_conj _ _ _ _ (line_nest x.src) (line_nest x.tgt)
    (congrArg₂ (· ⊗ ·) (line_nest x.left)
      (congrArg₂ (· ⊗ ·) (line_nest x.gen.src) (line_nest x.right)))
    (congrArg₂ (· ⊗ ·) (line_nest x.left)
      (congrArg₂ (· ⊗ ·) (line_nest x.gen.tgt) (line_nest x.right)))
    (pad_conj (line_nest x.gen.src) (line_nest x.gen.tgt) (line_nest x.left) (line_nest x.right)
      (sliced_generatorExpression x.gen))

/-- The class of the expression of a word is the class of the word. -/
theorem sliced_wordExpression : ∀ {s t : List (TangleEnd C)}
    (w : List (Slice C (CouponColour C))) (h : IsPath s w t),
    sliced (wordExpression w h) =
      eqToHom (line_nest s) ≫ homMk (X := ⟨s⟩) (Y := ⟨t⟩) ⟨w, h⟩ ≫ eqToHom (line_nest t).symm
  | s, t, [], h => by
    obtain rfl : s = t := h
    show (FreeMonoidalCategory.project point).map (𝟙 (nest s)) =
      _ ≫ 𝟙 (⟨s⟩ : DiagramCategory C (CouponColour C)) ≫ _
    simp
  | _, t, x :: w, h => by
    obtain ⟨rfl, h'⟩ := h
    show (FreeMonoidalCategory.project point).map (𝟙 (nest x.src)) ≫
      sliced (sliceExpression x) ≫ sliced (wordExpression w h') = _
    rw [CategoryTheory.Functor.map_id, Category.id_comp, sliced_sliceExpression,
      sliced_wordExpression w h']
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    refine congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_))
    exact homMk_eq_of_slices (by
      simp [SlicedTangle.comp, SlicedTangle.whiskerLeft, SlicedTangle.whiskerRight, ofGenerator,
        Slice.whisker])

end RibbonDiagramB.OtherBridge
