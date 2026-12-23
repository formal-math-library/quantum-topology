import Canon.Lemmas.DGGPR.Bichrome.Basic
import Canon.Lemmas.RibbonGraph.MapColours

/-!
# Colours with several labels

The red cycles of a bichrome graph are divided into kinds, each with a label of its own. The colours
of such graphs are families of objects indexed by the labels of the kinds. When all kinds have the
same label they are the colours of bichrome graphs; a fixed label makes the cycles of a kind blue.

## Main definitions

* `DGGPR.LabelColour`: the colours, with `blue V` and `red j`.
* `DGGPR.relabel`: families read at other labels.
* `DGGPR.LabelColour.family`: a family of morphisms to the rows of little arcs of one kind.
-/

open CategoryTheory MonoidalCategory RibbonGraphB
open LatticeConjectures.Skein (IsStrictOnObjects)

universe v u

noncomputable section

namespace DGGPR

variable {C : Type u} [Category.{v} C]

/-- The colours of the edges and coupons of graphs with red edges of the kinds `J`: families of
objects and of morphisms of `C` indexed by the labels `X j` of the kinds. -/
abbrev LabelColour (J : Type) (C : Type u) [Category.{v} C] : Type (max v u) :=
  Discrete (J → C) ⥤ C

/-- Families indexed by `A` are read at the indices `s b`. -/
def relabel {A B : Type u} (s : B → A) : (Discrete A ⥤ C) ⥤ (Discrete B ⥤ C) :=
  (Functor.whiskeringLeft (Discrete B) (Discrete A) C).obj (Discrete.functor fun b => ⟨s b⟩)

/-- Families are multiplied and dualised index by index. -/
theorem isStrictOnObjects_relabel [MonoidalCategory C] [RigidCategory C] {A B : Type u}
    (s : B → A) : IsStrictOnObjects (relabel s : (Discrete A ⥤ C) ⥤ (Discrete B ⥤ C)) where
  obj_unit := rfl
  obj_tensor _ _ := rfl
  obj_dual _ := Discrete.functor_ext fun _ => rfl

namespace LabelColour

variable {J : Type}

/-- The colour of a blue edge with the label `V`. -/
def blue (V : C) : LabelColour J C :=
  (Functor.const (Discrete (J → C))).obj V

variable (C) in
/-- The colour of the red edges of the kind `j`. -/
def red (j : J) : LabelColour J C :=
  Discrete.functor fun X => X j

/-- Blue edges stay blue. -/
theorem relabel_blue (s : C → J → C) (V : C) :
    (relabel s).obj (blue V) = BichromeColour.blue V :=
  Discrete.functor_ext fun _ => rfl

/-- A kind is red when its label varies freely. -/
theorem relabel_red {s : C → J → C} {j : J} (h : ∀ X, s X j = X) :
    (relabel s).obj (red C j) = BichromeColour.red C :=
  Discrete.functor_ext h

/-- A kind is blue when its label is fixed. -/
theorem relabel_red_eq_blue {s : C → J → C} {j : J} {P : C} (h : ∀ X, s X j = P) :
    (relabel s).obj (red C j) = BichromeColour.blue P :=
  Discrete.functor_ext h

variable [MonoidalCategory C] [RigidCategory C]

/-- The row of little arcs of the kinds `j a` beside a blue strand has, at the labels `X`, the
objects of the row with the labels `X (j a)`. -/
theorem obj_bottomRow (V : C) (X : Discrete (J → C)) : ∀ (n : ℕ) (j : Fin n → J),
    (RibbonDiagramB.obj (Lyubashenko.bottomRow n (fun a => red C (j a)) (blue V))).obj X =
      RibbonDiagramB.obj (Lyubashenko.bottomRow n (fun a => X.as (j a)) V)
  | 0, _ => rfl
  | n + 1, j => congrArg₂ (· ⊗ ·) rfl (obj_bottomRow V X n fun a => j a.succ)

/-- Morphisms to the rows of little arcs as one morphism of families. -/
def family {V : C} {n : ℕ} (j : Fin n → J)
    (c : ∀ X : J → C, V ⟶ RibbonDiagramB.obj (Lyubashenko.bottomRow n (fun a => X (j a)) V)) :
    blue V ⟶ RibbonDiagramB.obj (Lyubashenko.bottomRow n (fun a => red C (j a)) (blue V)) :=
  Discrete.natTrans fun X => c X.as ≫ eqToHom (obj_bottomRow V X n j).symm

end LabelColour

end DGGPR
