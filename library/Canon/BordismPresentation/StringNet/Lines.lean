/-
Lines of signed colours: turns, rotation and gluing.
-/
import Canon.StringNet.Basic

/-!
# Lines of signed colours in a pivotal category

The legs of a coloured graph in a disc, taken outgoing and counterclockwise, form a line of
signed colours: `(X, true)` contributes `X` and `(X, false)`, a leg of an edge that carries `X`
inwards, contributes `Xᘁ`. This file gives the morphisms between the products of such lines that
the evaluation of coloured graphs needs: the coevaluation and the evaluation of a colour, the
cyclic rotation (1.3) of Kirillov and the composition (1.4) along a common part of two lines.

## Main definitions

* `BordismPresentation.StringNet.lineObj`: the product of a line.
* `BordismPresentation.StringNet.turnOn`, `turnOff`: coevaluation and evaluation.
* `BordismPresentation.StringNet.rotateLine`: the first leg moved to the end.
* `BordismPresentation.StringNet.glueLines`: the composition along the legs of a cut.
-/

open CategoryTheory MonoidalCategory Autonomous

universe v u

namespace BordismPresentation.StringNet

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The object of a line of signed colours: the product, from left to right, of `X` for
`(X, true)` and of `Xᘁ` for `(X, false)`. -/
abbrev lineObj (L : List (C × Bool)) : C :=
  listObj (fun a => _root_.StringNet.signed a.2 a.1) L

/-- The same colour with the opposite sign. -/
abbrev opposite (a : C × Bool) : C × Bool :=
  (a.1, !a.2)

/-- The line seen from the other side: the opposite colours in the reverse order. -/
abbrev oppositeLine (L : List (C × Bool)) : List (C × Bool) :=
  (L.map opposite).reverse

/-- Transport along an equality of lines. -/
abbrev castLine {L L' : List (C × Bool)} (h : L = L') : lineObj L ⟶ lineObj L' :=
  eqToHom (congrArg lineObj h)

/-- A morphism from the unit to a line `m`, inserted between the lines `l` and `r`. -/
def insertLine (l r : List (C × Bool)) {m : List (C × Bool)} (f : 𝟙_ C ⟶ lineObj m) :
    lineObj (l ++ r) ⟶ lineObj (l ++ (m ++ r)) :=
  (appIso _ l r).hom ≫ lineObj l ◁ ((λ_ (lineObj r)).inv ≫ f ▷ lineObj r ≫ (appIso _ m r).inv) ≫
    (appIso _ l (m ++ r)).inv

/-- A morphism from a line `m` to the unit, applied between the lines `l` and `r`. -/
def removeLine (l r : List (C × Bool)) {m : List (C × Bool)} (f : lineObj m ⟶ 𝟙_ C) :
    lineObj (l ++ (m ++ r)) ⟶ lineObj (l ++ r) :=
  (appIso _ l (m ++ r)).hom ≫ lineObj l ◁ ((appIso _ m r).hom ≫ f ▷ lineObj r ≫
    (λ_ (lineObj r)).hom) ≫ (appIso _ l r).inv

variable [PivotalCategoryB C]

/-- The coevaluation of a colour, with the left end `a`: through the pivotal isomorphism when
the left end is the dual. -/
def turnOn : ∀ a : C × Bool, 𝟙_ C ⟶ lineObj [a, opposite a]
  | (X, true) => η_ X Xᘁ ≫ X ◁ (ρ_ Xᘁ).inv
  | (X, false) =>
    η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫
      (Xᘁ : C) ◁ ((PivotalCategoryB.pivotalIso X).inv ≫ (ρ_ X).inv)

/-- The evaluation of a colour, with the left end `a`: through the pivotal isomorphism when the
left end is the colour itself. -/
def turnOff : ∀ a : C × Bool, lineObj [a, opposite a] ⟶ 𝟙_ C
  | (X, true) =>
    X ◁ (ρ_ Xᘁ).hom ≫ (PivotalCategoryB.pivotalIso X).hom ▷ (Xᘁ : C) ≫
      ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C)
  | (X, false) => (Xᘁ : C) ◁ (ρ_ X).hom ≫ ε_ X Xᘁ

/-- The cyclic rotation (1.3): the first leg `a` of a morphism from the unit is bent round to the
last place. -/
def rotateLine (a : C × Bool) (L : List (C × Bool)) (f : 𝟙_ C ⟶ lineObj (a :: L)) :
    𝟙_ C ⟶ lineObj (L ++ [a]) :=
  turnOn (opposite a) ≫
    castLine (show [opposite a, opposite (opposite a)] = [opposite a] ++ [a] by
      simp [opposite]) ≫
    insertLine [opposite a] [a] f ≫
    castLine (show [opposite a] ++ ((a :: L) ++ [a]) =
      [] ++ ([opposite a, opposite (opposite a)] ++ (L ++ [a])) by simp [opposite]) ≫
    removeLine [] (L ++ [a]) (turnOff (opposite a))

/-- The evaluations that close the legs `X` of a line against the same legs seen from the other
side, innermost first. -/
def contractLines : ∀ (X U W : List (C × Bool)),
    lineObj (U ++ (X ++ (oppositeLine X ++ W))) ⟶ lineObj (U ++ W)
  | [], U, W => castLine (by simp)
  | a :: X, U, W =>
    castLine (show U ++ (a :: X ++ (oppositeLine (a :: X) ++ W)) =
      (U ++ [a]) ++ (X ++ (oppositeLine X ++ (opposite a :: W))) by simp [oppositeLine]) ≫
    contractLines X (U ++ [a]) (opposite a :: W) ≫
    castLine (show (U ++ [a]) ++ (opposite a :: W) = U ++ ([a, opposite a] ++ W) by simp) ≫
    removeLine U W (turnOff a)

/-- The composition (1.4) of two morphisms from the unit along the legs `X` on a cut: they have
the legs `U` and then `X`, respectively `X` seen from the other side and then `W`. -/
def glueLines (U X W : List (C × Bool)) (f : 𝟙_ C ⟶ lineObj (U ++ X))
    (g : 𝟙_ C ⟶ lineObj (oppositeLine X ++ W)) : 𝟙_ C ⟶ lineObj (U ++ W) :=
  f ≫ castLine (show U ++ X = (U ++ X) ++ [] by simp) ≫ insertLine (U ++ X) [] g ≫
    castLine (show (U ++ X) ++ ((oppositeLine X ++ W) ++ []) =
      U ++ (X ++ (oppositeLine X ++ W)) by simp) ≫
    contractLines X U W

end BordismPresentation.StringNet
