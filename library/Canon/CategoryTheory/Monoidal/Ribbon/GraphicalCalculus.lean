/-
The ribbon graphical calculus of a balanced monoidal category.
-/
import Canon.CategoryTheory.Monoidal.Ribbon.Balanced
import Mathlib.CategoryTheory.PathCategory.Basic

/-!
# The ribbon graphical calculus of a balanced monoidal category

In the graphical calculus of a braided monoidal category an object is a wire, a morphism is a
box, and the braiding is a crossing of wires.  When the category is balanced the wires are
replaced by ribbons, and the twist of an object is a full twist of its ribbon; the twist of a
tensor product is a full twist of the bundle of the ribbons of its factors.

A diagram is cut here into layers, each holding one piece between parallel ribbons, and a row of
ribbons stands for the tensor product of its labels.

## Main definitions

* `CategoryTheory.StringDiagram.rowObj`: the tensor product of a row of labels.
* `CategoryTheory.StringDiagram.value`: the functor from the diagrams cut into layers, for given
  pieces and given values of the pieces, to the category.
* `CategoryTheory.BalancedCategory.RibbonPiece`: the boxes, the crossings of two bundles of
  ribbons and the full twists of a bundle of ribbons.
* `CategoryTheory.BalancedCategory.ribbonCalculus`: the morphism that a ribbon diagram denotes.
-/

namespace CategoryTheory

open MonoidalCategory

universe w v u

namespace StringDiagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The object of a row of labels: the unit object for the empty row, the label itself for a
row of one label, and otherwise the tensor product of the first label with the object of the
rest of the row. -/
@[reducible]
def rowObj : List C → C
  | [] => 𝟙_ C
  | [X] => X
  | X :: Y :: l => X ⊗ rowObj (Y :: l)

/-- The object of two rows side by side is the tensor product of the objects of the two rows,
through the associators and the unitors. -/
def rowAppend : ∀ a b : List C, rowObj (a ++ b) ≅ rowObj a ⊗ rowObj b
  | [], b => (λ_ (rowObj b)).symm
  | [X], [] => (ρ_ X).symm
  | [X], Y :: b => Iso.refl (X ⊗ rowObj (Y :: b))
  | X :: Y :: a, b =>
    whiskerLeftIso X (rowAppend (Y :: a) b) ≪≫ (α_ X (rowObj (Y :: a)) (rowObj b)).symm

variable {P : Type w} (dom cod : P → List C)

/-- The rows of labels, as the vertices of the quiver of layers: an arrow from the row `a` to
the row `b` is a layer `(p, x, q)`, the piece `x` with the parallel strands `p` on its left and
`q` on its right, such that `a` is `p`, the input row of `x` and `q` side by side, and `b` is
`p`, the output row of `x` and `q` side by side. -/
def Rows (_ _ : P → List C) : Type u :=
  List C

instance : Quiver (Rows dom cod) where
  Hom a b := {l : List C × P × List C //
    l.1 ++ (dom l.2.1 ++ l.2.2) = a ∧ l.1 ++ (cod l.2.1 ++ l.2.2) = b}

variable {dom cod}

/-- The value of a layer `(p, x, q)`, for pieces `x` with the values `val x`: the tensor product
of the identity of the row `p`, of the value of `x` and of the identity of the row `q`. -/
def layerValue (val : ∀ x : P, rowObj (dom x) ⟶ rowObj (cod x)) (l : List C × P × List C) :
    rowObj (l.1 ++ (dom l.2.1 ++ l.2.2)) ⟶ rowObj (l.1 ++ (cod l.2.1 ++ l.2.2)) :=
  (rowAppend l.1 (dom l.2.1 ++ l.2.2)).hom ≫
    rowObj l.1 ◁ ((rowAppend (dom l.2.1) l.2.2).hom ≫ val l.2.1 ▷ rowObj l.2.2 ≫
      (rowAppend (cod l.2.1) l.2.2).inv) ≫
    (rowAppend l.1 (cod l.2.1 ++ l.2.2)).inv

/-- The value of the diagrams cut into layers, for pieces `x` with the values `val x`: the
functor from the category of paths of layers that sends a row to its object, a layer to its
value, and a sequence of layers to the composite of their values, in the order of the
sequence. -/
def value (val : ∀ x : P, rowObj (dom x) ⟶ rowObj (cod x)) : Paths (Rows dom cod) ⥤ C :=
  Paths.lift
    { obj := rowObj
      map := fun l => eqToHom (congrArg rowObj l.2.1.symm) ≫ layerValue val l.1 ≫
        eqToHom (congrArg rowObj l.2.2) }

end StringDiagram

namespace BalancedCategory

open StringDiagram

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- The pieces of the ribbon diagrams of `C`, as a sum of three types: the boxes, named by two
rows and a morphism between their objects; the crossings, named by two rows and a truth value;
and the full twists, named by a row and a truth value. -/
abbrev RibbonPiece : Type max u v :=
  (Σ a : List C × List C, (rowObj a.1 ⟶ rowObj a.2)) ⊕ (List C × List C × Bool) ⊕ (List C × Bool)

namespace RibbonPiece

variable {C}

/-- The box of the morphism `f`, with the ribbons `a` coming in and the ribbons `b` going
out. -/
def box (a b : List C) (f : rowObj a ⟶ rowObj b) : RibbonPiece C :=
  .inl ⟨(a, b), f⟩

/-- The crossing of the bundle of ribbons `a` and the bundle `b` after it; the bundle `a` passes
over the bundle `b` when `over` is true, and under it otherwise. -/
def cross (a b : List C) (over : Bool) : RibbonPiece C :=
  .inr (.inl (a, b, over))

/-- The full twist of the bundle of ribbons `a`, turned together through 360 degrees; in the
sense of the twist of `C` when `pos` is true, and in the other sense otherwise. -/
def fullTwist (a : List C) (pos : Bool) : RibbonPiece C :=
  .inr (.inr (a, pos))

/-- The input row of a piece. -/
def dom : RibbonPiece C → List C
  | .inl f => f.1.1
  | .inr (.inl x) => x.1 ++ x.2.1
  | .inr (.inr x) => x.1

/-- The output row of a piece. -/
def cod : RibbonPiece C → List C
  | .inl f => f.1.2
  | .inr (.inl x) => x.2.1 ++ x.1
  | .inr (.inr x) => x.1

variable [BraidedCategory C] [BalancedCategory C]

/-- The morphism that a piece denotes: a box denotes its morphism; the crossing of the bundle
`a` over the bundle `b` denotes the braiding of the objects of `a` and of `b`, and the crossing
of `a` under `b` the inverse of the braiding of the objects of `b` and of `a`; the full twist of
the bundle `a` denotes the twist of the object of `a`, or its inverse. -/
def value : ∀ x : RibbonPiece C, rowObj x.dom ⟶ rowObj x.cod
  | .inl f => f.2
  | .inr (.inl (a, b, true)) =>
    (rowAppend a b).hom ≫ (β_ (rowObj a) (rowObj b)).hom ≫ (rowAppend b a).inv
  | .inr (.inl (a, b, false)) =>
    (rowAppend a b).hom ≫ (β_ (rowObj b) (rowObj a)).inv ≫ (rowAppend b a).inv
  | .inr (.inr (a, true)) => (BalancedCategory.twist (rowObj a)).hom
  | .inr (.inr (a, false)) => (BalancedCategory.twist (rowObj a)).inv

end RibbonPiece

variable [BraidedCategory C] [BalancedCategory C]

/-- The ribbon graphical calculus of a balanced braided monoidal category `C`, with braiding
`c` and twist `θ`: the functor that sends a ribbon diagram to the morphism that it denotes.

Every object is carried by a ribbon, a row of ribbons stands for the tensor product of its
labels, and a diagram from a row to a row is a sequence of layers.  A layer holds one piece,
between parallel ribbons on its left and on its right, and denotes the tensor product of the
identities of these ribbons with the morphism of the piece; a diagram denotes the composite of
its layers.  The pieces are those of the calculus of braided monoidal categories, with the full
twist of a ribbon as a further piece:

* the box of a morphism `f`, which denotes `f`;
* the crossing of the ribbons of `A` over the ribbons of `B`, which denotes `c_{A,B}`, and the
  crossing of the ribbons of `A` under the ribbons of `B`, which denotes the inverse of
  `c_{B,A}`;
* the full twist of the ribbon of `A`, which denotes `θ_A`, and the full twist in the other
  sense, which denotes the inverse of `θ_A`.

In the crossings and in the full twists `A` and `B` are rows, of any number of ribbons: for a
tensor product `A = B ⊗ C` the twist `θ_A` is the full twist of the bundle of the ribbons of
`B` and of `C`, turned together.

See more: standard textbooks

Convention: a diagram is a morphism of the category of paths of the quiver of layers on the rows (lists) of labels; rows are bracketed to the right, with the unit object for the empty row; the crossing with truth value true is the braiding and the one with false the inverse of the braiding of the two rows in the other order; the full twist with truth value true is the twist and the one with false its inverse. -/
def ribbonCalculus :
    Paths (Rows (RibbonPiece.dom (C := C)) RibbonPiece.cod) ⥤ C :=
  StringDiagram.value RibbonPiece.value

end BalancedCategory

end CategoryTheory
