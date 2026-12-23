import Canon.Bridge.Proofs.CGP.SlicedRows
import Canon.Bridge.Proofs.CGP.SlicedInverse

/-!
# The model picture of a word of slices

A word of slices whose coupons remember their rows has a model picture in the cube: every slice is
drawn as slides of the right nested row into place, the picture of its elementary tangle between
vertical ribbons, and slides back, and the slices are stacked in their order.  Cups and caps of
both directions are plain arcs in the plane of the drawing.

## Main definitions

* `RibbonDiagramB.OtherBridge.forgetBox`: the colour of a coupon read between the lines.
* `RibbonDiagramB.OtherBridge.forgetWord`: a word with coupons coloured by morphisms only.
* `RibbonDiagramB.OtherBridge.genFigure`, `RibbonDiagramB.OtherBridge.sliceFigure`,
  `RibbonDiagramB.OtherBridge.wordFigure`: the model pictures.
-/

universe v u

open CategoryTheory MonoidalCategory RibbonGraphB

noncomputable section

namespace RibbonDiagramB.OtherBridge

open Canon Canon.SlicedTangle Canon.SlicedTangle.DiagramCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-! ### Forgetting the rows -/

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A right nested row has the entries of its line. -/
theorem ends_nest : ∀ s : List (TangleEnd C), ends (nest s) = s
  | [] => rfl
  | a :: s => congrArg (a :: ·) (ends_nest s)

/-- The line of a row consists of its entries. -/
theorem ends_line : ∀ X : FreeMonoidalCategory (C × Bool), (line X).ends = ends X
  | .of _ => rfl
  | .unit => rfl
  | .tensor X Y => congrArg₂ (· ++ ·) (ends_line X) (ends_line Y)

section Forget

variable [BraidedCategory C] [RibbonCategory C]

/-- The colour of a coupon with rows, read between the lines of its bases. -/
def forgetBox {s t : List (TangleEnd C)} (box : BracketedColour C s t) : CouponColour C s t :=
  eqToHom (congrArg (endsObject _root_.id) ((ends_line box.source).trans box.ends_source).symm) ≫
    ((lineIso box.source).hom ≫ box.colour ≫ (lineIso box.target).inv) ≫
      eqToHom (congrArg (endsObject _root_.id) ((ends_line box.target).trans box.ends_target))

/-- An elementary tangle with coupons coloured by morphisms only. -/
def forgetGenerator : Generator C (BracketedColour C) → Generator C (CouponColour C)
  | .crossing a b o => .crossing a b o
  | .cup a => .cup a
  | .cap a => .cap a
  | .coupon box => .coupon (forgetBox box)

/-- The ends of an elementary tangle stay. -/
theorem src_forgetGenerator (g : Generator C (BracketedColour C)) :
    (forgetGenerator g).src = g.src := by cases g <;> rfl

/-- The upper ends of an elementary tangle stay. -/
theorem tgt_forgetGenerator (g : Generator C (BracketedColour C)) :
    (forgetGenerator g).tgt = g.tgt := by cases g <;> rfl

/-- A slice with coupons coloured by morphisms only. -/
def forgetSlice (x : Slice C (BracketedColour C)) : Slice C (CouponColour C) :=
  ⟨x.left, forgetGenerator x.gen, x.right⟩

/-- A word stays a path when the rows of its coupons are forgotten. -/
theorem isPath_forget : ∀ {s t : List (TangleEnd C)} {w : List (Slice C (BracketedColour C))},
    IsPath s w t → IsPath s (w.map forgetSlice) t
  | _, _, [], h => h
  | _, _, x :: _, h => by
    refine ⟨Eq.trans ?_ h.1, ?_⟩
    · simp [Slice.src, forgetSlice, src_forgetGenerator]
    · have e : (forgetSlice x).tgt = x.tgt := by
        simp [Slice.tgt, forgetSlice, tgt_forgetGenerator]
      rw [e]
      exact isPath_forget h.2

/-- A sliced diagram with coupons coloured by morphisms only. -/
def forgetWord {s t : List (TangleEnd C)} (d : SlicedTangle C (BracketedColour C) s t) :
    SlicedTangle C (CouponColour C) s t :=
  ⟨d.slices.map forgetSlice, isPath_forget d.isPath⟩

end Forget

/-! ### The pictures -/

/-- The row of the lower ends of an elementary tangle. -/
def genSource : Generator C (BracketedColour C) → FreeMonoidalCategory (C × Bool)
  | .crossing a b _ => (FreeMonoidalCategory.of a).tensor (FreeMonoidalCategory.of b)
  | .cup _ => FreeMonoidalCategory.unit
  | .cap a => (FreeMonoidalCategory.of a).tensor (FreeMonoidalCategory.of a.flip)
  | .coupon box => box.source

/-- The row of the upper ends of an elementary tangle. -/
def genTarget : Generator C (BracketedColour C) → FreeMonoidalCategory (C × Bool)
  | .crossing a b _ => (FreeMonoidalCategory.of b).tensor (FreeMonoidalCategory.of a)
  | .cup a => (FreeMonoidalCategory.of a).tensor (FreeMonoidalCategory.of a.flip)
  | .cap _ => FreeMonoidalCategory.unit
  | .coupon box => box.target

/-- The row of the lower ends has these ends. -/
theorem ends_genSource : ∀ g : Generator C (BracketedColour C), ends (genSource g) = g.src
  | .crossing _ _ _ => rfl
  | .cup _ => rfl
  | .cap _ => rfl
  | .coupon box => box.ends_source

/-- The row of the upper ends has these ends. -/
theorem ends_genTarget : ∀ g : Generator C (BracketedColour C), ends (genTarget g) = g.tgt
  | .crossing _ _ _ => rfl
  | .cup _ => rfl
  | .cap _ => rfl
  | .coupon box => box.ends_target

/-- The picture of an elementary tangle: an elementary crossing, a plain arc or a coupon with its
legs. -/
def genFigure : Generator C (BracketedColour C) → Figure C
  | .crossing a b true =>
    (RibbonDiagramB.crossing (.of a) (.of b) : RibbonDiagramB C _ _).figure
  | .crossing a b false =>
    (RibbonDiagramB.crossingInv (.of b) (.of a) : RibbonDiagramB C _ _).figure
  | .cup a => Boundary.arcsFigure true 0 (RibbonDiagramB.point a)
  | .cap a => Boundary.arcsFigure false 0 (RibbonDiagramB.point a.flip)
  | .coupon box => (RibbonDiagramB.coupon box.source box.target box.colour).figure

/-- The ribbons of a row that slide straight to their places in another row. -/
def slidesFigure (X Y : FreeMonoidalCategory (C × Bool)) : Figure C :=
  ⨆ z ∈ ((places X).zip (places Y)).zip (ends X),
    (RibbonDiagramB.point z.2).tubeFigure (Block.slide z.1.1 z.1.2)

/-- One picture above another. -/
def stackFigure (F G : Figure C) : Figure C :=
  F.map (squeeze false) ⊔ G.map (squeeze true)

/-- One picture beside another. -/
def besideFigure (F G : Figure C) : Figure C :=
  F.map (Block.tube fun _ => Block.lHalf) ⊔ G.map (Block.tube fun _ => Block.rHalf)

/-- A row between vertical ribbons. -/
def paddedRow (l : List (TangleEnd C)) (Z : FreeMonoidalCategory (C × Bool))
    (r : List (TangleEnd C)) : FreeMonoidalCategory (C × Bool) :=
  (nest l).tensor (Z.tensor (nest r))

/-- The picture of a slice. -/
def sliceFigure (x : Slice C (BracketedColour C)) : Figure C :=
  stackFigure (slidesFigure (nest x.src) (paddedRow x.left (genSource x.gen) x.right))
    (stackFigure
      (besideFigure (boundary (nest x.left)).cylinder
        (besideFigure (genFigure x.gen) (boundary (nest x.right)).cylinder))
      (slidesFigure (paddedRow x.left (genTarget x.gen) x.right) (nest x.tgt)))

/-- The picture of a word that starts at the ends `s`: its slices stacked, with vertical ribbons on
top. -/
def wordFigure : List (Slice C (BracketedColour C)) → List (TangleEnd C) → Figure C
  | [], s => (boundary (nest s)).cylinder
  | x :: w, _ => stackFigure (sliceFigure x) (wordFigure w x.tgt)

end RibbonDiagramB.OtherBridge

end
