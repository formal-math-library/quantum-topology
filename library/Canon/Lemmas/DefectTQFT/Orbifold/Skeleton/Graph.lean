/-
The ribbon graphs of skeleta near the points of a foam.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Skeleton.Drawing
import Canon.Published2.GraphRibbon

/-!
# The ribbon graphs of skeleta near the points of a foam

The ribbon graph of a foam and of skeleta of its discs consists of the lines and points of the foam
and of the lines of the skeleta, as ribbons of the colour `A`.  Where a line of a skeleton meets
another one there is a coupon for the product or the coproduct of `A`.  Where it ends on a line of
the foam there is one for the action or the coaction of `A`, and where it turns round, so that both
its ends are directed into the turn, one for the pairing of `A`.

Here this graph is drawn near a point of the foam, as a morphism of the ribbon category of ribbon
graphs.  It begins and ends with rows of ribbons: the lines of the foam and the strands of the
skeleta beside them.  Strands on the left of a line run down.

## Main definitions

* `DefectTQFT.RibbonLine`: a row of ribbons on which strands of `A` may begin and end.
* `DefectTQFT.ActedLine.ribbonLine`: a line of the foam with coupons for the actions of `A`.
* `DefectTQFT.SkeletonPart.graphRight`, `DefectTQFT.SkeletonPart.graphLeft`: a part of a skeleton
  beside a line.
* `DefectTQFT.SkeletonCorners.graph`: the ribbon graph near a point of the foam.
-/

open CategoryTheory BraidedCategory ComonObj MonoidalCategory MonObj RibbonDiagramB TensorCat
open Published2.GraphRibbon

noncomputable section

universe v u

namespace DefectTQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {A : C}

/-- A ribbon of the colour `V` that runs up. -/
abbrev ribbon (V : C) : GraphCat C :=
  FreeMonoidalCategory.of (V, true)

/-- A coupon with the rows `X` below and `Y` above. -/
def couponGraph (X Y : GraphCat C) (f : obj X ⟶ obj Y) : X ⟶ Y :=
  GraphCat.homMk (RibbonDiagramB.coupon X Y f)

variable (A) in
/-- A line with strands of `A` beside it, as a row of ribbons, and the ribbon graphs in which
further strands begin and end on the line: on the left, where they run down, and on the right, where
they run up on the disc in front (`true`) or on that behind (`false`). -/
structure RibbonLine where
  /-- The row of the ribbons. -/
  row : GraphCat C
  /-- A strand begins on the line, on its left. -/
  startLeft : (ribbon A)ᘁ ⊗ row ⟶ row
  /-- A strand ends on the line, on its left. -/
  stopLeft : row ⟶ (ribbon A)ᘁ ⊗ row
  /-- A strand begins on the line, on its right. -/
  startRight (front : Bool) : row ⟶ row ⊗ ribbon A
  /-- A strand ends on the line, on its right. -/
  stopRight (front : Bool) : row ⊗ ribbon A ⟶ row

/-- The line with `n` further strands on its right. -/
def RibbonLine.add (L : RibbonLine A) (n : ℕ) : RibbonLine A :=
  let S := strandRow (ribbon A) n
  let w := withRightIso (ribbon A) L.row n
  { row := withRight (ribbon A) L.row n
    startLeft := (ribbon A)ᘁ ◁ w.hom ≫ (α_ _ _ _).inv ≫ L.startLeft ▷ S ≫ w.inv
    stopLeft := w.hom ≫ L.stopLeft ▷ S ≫ (α_ _ _ _).hom ≫ (ribbon A)ᘁ ◁ w.inv
    startRight front := w.hom ≫ L.startRight front ▷ S ≫ (α_ _ _ _).hom ≫
      L.row ◁ (crossLeftwards front (ribbon A) S).inv ≫ (α_ _ _ _).inv ≫ w.inv ▷ ribbon A
    stopRight front := w.hom ▷ ribbon A ≫ actFirstRight front (L.stopRight front) S ≫ w.inv }

/-- The row of a line with `x 2` and `x 0` strands on its right, the latter in front, and `x 1`
strands on its left. -/
def RibbonLine.rowWith (L : RibbonLine A) (x : Fin 3 → ℕ) : GraphCat C :=
  withLeft (ribbon A) ((L.add (x 2)).add (x 0)).row (x 1)

variable [FrobeniusObj A]

/-- The line `L` with coupons for the actions and the coactions of `A`. -/
def ActedLine.ribbonLine (L : ActedLine A) : RibbonLine A where
  row := ribbon L.X
  startLeft := (ribbon A)ᘁ ◁ couponGraph _ (ribbon A ⊗ ribbon L.X) (coLeft (A := A) L.left) ≫
    (α_ _ _ _).inv ≫ ε_ (ribbon A) (ribbon A)ᘁ ▷ ribbon L.X ≫ (λ_ _).hom
  stopLeft := (λ_ _).inv ≫ coevaluationTwisted ribbonStructure.twist (ribbon A) ▷ ribbon L.X ≫
    (α_ _ _ _).hom ≫ (ribbon A)ᘁ ◁ couponGraph (ribbon A ⊗ ribbon L.X) _ L.left
  startRight front := couponGraph _ (ribbon L.X ⊗ ribbon A) (coRight (A := A) (L.right front))
  stopRight front := couponGraph (ribbon L.X ⊗ ribbon A) _ (L.right front)

variable (γ : A ⟶ A)

/-- A part of a skeleton on the right of a line `X` as a ribbon graph: strands begin on the line as
in `b` and end on it as in `e`. -/
def SkeletonPart.graphRight : ∀ {m n : ℕ}, SkeletonPart m n →
    ∀ {X : GraphCat C} (_ : X ⟶ X ⊗ ribbon A) (_ : X ⊗ ribbon A ⟶ X),
      (X ⊗ strandRow (ribbon A) m ⟶ X ⊗ strandRow (ribbon A) n)
  | _, _, .strands _, _, _, _ => 𝟙 _
  | _, _, .start n, X, b, _ => b ▷ strandRow (ribbon A) n ≫ (α_ X (ribbon A) _).hom
  | _, _, .stop n, X, _, e => (α_ X (ribbon A) _).inv ≫ e ▷ strandRow (ribbon A) n
  | _, _, .turn n, X, _, _ => X ◁ ((α_ (ribbon A) (ribbon A) (strandRow (ribbon A) n)).inv ≫
      couponGraph (ribbon A ⊗ ribbon A) (𝟙_ _) (μ[A] ≫ ε[A]) ▷ _ ≫ (λ_ _).hom)
  | _, _, .point n, X, _, _ =>
    X ◁ (couponGraph (ribbon A) (ribbon A) γ ▷ strandRow (ribbon A) n)
  | _, _, .beside P, X, _, _ => X ◁ P.graphRight (couponGraph (ribbon A) (ribbon A ⊗ ribbon A) Δ[A])
      (couponGraph (ribbon A ⊗ ribbon A) (ribbon A) μ[A])
  | _, _, .comp P Q, _, b, e => P.graphRight b e ≫ Q.graphRight b e

/-- A part of a skeleton on the left of a line `X`, where it runs down, as a ribbon graph. -/
def SkeletonPart.graphLeft : ∀ {m n : ℕ}, SkeletonPart m n →
    ∀ {X : GraphCat C} (_ : (ribbon A)ᘁ ⊗ X ⟶ X) (_ : X ⟶ (ribbon A)ᘁ ⊗ X),
      ((strandRow (ribbon A) n)ᘁ ⊗ X ⟶ (strandRow (ribbon A) m)ᘁ ⊗ X)
  | _, _, .strands _, _, _, _ => 𝟙 _
  | _, _, .start n, X, b, _ => (α_ (strandRow (ribbon A) n)ᘁ (ribbon A)ᘁ X).hom ≫ _ ◁ b
  | _, _, .stop n, X, _, e =>
    (strandRow (ribbon A) n)ᘁ ◁ e ≫ (α_ (strandRow (ribbon A) n)ᘁ (ribbon A)ᘁ X).inv
  | _, _, .turn n, X, _, _ => ((α_ (ribbon A) (ribbon A) (strandRow (ribbon A) n)).inv ≫
      couponGraph (ribbon A ⊗ ribbon A) (𝟙_ _) (μ[A] ≫ ε[A]) ▷ _ ≫ (λ_ _).hom)ᘁ ▷ X
  | _, _, .point n, X, _, _ =>
    (couponGraph (ribbon A) (ribbon A) γ ▷ strandRow (ribbon A) n)ᘁ ▷ X
  | _, _, .beside P, X, _, _ => (P.graphRight γ (couponGraph (ribbon A) (ribbon A ⊗ ribbon A) Δ[A])
      (couponGraph (ribbon A ⊗ ribbon A) (ribbon A) μ[A]))ᘁ ▷ X
  | _, _, .comp P Q, _, b, e => Q.graphLeft b e ≫ P.graphLeft b e

namespace RibbonLine

variable (L : RibbonLine A) {m n : ℕ}

/-- A part of a skeleton on the right of a line, from its first end to a point of the foam. -/
def inRight (front : Bool) (P : SkeletonPart m n) :
    (L.add m).row ⟶ L.row ⊗ strandRow (ribbon A) n :=
  (withRightIso (ribbon A) L.row m).hom ≫ P.graphRight γ (L.startRight front) (L.stopRight front)

/-- A part of a skeleton on the right of a line, from a point of the foam to its second end. -/
def outRight (front : Bool) (P : SkeletonPart m n) :
    L.row ⊗ strandRow (ribbon A) m ⟶ (L.add n).row :=
  P.graphRight γ (L.startRight front) (L.stopRight front) ≫ (withRightIso (ribbon A) L.row n).inv

/-- A part of a skeleton on the left of a line, where it runs down, from its first end to a point of
the foam. -/
def inLeft (P : SkeletonPart m n) :
    (strandRow (ribbon A) n)ᘁ ⊗ L.row ⟶ withLeft (ribbon A) L.row m :=
  P.graphLeft γ L.startLeft L.stopLeft ≫ (withLeftIso (ribbon A) L.row m).inv

/-- A part of a skeleton on the left of a line, where it runs down, from a point of the foam to its
second end. -/
def outLeft (P : SkeletonPart m n) :
    withLeft (ribbon A) L.row n ⟶ (strandRow (ribbon A) m)ᘁ ⊗ L.row :=
  (withLeftIso (ribbon A) L.row n).hom ≫ P.graphLeft γ L.startLeft L.stopLeft

end RibbonLine

variable {x : Fin 4 → Fin 3 → ℕ} (β : Fin 4 → Fin 4 → (A ⟶ A)) (L : Fin 4 → RibbonLine A)

/-- The ribbon graph near the point dual to a positive tetrahedron: the coupon of this point in `f`
and the skeleta of the six discs there, drawn one after the other. -/
def SkeletonCorners.graphPositive (c : SkeletonCorners true x)
    (f : (L 2).row ⊗ (L 0).row ⟶ (L 1).row ⊗ (L 3).row) :
    (L 2).rowWith (x 2) ⊗ (L 0).rowWith (x 0) ⟶ (L 1).rowWith (x 1) ⊗ (L 3).rowWith (x 3) :=
  let S {m n : ℕ} (c : SkeletonCorner m n) := strandRow (ribbon A) c.passing
  let L' i := (L i).add (x i 2)
  let L'' i := (L' i).add (x i 0)
  let f01 : (L' 2).row ⊗ (L 0).row ⟶ (L 1).row ⊗ (L' 3).row :=
    (L 2).inRight (β 0 1) false c.at01.first ▷ _ ≫ passUp false (S c.at01) f ≫
      _ ◁ (L 3).outRight (β 0 1) false c.at01.second
  let f12 : (L' 2).row ⊗ (L' 0).row ⟶ (L 1).row ⊗ (L'' 3).row :=
    _ ◁ (L 0).inRight (β 1 2) false c.at12.first ≫ passRight (S c.at12) f01 ≫
      _ ◁ (L' 3).outRight (β 1 2) true c.at12.second
  let f02 : (L' 2).row ⊗ (L' 0).row ⟶ (L' 1).row ⊗ (L 3).rowWith (x 3) :=
    passAbove (η_ (S c.at02) (S c.at02)ᘁ) f12 ≫
      ((L 1).outRight (β 0 2) false c.at02.second ⊗ₘ (L'' 3).inLeft (β 0 2) c.at02.first)
  let f23 : (L' 2).row ⊗ (L'' 0).row ⟶ (L'' 1).row ⊗ (L 3).rowWith (x 3) :=
    _ ◁ (L' 0).inRight (β 2 3) true c.at23.first ≫ passDown true (S c.at23) f02 ≫
      (L' 1).outRight (β 2 3) true c.at23.second ▷ _
  let f13 : (L'' 2).row ⊗ (L 0).rowWith (x 0) ⟶ (L'' 1).row ⊗ (L 3).rowWith (x 3) :=
    ((L' 2).inRight (β 1 3) true c.at13.first ⊗ₘ (L'' 0).outLeft (β 1 3) c.at13.second) ≫
      passBelow (evaluationTwisted ribbonStructure.twist (S c.at13)) f23
  (L'' 2).outLeft (β 0 3) c.at03.second ▷ _ ≫ passLeft (S c.at03)ᘁ f13 ≫
    (L'' 1).inLeft (β 0 3) c.at03.first ▷ _

/-- The ribbon graph near the point dual to a negative tetrahedron: the coupon of this point in `f`
and the skeleta of the six discs there, drawn one after the other. -/
def SkeletonCorners.graphNegative (c : SkeletonCorners false x)
    (f : (L 1).row ⊗ (L 3).row ⟶ (L 2).row ⊗ (L 0).row) :
    (L 1).rowWith (x 1) ⊗ (L 3).rowWith (x 3) ⟶ (L 2).rowWith (x 2) ⊗ (L 0).rowWith (x 0) :=
  let S {m n : ℕ} (c : SkeletonCorner m n) := strandRow (ribbon A) c.passing
  let L' i := (L i).add (x i 2)
  let L'' i := (L' i).add (x i 0)
  let f01 : (L 1).row ⊗ (L' 3).row ⟶ (L' 2).row ⊗ (L 0).row :=
    _ ◁ (L 3).inRight (β 0 1) false c.at01.first ≫ passDown false (S c.at01) f ≫
      (L 2).outRight (β 0 1) false c.at01.second ▷ _
  let f12 : (L 1).row ⊗ (L'' 3).row ⟶ (L' 2).row ⊗ (L' 0).row :=
    _ ◁ (L' 3).inRight (β 1 2) true c.at12.first ≫ passRight (S c.at12) f01 ≫
      _ ◁ (L 0).outRight (β 1 2) false c.at12.second
  let f02 : (L' 1).row ⊗ (L 3).rowWith (x 3) ⟶ (L' 2).row ⊗ (L' 0).row :=
    ((L 1).inRight (β 0 2) false c.at02.first ⊗ₘ (L'' 3).outLeft (β 0 2) c.at02.second) ≫
      passBelow (evaluationTwisted ribbonStructure.twist (S c.at02)) f12
  let f23 : (L'' 1).row ⊗ (L 3).rowWith (x 3) ⟶ (L' 2).row ⊗ (L'' 0).row :=
    (L' 1).inRight (β 2 3) true c.at23.first ▷ _ ≫ passUp true (S c.at23) f02 ≫
      _ ◁ (L' 0).outRight (β 2 3) true c.at23.second
  let f13 : (L'' 1).row ⊗ (L 3).rowWith (x 3) ⟶ (L'' 2).row ⊗ (L 0).rowWith (x 0) :=
    passAbove (η_ (S c.at13) (S c.at13)ᘁ) f23 ≫
      ((L' 2).outRight (β 1 3) true c.at13.second ⊗ₘ (L'' 0).inLeft (β 1 3) c.at13.first)
  (L'' 1).outLeft (β 0 3) c.at03.second ▷ _ ≫ passLeft (S c.at03)ᘁ f13 ≫
    (L'' 2).inLeft (β 0 3) c.at03.first ▷ _

/-- The ribbon graph near the point dual to a tetrahedron: the coupon of this point in `f` and the
skeleta of the six discs there. -/
def SkeletonCorners.graph : ∀ {positive : Bool}, SkeletonCorners positive x →
    (lineProduct (fun i => (L i).row) (!positive) ⟶ lineProduct (fun i => (L i).row) positive) →
    (lineProduct (fun i => (L i).rowWith (x i)) (!positive) ⟶
      lineProduct (fun i => (L i).rowWith (x i)) positive)
  | true, c, f => c.graphPositive β L f
  | false, c, f => c.graphNegative β L f

end DefectTQFT

end
