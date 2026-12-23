/-
The drawing of a coupon with loops linked with a second coupon with loops.
-/
import Canon.Lemmas.RibbonDiagram.Eval

/-!
# The pairing drawing

The standard filling of a surface holds a coupon with a row and one loop round each hole; a
closing in the outside holds a coupon with the same row and one loop through each hole.  Seen
along the normal of the plane of the holes, the two coupons are the bottom and the top of a
drawing, and between them each loop through a hole links one loop round it.

## Main definitions

* `SkeinStructure.GraphBasis.lowerRow`, `upperRow`: the rows of the feet of the loops.
* `SkeinStructure.GraphBasis.ringDiagram l m`, `ringMap l m`: a loop of colour `m` from above
  linking a loop of colour `l` from below, and its value.
* `SkeinStructure.GraphBasis.ringsDiagram`, `ringsMap`: one such link for each hole.
* `SkeinStructure.GraphBasis.pairingDiagram`: the drawing between the two coupons.

## Main results

* `SkeinStructure.GraphBasis.eval_pairingDiagram`: the value of the drawing.
-/

open CategoryTheory MonoidalCategory RibbonDiagramB

universe v u

namespace SkeinStructure.GraphBasis

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The feet of the loops from below: the loop of colour `p.1` runs up at the right. -/
def lowerRow : List (C × C) → FreeMonoidalCategory (C × Bool)
  | [] => .unit
  | p :: L => ((FreeMonoidalCategory.of (p.1, false)).tensor (.of (p.1, true))).tensor (lowerRow L)

/-- The feet of the loops from above: the loop of colour `p.2` runs up at the left. -/
def upperRow : List (C × C) → FreeMonoidalCategory (C × Bool)
  | [] => .unit
  | p :: L => ((FreeMonoidalCategory.of (p.2, true)).tensor (.of (p.2, false))).tensor (upperRow L)

/-- A loop of colour `m` that hangs from above through a loop of colour `l` from below: a cup
between the feet, whose left strand passes in front of the lower loop and whose right strand
passes behind it, and the cap of the lower loop. -/
def ringDiagram (l m : C) : RibbonDiagramB C
    ((FreeMonoidalCategory.of (l, false)).tensor (.of (l, true)))
    ((FreeMonoidalCategory.of (m, true)).tensor (.of (m, false))) :=
  ((RibbonDiagramB.id (.of (l, false))).tensor
    (((RibbonDiagramB.struct (λ_ (FreeMonoidalCategory.of (l, true))).inv).comp
      ((RibbonDiagramB.cup m).tensor (RibbonDiagramB.id (.of (l, true))))).comp
      (RibbonDiagramB.struct (α_ (FreeMonoidalCategory.of (m, true))
        (FreeMonoidalCategory.of (m, false)) (FreeMonoidalCategory.of (l, true))).hom))).comp
  ((RibbonDiagramB.struct (α_ (FreeMonoidalCategory.of (l, false))
    (FreeMonoidalCategory.of (m, true))
    ((FreeMonoidalCategory.of (m, false)).tensor (.of (l, true)))).inv).comp
  (((RibbonDiagramB.crossingInv (.of (m, true)) (.of (l, false))).tensor
    (RibbonDiagramB.crossingInv (.of (l, true)) (.of (m, false)))).comp
  ((RibbonDiagramB.struct (α_ (FreeMonoidalCategory.of (m, true))
    (FreeMonoidalCategory.of (l, false))
    ((FreeMonoidalCategory.of (l, true)).tensor (.of (m, false)))).hom).comp
  ((RibbonDiagramB.id (.of (m, true))).tensor
    (((RibbonDiagramB.struct (α_ (FreeMonoidalCategory.of (l, false))
      (FreeMonoidalCategory.of (l, true)) (FreeMonoidalCategory.of (m, false))).inv).comp
      ((RibbonDiagramB.cap l).tensor (RibbonDiagramB.id (.of (m, false))))).comp
      (RibbonDiagramB.struct (λ_ (FreeMonoidalCategory.of (m, false))).hom))))))

/-- One link for each hole, side by side. -/
def ringsDiagram : (L : List (C × C)) → RibbonDiagramB C (lowerRow L) (upperRow L)
  | [] => RibbonDiagramB.id .unit
  | p :: L => (ringDiagram p.1 p.2).tensor (ringsDiagram L)

/-- The drawing of the pairing: the lower coupon with the row and the lower loops, the links, the
upper coupon with the row and the upper loops. -/
def pairingDiagram (R : FreeMonoidalCategory (C × Bool)) (L : List (C × C))
    (f : 𝟙_ C ⟶ obj R ⊗ obj (lowerRow L)) (g : obj R ⊗ obj (upperRow L) ⟶ 𝟙_ C) :
    RibbonDiagramB C .unit .unit :=
  (RibbonDiagramB.coupon .unit (R.tensor (lowerRow L)) f).comp
    (((RibbonDiagramB.id R).tensor (ringsDiagram L)).comp
      (RibbonDiagramB.coupon (R.tensor (upperRow L)) .unit g))

variable [BraidedCategory C]

/-- The value of a loop through a loop. -/
def ringMap (l m : C) : lᘁ ⊗ l ⟶ m ⊗ mᘁ :=
  lᘁ ◁ ((λ_ l).inv ≫ η_ m mᘁ ▷ l ≫ (α_ m mᘁ l).hom) ≫ (α_ lᘁ m (mᘁ ⊗ l)).inv ≫
    ((β_ m lᘁ).inv ⊗ₘ (β_ l mᘁ).inv) ≫ (α_ m lᘁ (l ⊗ mᘁ)).hom ≫
    m ◁ ((α_ lᘁ l mᘁ).inv ≫ ε_ l lᘁ ▷ mᘁ ≫ (λ_ mᘁ).hom)

/-- The value of the links of all holes. -/
def ringsMap : (L : List (C × C)) → (obj (lowerRow L) ⟶ obj (upperRow L))
  | [] => 𝟙 _
  | p :: L => ringMap p.1 p.2 ⊗ₘ ringsMap L

variable (θ : 𝟭 C ≅ 𝟭 C)

/-- The drawing of a loop through a loop has the value `ringMap`. -/
theorem eval_ringDiagram (l m : C) : eval θ (ringDiagram l m) = ringMap l m := by
  show (𝟙 lᘁ ⊗ₘ (((λ_ l).inv ≫ (η_ m mᘁ ⊗ₘ 𝟙 l)) ≫ (α_ m mᘁ l).hom)) ≫
    (α_ lᘁ m (mᘁ ⊗ l)).inv ≫ ((β_ m lᘁ).inv ⊗ₘ (β_ l mᘁ).inv) ≫ (α_ m lᘁ (l ⊗ mᘁ)).hom ≫
      (𝟙 m ⊗ₘ (((α_ lᘁ l mᘁ).inv ≫ (ε_ l lᘁ ⊗ₘ 𝟙 mᘁ)) ≫ (λ_ mᘁ).hom)) = _
  simp [ringMap]

/-- The drawing of the links of all holes has the value `ringsMap`. -/
theorem eval_ringsDiagram : ∀ L : List (C × C), eval θ (ringsDiagram L) = ringsMap L
  | [] => rfl
  | p :: L => by
    show (eval θ (ringDiagram p.1 p.2) ⊗ₘ eval θ (ringsDiagram L)) = _
    rw [eval_ringDiagram, eval_ringsDiagram L]
    rfl

/-- The value of the drawing of the pairing. -/
theorem eval_pairingDiagram (R : FreeMonoidalCategory (C × Bool)) (L : List (C × C))
    (f : 𝟙_ C ⟶ obj R ⊗ obj (lowerRow L)) (g : obj R ⊗ obj (upperRow L) ⟶ 𝟙_ C) :
    eval θ (pairingDiagram R L f g) = f ≫ obj R ◁ ringsMap L ≫ g := by
  show f ≫ (𝟙 (obj R) ⊗ₘ eval θ (ringsDiagram L)) ≫ g = _
  rw [eval_ringsDiagram, id_tensorHom]

end SkeinStructure.GraphBasis
