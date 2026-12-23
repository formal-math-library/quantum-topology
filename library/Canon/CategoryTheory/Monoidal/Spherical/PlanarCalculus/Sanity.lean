/-
Tests for the planar graphical calculus of a pivotal category.
-/
import Canon.CategoryTheory.Monoidal.Spherical.PlanarCalculus
import Canon.Lemmas.TensorCat.CharacterLines
import Canon.Lemmas.TensorCat.PivotalTrace

/-!
# Tests for the planar graphical calculus of a pivotal category

* Isotopy: the four zigzags are isotopic to straight strands, also between other strands; two
  coupons side by side may exchange heights; a coupon turned to the right, with all its
  strands, is isotopic to the coupon turned to the left: the two turns are written out, layer
  by layer, for a coupon with one strand entering and for a coupon with two strands entering;
  a derived move: a coupon turned through 360 degrees is isotopic to the coupon; a circular
  coupon is the rectangular coupon with no strand entering.
* Diagrams which are not isotopic: isotopic diagrams have the same number of coupons, so that
  two coupons, one below the other, are not isotopic to the coupon of the composite.
* The pieces: a rectangular coupon and a circular coupon denote their morphisms, the caps and
  the cups the evaluations and the coevaluations and their counterparts through the pivotal
  structure.
* Diagrams: a vertical strand denotes the identity, stacking denotes composition, the lower
  diagram first, and vertical strands beside a piece denote the tensor product with identities.
* Values of isotopic diagrams: the four zigzags denote identities, and a coupon turned through
  180 degrees to the left or to the right denotes the dual morphism.
* Closed diagrams: a coupon closed on the right denotes the right trace of its morphism, and
  closed on the left its left trace; in a spherical category the two agree.
* In the graded lines with the sign pivotal structure, `TensorCat.SignLines`, a spherical
  category, the caps and the cups of the pivotal structure of the line of degree `n` denote
  `(-1) ^ n`, and a closed strand of degree `1` denotes `-1`; the isotopies above are written
  out for diagrams of lines, with their values.  In the graded lines with the pivotal structure
  `2 ^ n`, `TensorCat.TwoPowLines`, which are not spherical, a strand closed on the left and the
  same strand closed on the right denote different numbers, and they are not isotopic.
-/

namespace CategoryTheory.PivotalCategoryB.PlanarCalculusSanity

open MonoidalCategory StringDiagram PlanarPiece

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A row of ends of strands, as an object of the category of planar diagrams up to isotopy. -/
def row (a : List C) : Quotient (PlanarMove C) :=
  ⟨planarRow a⟩

/-- The diagram of one layer, up to isotopy: the piece `x` between the strands `p` and the
strands `q`, from the row `a` at the bottom to the row `b` at the top. -/
def layer (p : List C) (x : PlanarPiece C) (q : List C) (a b : List C)
    (ha : p ++ (x.dom ++ q) = a := by exact id rfl)
    (hb : p ++ (x.cod ++ q) = b := by exact id rfl) :
    row a ⟶ row b :=
  (Quotient.functor (PlanarMove C)).map (planarLayer p x q a b ha hb)

/-! ### Isotopy -/

/-- A zigzag of the duality: a strand labelled `V` with a cup on its left and a cap on its
right is isotopic to a straight strand. -/
theorem layer_zigzag (V : C) :
    layer [] (cup V) [V] [V] [V, Vᘁ, V] ≫ layer [V] (cap V) [] [V, Vᘁ, V] [V] = 𝟙 (row [V]) :=
  Quotient.sound _ (PlanarMove.zigzag V)

/-- A zigzag of the duality on a strand labelled `Vᘁ`, with a cup on its right and a cap on
its left, is isotopic to a straight strand. -/
theorem layer_zigzag_dual (V : C) :
    layer [Vᘁ] (cup V) [] [Vᘁ] [Vᘁ, V, Vᘁ] ≫ layer [] (cap V) [Vᘁ] [Vᘁ, V, Vᘁ] [Vᘁ] =
      𝟙 (row [Vᘁ]) :=
  Quotient.sound _ (PlanarMove.zigzag_dual V)

/-- A zigzag of the pivotal structure: a strand labelled `V` with a cup of the pivotal
structure on its right and a cap of the pivotal structure on its left is isotopic to a straight
strand. -/
theorem layer_pivotalZigzag (V : C) :
    layer [V] (pivotalCup V) [] [V] [V, Vᘁ, V] ≫ layer [] (pivotalCap V) [V] [V, Vᘁ, V] [V] =
      𝟙 (row [V]) :=
  Quotient.sound _ (PlanarMove.pivotalZigzag V)

/-- A zigzag of the pivotal structure on a strand labelled `Vᘁ` is isotopic to a straight
strand. -/
theorem layer_pivotalZigzag_dual (V : C) :
    layer [] (pivotalCup V) [Vᘁ] [Vᘁ] [Vᘁ, V, Vᘁ] ≫
        layer [Vᘁ] (pivotalCap V) [] [Vᘁ, V, Vᘁ] [Vᘁ] =
      𝟙 (row [Vᘁ]) :=
  Quotient.sound _ (PlanarMove.pivotalZigzag_dual V)

/-- Isotopy applies to a part of a diagram: a zigzag between the vertical strands of `W` on
its left and of `Z` on its right is isotopic to three straight strands. -/
theorem layer_zigzag_between (W V Z : C) :
    layer [W] (cup V) [V, Z] [W, V, Z] [W, V, Vᘁ, V, Z] ≫
        layer [W, V] (cap V) [Z] [W, V, Vᘁ, V, Z] [W, V, Z] =
      𝟙 (row [W, V, Z]) :=
  Quotient.sound _
    (PlanarMove.leftStrands [W] (PlanarMove.rightStrands [Z] (PlanarMove.zigzag V)))

/-- The exchange of heights: of two coupons side by side, either one may be drawn below the
other one. -/
theorem layer_coupon_exchange {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    layer [] (coupon [X] [X'] f) [Y] [X, Y] [X', Y] ≫
        layer [X'] (coupon [Y] [Y'] g) [] [X', Y] [X', Y'] =
      layer [X] (coupon [Y] [Y'] g) [] [X, Y] [X, Y'] ≫
        layer [] (coupon [X] [X'] f) [Y'] [X, Y'] [X', Y'] :=
  Quotient.sound _ (PlanarMove.exchange (planarLayer [] (coupon [X] [X'] f) [] [X] [X'] rfl rfl)
    (planarLayer [] (coupon [Y] [Y'] g) [] [Y] [Y'] rfl rfl))

/-- The duals of the labels of a row come in the opposite order. -/
theorem dualRow_pair (V W : C) : dualRow [V, W] = [Wᘁ, Vᘁ] :=
  rfl

/-- A coupon with one strand entering and one strand leaving, turned through 180 degrees to
the right: a cup of the duality on the right of the coupon, the coupon, and a cap of the
duality on its left. -/
theorem rightTurn_one {X Y : C} (f : X ⟶ Y) :
    rightTurn [X] [Y] f =
      planarLayer [Yᘁ] (cup X) [] [Yᘁ] [Yᘁ, X, Xᘁ] ≫
        planarLayer [Yᘁ] (coupon [X] [Y] f) [Xᘁ] [Yᘁ, X, Xᘁ] [Yᘁ, Y, Xᘁ] ≫
        planarLayer [] (cap Y) [Xᘁ] [Yᘁ, Y, Xᘁ] [Xᘁ] :=
  rfl

/-- A coupon with one strand entering and one strand leaving, turned through 180 degrees to
the left: a cup of the pivotal structure on the left of the coupon, the coupon, and a cap of
the pivotal structure on its right. -/
theorem leftTurn_one {X Y : C} (f : X ⟶ Y) :
    leftTurn [X] [Y] f =
      planarLayer [] (pivotalCup X) [Yᘁ] [Yᘁ] [Xᘁ, X, Yᘁ] ≫
        planarLayer [Xᘁ] (coupon [X] [Y] f) [Yᘁ] [Xᘁ, X, Yᘁ] [Xᘁ, Y, Yᘁ] ≫
        planarLayer [Xᘁ] (pivotalCap Y) [] [Xᘁ, Y, Yᘁ] [Xᘁ] :=
  rfl

/-- A coupon with two strands entering, turned through 180 degrees to the right: the cup of
the first strand, the cup of the second strand inside it, the coupon, and the cap of the
strand that leaves. -/
theorem rightTurn_two {X₁ X₂ Y : C} (f : X₁ ⊗ X₂ ⟶ Y) :
    rightTurn [X₁, X₂] [Y] f =
      planarLayer [Yᘁ] (cup X₁) [] [Yᘁ] [Yᘁ, X₁, X₁ᘁ] ≫
        planarLayer [Yᘁ, X₁] (cup X₂) [X₁ᘁ] [Yᘁ, X₁, X₁ᘁ] [Yᘁ, X₁, X₂, X₂ᘁ, X₁ᘁ] ≫
        planarLayer [Yᘁ] (coupon [X₁, X₂] [Y] f) [X₂ᘁ, X₁ᘁ] [Yᘁ, X₁, X₂, X₂ᘁ, X₁ᘁ]
          [Yᘁ, Y, X₂ᘁ, X₁ᘁ] ≫
        planarLayer [] (cap Y) [X₂ᘁ, X₁ᘁ] [Yᘁ, Y, X₂ᘁ, X₁ᘁ] [X₂ᘁ, X₁ᘁ] :=
  rfl

/-- A coupon with two strands entering, turned through 180 degrees to the left: the cup of
the pivotal structure of the second strand, the cup of the first strand inside it, the coupon,
and the cap of the pivotal structure of the strand that leaves. -/
theorem leftTurn_two {X₁ X₂ Y : C} (f : X₁ ⊗ X₂ ⟶ Y) :
    leftTurn [X₁, X₂] [Y] f =
      planarLayer [] (pivotalCup X₂) [Yᘁ] [Yᘁ] [X₂ᘁ, X₂, Yᘁ] ≫
        planarLayer [X₂ᘁ] (pivotalCup X₁) [X₂, Yᘁ] [X₂ᘁ, X₂, Yᘁ] [X₂ᘁ, X₁ᘁ, X₁, X₂, Yᘁ] ≫
        planarLayer [X₂ᘁ, X₁ᘁ] (coupon [X₁, X₂] [Y] f) [Yᘁ] [X₂ᘁ, X₁ᘁ, X₁, X₂, Yᘁ]
          [X₂ᘁ, X₁ᘁ, Y, Yᘁ] ≫
        planarLayer [X₂ᘁ, X₁ᘁ] (pivotalCap Y) [] [X₂ᘁ, X₁ᘁ, Y, Yᘁ] [X₂ᘁ, X₁ᘁ] :=
  rfl

/-- The turn of a coupon with one strand entering and one strand leaving, as a move between
diagrams cut into layers. -/
theorem planarMove_turn_one {X Y : C} (f : X ⟶ Y) :
    PlanarMove C
      (planarLayer [Yᘁ] (cup X) [] [Yᘁ] [Yᘁ, X, Xᘁ] ≫
        planarLayer [Yᘁ] (coupon [X] [Y] f) [Xᘁ] [Yᘁ, X, Xᘁ] [Yᘁ, Y, Xᘁ] ≫
        planarLayer [] (cap Y) [Xᘁ] [Yᘁ, Y, Xᘁ] [Xᘁ])
      (planarLayer [] (pivotalCup X) [Yᘁ] [Yᘁ] [Xᘁ, X, Yᘁ] ≫
        planarLayer [Xᘁ] (coupon [X] [Y] f) [Yᘁ] [Xᘁ, X, Yᘁ] [Xᘁ, Y, Yᘁ] ≫
        planarLayer [Xᘁ] (pivotalCap Y) [] [Xᘁ, Y, Yᘁ] [Xᘁ]) :=
  PlanarMove.turn [X] [Y] f

/-- The turn of a coupon with one strand entering and one strand leaving: the coupon turned
through 180 degrees to the right, by a cup and a cap of the duality, is isotopic to the coupon
turned through 180 degrees to the left, by a cup and a cap of the pivotal structure. -/
theorem layer_turn_one {X Y : C} (f : X ⟶ Y) :
    layer [Yᘁ] (cup X) [] [Yᘁ] [Yᘁ, X, Xᘁ] ≫
        layer [Yᘁ] (coupon [X] [Y] f) [Xᘁ] [Yᘁ, X, Xᘁ] [Yᘁ, Y, Xᘁ] ≫
        layer [] (cap Y) [Xᘁ] [Yᘁ, Y, Xᘁ] [Xᘁ] =
      layer [] (pivotalCup X) [Yᘁ] [Yᘁ] [Xᘁ, X, Yᘁ] ≫
        layer [Xᘁ] (coupon [X] [Y] f) [Yᘁ] [Xᘁ, X, Yᘁ] [Xᘁ, Y, Yᘁ] ≫
        layer [Xᘁ] (pivotalCap Y) [] [Xᘁ, Y, Yᘁ] [Xᘁ] :=
  Quotient.sound _ (planarMove_turn_one f)

/-- The turn of a coupon with two strands entering: the coupon turned through 180 degrees to
the right, by two cups of the duality, one inside the other, and a cap of the duality, is
isotopic to the coupon turned through 180 degrees to the left, by two cups and a cap of the
pivotal structure. -/
theorem layer_turn_two {X₁ X₂ Y : C} (f : X₁ ⊗ X₂ ⟶ Y) :
    layer [Yᘁ] (cup X₁) [] [Yᘁ] [Yᘁ, X₁, X₁ᘁ] ≫
        layer [Yᘁ, X₁] (cup X₂) [X₁ᘁ] [Yᘁ, X₁, X₁ᘁ] [Yᘁ, X₁, X₂, X₂ᘁ, X₁ᘁ] ≫
        layer [Yᘁ] (coupon [X₁, X₂] [Y] f) [X₂ᘁ, X₁ᘁ] [Yᘁ, X₁, X₂, X₂ᘁ, X₁ᘁ]
          [Yᘁ, Y, X₂ᘁ, X₁ᘁ] ≫
        layer [] (cap Y) [X₂ᘁ, X₁ᘁ] [Yᘁ, Y, X₂ᘁ, X₁ᘁ] [X₂ᘁ, X₁ᘁ] =
      layer [] (pivotalCup X₂) [Yᘁ] [Yᘁ] [X₂ᘁ, X₂, Yᘁ] ≫
        layer [X₂ᘁ] (pivotalCup X₁) [X₂, Yᘁ] [X₂ᘁ, X₂, Yᘁ] [X₂ᘁ, X₁ᘁ, X₁, X₂, Yᘁ] ≫
        layer [X₂ᘁ, X₁ᘁ] (coupon [X₁, X₂] [Y] f) [Yᘁ] [X₂ᘁ, X₁ᘁ, X₁, X₂, Yᘁ]
          [X₂ᘁ, X₁ᘁ, Y, Yᘁ] ≫
        layer [X₂ᘁ, X₁ᘁ] (pivotalCap Y) [] [X₂ᘁ, X₁ᘁ, Y, Yᘁ] [X₂ᘁ, X₁ᘁ] :=
  Quotient.sound _ (PlanarMove.turn [X₁, X₂] [Y] f)

/-- A circular coupon is the rectangular coupon of the same morphism with no strand
entering. -/
theorem layer_circ_eq_coupon (a : List C) (φ : 𝟙_ C ⟶ rowObj a) :
    layer [] (circ a φ) [] [] (a ++ []) = layer [] (coupon [] a φ) [] [] (a ++ []) :=
  Quotient.sound _ (PlanarMove.circ_coupon a φ)

/-- A coupon turned through 360 degrees.  The strand that enters the coupon of `f` winds once
around it: it starts on the left, passes over the coupon, enters it from below, leaves it
above, passes under it and ends on the right. -/
def fullTurn {X Y : C} (f : X ⟶ Y) : row [X] ⟶ row [Y] :=
  layer [X] (pivotalCup Y) [] [X] [X, Yᘁ, Y] ≫
    layer [X, Yᘁ] (cup X) [Y] [X, Yᘁ, Y] [X, Yᘁ, X, Xᘁ, Y] ≫
    layer [X, Yᘁ] (coupon [X] [Y] f) [Xᘁ, Y] [X, Yᘁ, X, Xᘁ, Y] [X, Yᘁ, Y, Xᘁ, Y] ≫
    layer [X] (cap Y) [Xᘁ, Y] [X, Yᘁ, Y, Xᘁ, Y] [X, Xᘁ, Y] ≫
    layer [] (pivotalCap X) [Y] [X, Xᘁ, Y] [Y]

/-- A derived move: a coupon turned through 360 degrees is isotopic to the coupon.  The turn
to the right is a turn to the left, the coupon changes heights with the arcs, and two zigzags
of the pivotal structure are left. -/
theorem layer_fullTurn {X Y : C} (f : X ⟶ Y) :
    fullTurn f = layer [] (coupon [X] [Y] f) [] [X] [Y] := by
  unfold fullTurn
  have hturn : layer [X, Yᘁ] (cup X) [Y] [X, Yᘁ, Y] [X, Yᘁ, X, Xᘁ, Y] ≫
      layer [X, Yᘁ] (coupon [X] [Y] f) [Xᘁ, Y] [X, Yᘁ, X, Xᘁ, Y] [X, Yᘁ, Y, Xᘁ, Y] ≫
      layer [X] (cap Y) [Xᘁ, Y] [X, Yᘁ, Y, Xᘁ, Y] [X, Xᘁ, Y] =
      layer [X] (pivotalCup X) [Yᘁ, Y] [X, Yᘁ, Y] [X, Xᘁ, X, Yᘁ, Y] ≫
        layer [X, Xᘁ] (coupon [X] [Y] f) [Yᘁ, Y] [X, Xᘁ, X, Yᘁ, Y] [X, Xᘁ, Y, Yᘁ, Y] ≫
        layer [X, Xᘁ] (pivotalCap Y) [Y] [X, Xᘁ, Y, Yᘁ, Y] [X, Xᘁ, Y] :=
    Quotient.sound _
      (PlanarMove.leftStrands [X] (PlanarMove.rightStrands [Y] (planarMove_turn_one f)))
  have hex1 : layer [X] (pivotalCup X) [] [X] [X, Xᘁ, X] ≫
      layer [X, Xᘁ, X] (pivotalCup Y) [] [X, Xᘁ, X] [X, Xᘁ, X, Yᘁ, Y] =
      layer [X] (pivotalCup Y) [] [X] [X, Yᘁ, Y] ≫
        layer [X] (pivotalCup X) [Yᘁ, Y] [X, Yᘁ, Y] [X, Xᘁ, X, Yᘁ, Y] :=
    Quotient.sound _ (PlanarMove.exchange
      (planarLayer [X] (pivotalCup X) [] [X] [X, Xᘁ, X] rfl rfl)
      (planarLayer [] (pivotalCup Y) [] [] [Yᘁ, Y] rfl rfl))
  have hex2 : layer [X, Xᘁ] (coupon [X] [Y] f) [] [X, Xᘁ, X] [X, Xᘁ, Y] ≫
      layer [X, Xᘁ, Y] (pivotalCup Y) [] [X, Xᘁ, Y] [X, Xᘁ, Y, Yᘁ, Y] =
      layer [X, Xᘁ, X] (pivotalCup Y) [] [X, Xᘁ, X] [X, Xᘁ, X, Yᘁ, Y] ≫
        layer [X, Xᘁ] (coupon [X] [Y] f) [Yᘁ, Y] [X, Xᘁ, X, Yᘁ, Y] [X, Xᘁ, Y, Yᘁ, Y] :=
    Quotient.sound _ (PlanarMove.exchange
      (planarLayer [X, Xᘁ] (coupon [X] [Y] f) [] [X, Xᘁ, X] [X, Xᘁ, Y] rfl rfl)
      (planarLayer [] (pivotalCup Y) [] [] [Yᘁ, Y] rfl rfl))
  have hzY : layer [X, Xᘁ, Y] (pivotalCup Y) [] [X, Xᘁ, Y] [X, Xᘁ, Y, Yᘁ, Y] ≫
      layer [X, Xᘁ] (pivotalCap Y) [Y] [X, Xᘁ, Y, Yᘁ, Y] [X, Xᘁ, Y] = 𝟙 (row [X, Xᘁ, Y]) :=
    Quotient.sound _ (PlanarMove.leftStrands [X, Xᘁ] (PlanarMove.pivotalZigzag Y))
  have hex3 : layer [] (pivotalCap X) [X] [X, Xᘁ, X] [X] ≫
      layer [] (coupon [X] [Y] f) [] [X] [Y] =
      layer [X, Xᘁ] (coupon [X] [Y] f) [] [X, Xᘁ, X] [X, Xᘁ, Y] ≫
        layer [] (pivotalCap X) [Y] [X, Xᘁ, Y] [Y] :=
    Quotient.sound _ (PlanarMove.exchange
      (planarLayer [] (pivotalCap X) [] [X, Xᘁ] [] rfl rfl)
      (planarLayer [] (coupon [X] [Y] f) [] [X] [Y] rfl rfl))
  rw [reassoc_of% hturn, ← reassoc_of% hex1, ← reassoc_of% hex2, reassoc_of% hzY, ← hex3,
    reassoc_of% (layer_pivotalZigzag X)]

/-! ### Diagrams which are not isotopic -/

/-- The number of coupons of a piece. -/
def coupons : PlanarPiece C → ℕ
  | .inl _ => 1
  | .inr _ => 0

/-- The number of coupons of a diagram cut into layers. -/
def couponCount {a : Rows (PlanarPiece.dom (C := C)) PlanarPiece.cod} :
    ∀ {b : Rows (PlanarPiece.dom (C := C)) PlanarPiece.cod}, Quiver.Path a b → ℕ
  | _, .nil => 0
  | _, .cons d l => couponCount d + coupons l.1.2.1

/-- The number of coupons of a diagram below a diagram is the sum of their numbers of
coupons. -/
theorem couponCount_comp {a b c : Paths (Rows (PlanarPiece.dom (C := C)) PlanarPiece.cod)}
    (d : a ⟶ b) (e : b ⟶ c) : couponCount (d ≫ e) = couponCount d + couponCount e := by
  induction e with
  | nil => rfl
  | cons e l ih => exact (congrArg (· + coupons l.1.2.1) ih).trans (Nat.add_assoc _ _ _)

/-- Strands on the left of a diagram do not change its number of coupons. -/
theorem couponCount_leftStrands (p : List C)
    {a b : Paths (Rows (PlanarPiece.dom (C := C)) PlanarPiece.cod)} (d : a ⟶ b) :
    couponCount ((leftStrands p).map d) = couponCount d := by
  induction d with
  | nil => rfl
  | cons d l ih => exact (couponCount_comp _ _).trans (congrArg₂ (· + ·) ih (Nat.zero_add _))

/-- Strands on the right of a diagram do not change its number of coupons. -/
theorem couponCount_rightStrands (q : List C)
    {a b : Paths (Rows (PlanarPiece.dom (C := C)) PlanarPiece.cod)} (d : a ⟶ b) :
    couponCount ((rightStrands q).map d) = couponCount d := by
  induction d with
  | nil => rfl
  | cons d l ih => exact (couponCount_comp _ _).trans (congrArg₂ (· + ·) ih (Nat.zero_add _))

/-- A row written in another way is a diagram with no coupon. -/
theorem couponCount_eqToHom {a b : Paths (Rows (PlanarPiece.dom (C := C)) PlanarPiece.cod)}
    (h : a = b) : couponCount (eqToHom h) = 0 := by
  cases h
  rfl

/-- One layer has the coupons of its piece. -/
theorem couponCount_planarLayer (p : List C) (x : PlanarPiece C) (q : List C) (a b : List C)
    (ha : p ++ (x.dom ++ q) = a) (hb : p ++ (x.cod ++ q) = b) :
    couponCount (planarLayer p x q a b ha hb) = coupons x :=
  Nat.zero_add _

/-- A diagram with no coupon below a diagram with no coupon has no coupon. -/
theorem couponCount_comp_eq_zero {a b c : Paths (Rows (PlanarPiece.dom (C := C)) PlanarPiece.cod)}
    (d : a ⟶ b) (e : b ⟶ c) (hd : couponCount d = 0) (he : couponCount e = 0) :
    couponCount (d ≫ e) = 0 :=
  (couponCount_comp d e).trans ((congrArg₂ (· + ·) hd he).trans (Nat.add_zero 0))

/-- The cups of the duality for the strands of a row have no coupon. -/
theorem couponCount_rowCups : ∀ a : List C, couponCount (rowCups a) = 0
  | [] => rfl
  | _ :: a =>
    couponCount_comp_eq_zero _ _ (couponCount_planarLayer _ _ _ _ _ _ _)
      (couponCount_comp_eq_zero _ _
        ((couponCount_leftStrands _ _).trans
          ((couponCount_rightStrands _ _).trans (couponCount_rowCups a)))
        (couponCount_eqToHom _))

/-- The caps of the duality for the strands of a row have no coupon. -/
theorem couponCount_rowCaps : ∀ b : List C, couponCount (rowCaps b) = 0
  | [] => rfl
  | _ :: b =>
    couponCount_comp_eq_zero _ _ (couponCount_planarLayer _ _ _ _ _ _ _) (couponCount_rowCaps b)

/-- The cups of the pivotal structure for the strands of a row have no coupon. -/
theorem couponCount_rowPivotalCups : ∀ a : List C, couponCount (rowPivotalCups a) = 0
  | [] => rfl
  | _ :: a =>
    couponCount_comp_eq_zero _ _ (couponCount_rowPivotalCups a)
      (couponCount_planarLayer _ _ _ _ _ _ _)

/-- The caps of the pivotal structure for the strands of a row have no coupon. -/
theorem couponCount_rowPivotalCaps : ∀ b : List C, couponCount (rowPivotalCaps b) = 0
  | [] => rfl
  | _ :: b =>
    couponCount_comp_eq_zero _ _ (couponCount_eqToHom _)
      (couponCount_comp_eq_zero _ _
        ((couponCount_leftStrands _ _).trans
          ((couponCount_rightStrands _ _).trans (couponCount_rowPivotalCaps b)))
        (couponCount_planarLayer _ _ _ _ _ _ _))

/-- A coupon turned through 180 degrees to the right is a diagram with one coupon. -/
theorem couponCount_rightTurn (a b : List C) (f : rowObj a ⟶ rowObj b) :
    couponCount (rightTurn a b f) = 1 :=
  (couponCount_comp _ _).trans <| (congrArg₂ (· + ·) (couponCount_eqToHom _) <|
    (couponCount_comp _ _).trans <| congrArg₂ (· + ·)
      ((couponCount_leftStrands _ _).trans (couponCount_rowCups a)) <|
    (couponCount_comp _ _).trans <| congrArg₂ (· + ·) (couponCount_planarLayer _ _ _ _ _ _ _)
      ((couponCount_rightStrands _ _).trans (couponCount_rowCaps b))).trans rfl

/-- A coupon turned through 180 degrees to the left is a diagram with one coupon. -/
theorem couponCount_leftTurn (a b : List C) (f : rowObj a ⟶ rowObj b) :
    couponCount (leftTurn a b f) = 1 :=
  (couponCount_comp _ _).trans <| (congrArg₂ (· + ·)
      ((couponCount_rightStrands _ _).trans (couponCount_rowPivotalCups a)) <|
    (couponCount_comp _ _).trans <| congrArg₂ (· + ·) (couponCount_planarLayer _ _ _ _ _ _ _) <|
    (couponCount_comp _ _).trans <| congrArg₂ (· + ·)
      ((couponCount_leftStrands _ _).trans (couponCount_rowPivotalCaps b))
      (couponCount_eqToHom _)).trans rfl

/-- The relation between the diagrams with the same number of coupons contains the moves of
isotopy. -/
theorem containsPlanarMoves_couponCount_eq :
    ContainsPlanarMoves C fun _ _ d e => couponCount d = couponCount e :=
  ⟨fun p _ _ d e ih =>
      (couponCount_leftStrands p d).trans (ih.trans (couponCount_leftStrands p e).symm),
    fun q _ _ d e ih =>
      (couponCount_rightStrands q d).trans (ih.trans (couponCount_rightStrands q e).symm),
    fun _ _ _ _ d e => (couponCount_comp _ _).trans
      ((congrArg₂ (· + ·) (couponCount_rightStrands _ d) (couponCount_leftStrands _ e)).trans
        ((Nat.add_comm _ _).trans
          ((congrArg₂ (· + ·) (couponCount_leftStrands _ e)
            (couponCount_rightStrands _ d)).symm.trans (couponCount_comp _ _).symm))),
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun a b f => (couponCount_rightTurn a b f).trans (couponCount_leftTurn a b f).symm,
    fun _ _ => rfl⟩

/-- The number of coupons of a diagram up to isotopy. -/
def couponNumber {a b : Quotient (PlanarMove C)} (d : a ⟶ b) : ℕ :=
  Quot.lift couponCount
    (fun _ _ h => by
      cases h with
      | intro _ _ f m₁ m₂ g h =>
        rw [couponCount_comp, couponCount_comp, couponCount_comp, couponCount_comp,
          h _ containsPlanarMoves_couponCount_eq])
    d

/-- Diagrams up to isotopy are not morphisms: two coupons, one below the other, have two
coupons, and they are not isotopic to the coupon of the composite, which denotes the same
morphism. -/
theorem layer_coupon_coupon_ne {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    couponNumber (layer [] (coupon [X] [Y] f) [] [X] [Y] ≫
        layer [] (coupon [Y] [Z] g) [] [Y] [Z]) = 2 ∧
      layer [] (coupon [X] [Y] f) [] [X] [Y] ≫ layer [] (coupon [Y] [Z] g) [] [Y] [Z] ≠
        layer [] (coupon [X] [Z] (f ≫ g)) [] [X] [Z] :=
  ⟨rfl, fun h => absurd (show (2 : ℕ) = 1 from congrArg couponNumber h) (by decide)⟩

variable [PivotalCategoryB C]

/-- The calculus sends a row to the tensor product of its labels. -/
@[simp]
theorem planarCalculus_obj (a : List C) : (planarCalculus C).obj (row a) = rowObj a :=
  rfl

/-- The calculus sends a diagram of one layer to the value of the layer. -/
theorem planarCalculus_map_layer (p : List C) (x : PlanarPiece C) (q : List C) :
    (planarCalculus C).map (layer p x q _ _ rfl rfl) = layerValue PlanarPiece.value (p, x, q) :=
  value_map_planarLayer p x q

/-! ### The pieces -/

/-- A rectangular coupon denotes its morphism. -/
theorem planarCalculus_map_coupon {A₁ A₂ B : C} (f : A₁ ⊗ A₂ ⟶ B) :
    (planarCalculus C).map (layer [] (coupon [A₁, A₂] [B] f) [] [A₁, A₂] [B]) = f := by
  repeat erw [planarCalculus_map_layer]
  simp [layerValue, PlanarPiece.value, coupon, rowAppend, rowObj, PlanarPiece.dom,
    PlanarPiece.cod]

/-- The cap of the duality of `V`, with ends labelled `Vᘁ` and `V`, denotes the evaluation
`Vᘁ ⊗ V ⟶ 𝟙`. -/
theorem planarCalculus_map_cap (V : C) :
    (planarCalculus C).map (layer [] (cap V) [] [Vᘁ, V] []) = ε_ V Vᘁ := by
  repeat erw [planarCalculus_map_layer]
  simp [layerValue, PlanarPiece.value, cap, rowAppend, rowObj, PlanarPiece.dom, PlanarPiece.cod]
  monoidal

/-- The cup of the duality of `V`, with ends labelled `V` and `Vᘁ`, denotes the coevaluation
`𝟙 ⟶ V ⊗ Vᘁ`. -/
theorem planarCalculus_map_cup (V : C) :
    (planarCalculus C).map (layer [] (cup V) [] [] [V, Vᘁ]) = η_ V Vᘁ := by
  repeat erw [planarCalculus_map_layer]
  simp [layerValue, PlanarPiece.value, cup, rowAppend, rowObj, PlanarPiece.dom, PlanarPiece.cod]
  monoidal

/-- The cap of the pivotal structure, with ends labelled `V` and `Vᘁ`, denotes the evaluation
of `Vᘁ` after the pivotal isomorphism `V ≅ Vᘁᘁ`. -/
theorem planarCalculus_map_pivotalCap (V : C) :
    (planarCalculus C).map (layer [] (pivotalCap V) [] [V, Vᘁ] []) =
      (pivotalIso V).hom ▷ Vᘁ ≫ ε_ Vᘁ Vᘁᘁ := by
  repeat erw [planarCalculus_map_layer]
  simp [layerValue, PlanarPiece.value, pivotalCap, rowAppend, rowObj, PlanarPiece.dom,
    PlanarPiece.cod]
  monoidal

/-- The cup of the pivotal structure, with ends labelled `Vᘁ` and `V`, denotes the
coevaluation of `Vᘁ` followed by the inverse of the pivotal isomorphism `V ≅ Vᘁᘁ`. -/
theorem planarCalculus_map_pivotalCup (V : C) :
    (planarCalculus C).map (layer [] (pivotalCup V) [] [] [Vᘁ, V]) =
      η_ Vᘁ Vᘁᘁ ≫ Vᘁ ◁ (pivotalIso V).inv := by
  repeat erw [planarCalculus_map_layer]
  simp [layerValue, PlanarPiece.value, pivotalCup, rowAppend, rowObj, PlanarPiece.dom,
    PlanarPiece.cod]
  monoidal

/-- A circular coupon denotes its morphism. -/
theorem planarCalculus_map_circ {V₁ V₂ : C} (φ : 𝟙_ C ⟶ V₁ ⊗ V₂) :
    (planarCalculus C).map (layer [] (circ [V₁, V₂] φ) [] [] [V₁, V₂]) = φ := by
  repeat erw [planarCalculus_map_layer]
  simp [layerValue, PlanarPiece.value, circ, rowAppend, rowObj, PlanarPiece.dom,
    PlanarPiece.cod]
  monoidal

/-- A circular coupon is read as the rectangular coupon of the same morphism with no strand
entering. -/
theorem planarCalculus_map_circ_eq_coupon (a : List C) (φ : 𝟙_ C ⟶ rowObj a) :
    (planarCalculus C).map (layer [] (circ a φ) [] [] (a ++ [])) =
      (planarCalculus C).map (layer [] (coupon [] a φ) [] [] (a ++ [])) :=
  rfl

/-! ### Diagrams -/

/-- A vertical strand labelled `V` denotes the identity of `V`. -/
theorem planarCalculus_map_strand (V : C) :
    (planarCalculus C).map (𝟙 (row [V])) = 𝟙 V :=
  Functor.map_id _ _

/-- Placing a diagram above another denotes composition, the lower diagram first. -/
theorem planarCalculus_map_stack {a b c : List C} (d : row a ⟶ row b) (e : row b ⟶ row c) :
    (planarCalculus C).map (d ≫ e) = (planarCalculus C).map d ≫ (planarCalculus C).map e :=
  Functor.map_comp _ _ _

/-- Vertical strands beside a piece denote the tensor product with identities, the left factor
first: a coupon of `f` with the strand of `W` on its left and the strand of `Z` on its right
denotes `W ⊗ f ⊗ Z`. -/
theorem planarCalculus_map_coupon_between {X Y : C} (W Z : C) (f : X ⟶ Y) :
    (planarCalculus C).map (layer [W] (coupon [X] [Y] f) [Z] [W, X, Z] [W, Y, Z]) =
      W ◁ f ▷ Z := by
  repeat erw [planarCalculus_map_layer]
  simp [layerValue, PlanarPiece.value, coupon, rowAppend, rowObj, PlanarPiece.dom,
    PlanarPiece.cod]

/-- Two coupons side by side denote the tensor product of their morphisms, in whichever order
the two coupons are drawn. -/
theorem planarCalculus_map_coupon_beside {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    (planarCalculus C).map (layer [] (coupon [X] [X'] f) [Y] [X, Y] [X', Y] ≫
        layer [X'] (coupon [Y] [Y'] g) [] [X', Y] [X', Y']) = f ⊗ₘ g ∧
      (planarCalculus C).map (layer [X] (coupon [Y] [Y'] g) [] [X, Y] [X, Y'] ≫
        layer [] (coupon [X] [X'] f) [Y'] [X, Y'] [X', Y']) = f ⊗ₘ g := by
  constructor
  · simp only [Functor.map_comp]
    repeat erw [planarCalculus_map_layer]
    simp [layerValue, PlanarPiece.value, coupon, rowAppend, rowObj, PlanarPiece.dom,
      PlanarPiece.cod, MonoidalCategory.tensorHom_def]
  · simp only [Functor.map_comp]
    repeat erw [planarCalculus_map_layer]
    simp [layerValue, PlanarPiece.value, coupon, rowAppend, rowObj, PlanarPiece.dom,
      PlanarPiece.cod, MonoidalCategory.tensorHom_def']

/-! ### Isotopies of the plane -/

/-- A zigzag of the duality: a strand labelled `V` with a cup on its left and a cap on its
right is a straight strand. -/
theorem planarCalculus_map_zigzag (V : C) :
    (planarCalculus C).map (layer [] (cup V) [V] [V] [V, Vᘁ, V] ≫
        layer [V] (cap V) [] [V, Vᘁ, V] [V]) =
      (planarCalculus C).map (𝟙 (row [V])) := by
  simp only [Functor.map_comp, Functor.map_id]
  repeat erw [planarCalculus_map_layer]
  simp [layerValue, PlanarPiece.value, cap, cup, rowAppend, rowObj, PlanarPiece.dom,
    PlanarPiece.cod]

/-- A zigzag of the duality on a strand labelled `Vᘁ`, with a cup on its right and a cap on
its left. -/
theorem planarCalculus_map_zigzag_dual (V : C) :
    (planarCalculus C).map (layer [Vᘁ] (cup V) [] [Vᘁ] [Vᘁ, V, Vᘁ] ≫
        layer [] (cap V) [Vᘁ] [Vᘁ, V, Vᘁ] [Vᘁ]) =
      (planarCalculus C).map (𝟙 (row [Vᘁ])) := by
  simp only [Functor.map_comp, Functor.map_id]
  repeat erw [planarCalculus_map_layer]
  simp [layerValue, PlanarPiece.value, cap, cup, rowAppend, rowObj, PlanarPiece.dom,
    PlanarPiece.cod]

/-- A zigzag of the pivotal structure: a strand labelled `V` with a cup of the pivotal
structure on its right and a cap of the pivotal structure on its left is a straight strand. -/
theorem planarCalculus_map_pivotalZigzag (V : C) :
    (planarCalculus C).map (layer [V] (pivotalCup V) [] [V] [V, Vᘁ, V] ≫
        layer [] (pivotalCap V) [V] [V, Vᘁ, V] [V]) =
      (planarCalculus C).map (𝟙 (row [V])) := by
  simp only [Functor.map_comp, Functor.map_id]
  repeat erw [planarCalculus_map_layer]
  simp [layerValue, PlanarPiece.value, pivotalCap, pivotalCup, rowAppend, rowObj,
    PlanarPiece.dom, PlanarPiece.cod]
  have h := @ExactPairing.coevaluation_evaluation C _ _ (Vᘁ) V (leftDualPairing V)
  rw [leftDualPairing_coevaluation, leftDualPairing_evaluation] at h
  simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc] at h
  rw [reassoc_of% h]
  simp

/-- A zigzag of the pivotal structure on a strand labelled `Vᘁ`. -/
theorem planarCalculus_map_pivotalZigzag_dual (V : C) :
    (planarCalculus C).map (layer [] (pivotalCup V) [Vᘁ] [Vᘁ] [Vᘁ, V, Vᘁ] ≫
        layer [Vᘁ] (pivotalCap V) [] [Vᘁ, V, Vᘁ] [Vᘁ]) =
      (planarCalculus C).map (𝟙 (row [Vᘁ])) := by
  simp only [Functor.map_comp, Functor.map_id]
  repeat erw [planarCalculus_map_layer]
  simp [layerValue, PlanarPiece.value, pivotalCap, pivotalCup, rowAppend, rowObj,
    PlanarPiece.dom, PlanarPiece.cod]

/-- A coupon turned through 180 degrees to the right, by a cup on its right and a cap on its
left, denotes the dual morphism. -/
theorem planarCalculus_map_turn {X Y : C} (f : X ⟶ Y) :
    (planarCalculus C).map (layer [Yᘁ] (cup X) [] [Yᘁ] [Yᘁ, X, Xᘁ] ≫
        layer [Yᘁ] (coupon [X] [Y] f) [Xᘁ] [Yᘁ, X, Xᘁ] [Yᘁ, Y, Xᘁ] ≫
        layer [] (cap Y) [Xᘁ] [Yᘁ, Y, Xᘁ] [Xᘁ]) = fᘁ := by
  simp only [Functor.map_comp]
  repeat erw [planarCalculus_map_layer]
  simp [layerValue, PlanarPiece.value, cap, cup, coupon, rowAppend, rowObj, PlanarPiece.dom,
    PlanarPiece.cod]
  rfl

/-- A coupon turned through 180 degrees to the left, by a cup of the pivotal structure on its
left and a cap of the pivotal structure on its right, denotes the dual morphism as well. -/
theorem planarCalculus_map_pivotalTurn {X Y : C} (f : X ⟶ Y) :
    (planarCalculus C).map (layer [] (pivotalCup X) [Yᘁ] [Yᘁ] [Xᘁ, X, Yᘁ] ≫
        layer [Xᘁ] (coupon [X] [Y] f) [Yᘁ] [Xᘁ, X, Yᘁ] [Xᘁ, Y, Yᘁ] ≫
        layer [Xᘁ] (pivotalCap Y) [] [Xᘁ, Y, Yᘁ] [Xᘁ]) = fᘁ := by
  simp only [Functor.map_comp]
  repeat erw [planarCalculus_map_layer]
  simp [layerValue, PlanarPiece.value, pivotalCap, pivotalCup, coupon, rowAppend, rowObj,
    PlanarPiece.dom, PlanarPiece.cod]
  have h := matesAgree f
  dsimp only [Pivotal.MatesAgree, Pivotal.rightMate, Pivotal.leftMate] at h
  rw [leftDualPairing_coevaluation, leftDualPairing_evaluation] at h
  refine Eq.trans ?_ h.symm
  monoidal

/-- The turn of a coupon: a coupon turned through 180 degrees to the right is isotopic to the
coupon turned through 180 degrees to the left, whatever the strands that enter it and that
leave it, and the two diagrams denote the same morphism. -/
theorem layer_turn (a b : List C) (f : rowObj a ⟶ rowObj b) :
    (Quotient.functor (PlanarMove C)).map (rightTurn a b f) =
        (Quotient.functor (PlanarMove C)).map (leftTurn a b f) ∧
      (planarCalculus C).map ((Quotient.functor (PlanarMove C)).map (rightTurn a b f)) =
        (planarCalculus C).map ((Quotient.functor (PlanarMove C)).map (leftTurn a b f)) :=
  have h : (Quotient.functor (PlanarMove C)).map (rightTurn a b f) =
      (Quotient.functor (PlanarMove C)).map (leftTurn a b f) :=
    Quotient.sound _ (PlanarMove.turn a b f)
  ⟨h, congrArg _ h⟩

/-- A coupon turned through 360 degrees is isotopic to the coupon, and it denotes the morphism
of the coupon. -/
theorem planarCalculus_map_fullTurn {X Y : C} (f : X ⟶ Y) :
    fullTurn f = layer [] (coupon [X] [Y] f) [] [X] [Y] ∧
      (planarCalculus C).map (fullTurn f) = f :=
  ⟨layer_fullTurn f, (congrArg _ (layer_fullTurn f)).trans
    ((planarCalculus_map_layer [] (coupon [X] [Y] f) []).trans (by
      simp [layerValue, PlanarPiece.value, coupon, rowAppend, rowObj, PlanarPiece.dom,
        PlanarPiece.cod]))⟩

/-! ### Closed diagrams -/

/-- A coupon closed on the right, by a cup of the duality below and a cap of the pivotal
structure above, denotes the right trace of its morphism. -/
theorem planarCalculus_map_closeRight {V : C} (f : V ⟶ V) :
    (planarCalculus C).map (layer [] (cup V) [] [] [V, Vᘁ] ≫
        layer [] (coupon [V] [V] f) [Vᘁ] [V, Vᘁ] [V, Vᘁ] ≫
        layer [] (pivotalCap V) [] [V, Vᘁ] []) = rightTrace f := by
  simp only [Functor.map_comp]
  repeat erw [planarCalculus_map_layer]
  simp [layerValue, PlanarPiece.value, pivotalCap, cup, coupon, rowAppend, rowObj,
    PlanarPiece.dom, PlanarPiece.cod, rightTrace]
  monoidal

/-- A coupon closed on the left, by a cup of the pivotal structure below and a cap of the
duality above, denotes the left trace of its morphism. -/
theorem planarCalculus_map_closeLeft {V : C} (f : V ⟶ V) :
    (planarCalculus C).map (layer [] (pivotalCup V) [] [] [Vᘁ, V] ≫
        layer [Vᘁ] (coupon [V] [V] f) [] [Vᘁ, V] [Vᘁ, V] ≫
        layer [] (cap V) [] [Vᘁ, V] []) = leftTrace f := by
  simp only [Functor.map_comp]
  repeat erw [planarCalculus_map_layer]
  simp [layerValue, PlanarPiece.value, cap, pivotalCup, coupon, rowAppend, rowObj,
    PlanarPiece.dom, PlanarPiece.cod, leftTrace]
  monoidal

/-- In a spherical category a coupon closed on the left and the same coupon closed on the
right denote the same morphism. -/
theorem planarCalculus_map_closeLeft_eq_closeRight [IsSpherical C] {V : C} (f : V ⟶ V) :
    (planarCalculus C).map (layer [] (pivotalCup V) [] [] [Vᘁ, V] ≫
        layer [Vᘁ] (coupon [V] [V] f) [] [Vᘁ, V] [Vᘁ, V] ≫
        layer [] (cap V) [] [Vᘁ, V] []) =
      (planarCalculus C).map (layer [] (cup V) [] [] [V, Vᘁ] ≫
        layer [] (coupon [V] [V] f) [Vᘁ] [V, Vᘁ] [V, Vᘁ] ≫
        layer [] (pivotalCap V) [] [V, Vᘁ] []) :=
  (planarCalculus_map_closeLeft f).trans
    ((IsSpherical.leftTrace_eq_rightTrace f).trans (planarCalculus_map_closeRight f).symm)

/-! ### Graded lines -/

section Model

open TensorCat

/-- The graded lines: the pointed category of the trivial bicharacter of the integers over the
rational numbers.  The categories `TensorCat.SignLines` and `TensorCat.TwoPowLines` are copies
of it, each with one pivotal structure. -/
abbrev Lines : Type :=
  Pointed (Pointed.trivialBicharacter ℚ ℤ)

/-- The line of degree `n`. -/
def line (n : ℤ) : Lines :=
  ⟨n⟩

/-- The degrees of the lines of degrees `n` and `-n` add up to the degree of the unit object. -/
theorem deg_tensorUnit_eq (n : ℤ) : (𝟙_ Lines).deg = (line n ⊗ line (-n)).deg := by
  simp [line]

/-! #### The sign pivotal structure -/

/-- The zigzag of the strand of the line of degree `n`. -/
def zigzagLine (n : ℤ) : row [SignLines.obj n] ⟶ row [SignLines.obj n] :=
  layer [] (cup (SignLines.obj n)) [SignLines.obj n] [SignLines.obj n]
      [SignLines.obj n, (SignLines.obj n)ᘁ, SignLines.obj n] ≫
    layer [SignLines.obj n] (cap (SignLines.obj n)) []
      [SignLines.obj n, (SignLines.obj n)ᘁ, SignLines.obj n] [SignLines.obj n]

/-- The coupon of the number `c` on the strand of the line of degree `n`. -/
def couponLine (n : ℤ) (c : ℚ) : row [SignLines.obj n] ⟶ row [SignLines.obj n] :=
  layer [] (coupon [SignLines.obj n] [SignLines.obj n] (Pointed.ofScalar c rfl)) []
    [SignLines.obj n] [SignLines.obj n]

/-- The coupon of the composite of the numbers `2` and `3` on the strand of the line of degree
`n`. -/
def productLine (n : ℤ) : row [SignLines.obj n] ⟶ row [SignLines.obj n] :=
  layer [] (coupon [SignLines.obj n] [SignLines.obj n]
    (Pointed.ofScalar 2 rfl ≫ Pointed.ofScalar 3 rfl)) [] [SignLines.obj n] [SignLines.obj n]

/-- The coupon of the number `c` on the strand of the line of degree `n`, turned through 360
degrees. -/
def fullTurnLine (n : ℤ) (c : ℚ) : row [SignLines.obj n] ⟶ row [SignLines.obj n] :=
  fullTurn (X := SignLines.obj n) (Y := SignLines.obj n) (Pointed.ofScalar c rfl)

/-- The coupon of the number `c`, with the strands of the lines of degrees `1` and `2` entering
and the strand of the line of degree `3` leaving, turned through 180 degrees to the right: two
cups of the duality, one inside the other, the coupon, and a cap of the duality. -/
def rightTurnLine (c : ℚ) :
    row [(SignLines.obj 3)ᘁ] ⟶ row [(SignLines.obj 2)ᘁ, (SignLines.obj 1)ᘁ] :=
  layer [(SignLines.obj 3)ᘁ] (cup (SignLines.obj 1)) [] [(SignLines.obj 3)ᘁ]
      [(SignLines.obj 3)ᘁ, SignLines.obj 1, (SignLines.obj 1)ᘁ] ≫
    layer [(SignLines.obj 3)ᘁ, SignLines.obj 1] (cup (SignLines.obj 2)) [(SignLines.obj 1)ᘁ]
      [(SignLines.obj 3)ᘁ, SignLines.obj 1, (SignLines.obj 1)ᘁ]
      [(SignLines.obj 3)ᘁ, SignLines.obj 1, SignLines.obj 2, (SignLines.obj 2)ᘁ,
        (SignLines.obj 1)ᘁ] ≫
    layer [(SignLines.obj 3)ᘁ]
      (coupon [SignLines.obj 1, SignLines.obj 2] [SignLines.obj 3] (Pointed.ofScalar c rfl))
      [(SignLines.obj 2)ᘁ, (SignLines.obj 1)ᘁ]
      [(SignLines.obj 3)ᘁ, SignLines.obj 1, SignLines.obj 2, (SignLines.obj 2)ᘁ,
        (SignLines.obj 1)ᘁ]
      [(SignLines.obj 3)ᘁ, SignLines.obj 3, (SignLines.obj 2)ᘁ, (SignLines.obj 1)ᘁ] ≫
    layer [] (cap (SignLines.obj 3)) [(SignLines.obj 2)ᘁ, (SignLines.obj 1)ᘁ]
      [(SignLines.obj 3)ᘁ, SignLines.obj 3, (SignLines.obj 2)ᘁ, (SignLines.obj 1)ᘁ]
      [(SignLines.obj 2)ᘁ, (SignLines.obj 1)ᘁ]

/-- The same coupon turned through 180 degrees to the left: two cups of the pivotal structure,
the coupon, and a cap of the pivotal structure. -/
def leftTurnLine (c : ℚ) :
    row [(SignLines.obj 3)ᘁ] ⟶ row [(SignLines.obj 2)ᘁ, (SignLines.obj 1)ᘁ] :=
  layer [] (pivotalCup (SignLines.obj 2)) [(SignLines.obj 3)ᘁ] [(SignLines.obj 3)ᘁ]
      [(SignLines.obj 2)ᘁ, SignLines.obj 2, (SignLines.obj 3)ᘁ] ≫
    layer [(SignLines.obj 2)ᘁ] (pivotalCup (SignLines.obj 1))
      [SignLines.obj 2, (SignLines.obj 3)ᘁ]
      [(SignLines.obj 2)ᘁ, SignLines.obj 2, (SignLines.obj 3)ᘁ]
      [(SignLines.obj 2)ᘁ, (SignLines.obj 1)ᘁ, SignLines.obj 1, SignLines.obj 2,
        (SignLines.obj 3)ᘁ] ≫
    layer [(SignLines.obj 2)ᘁ, (SignLines.obj 1)ᘁ]
      (coupon [SignLines.obj 1, SignLines.obj 2] [SignLines.obj 3] (Pointed.ofScalar c rfl))
      [(SignLines.obj 3)ᘁ]
      [(SignLines.obj 2)ᘁ, (SignLines.obj 1)ᘁ, SignLines.obj 1, SignLines.obj 2,
        (SignLines.obj 3)ᘁ]
      [(SignLines.obj 2)ᘁ, (SignLines.obj 1)ᘁ, SignLines.obj 3, (SignLines.obj 3)ᘁ] ≫
    layer [(SignLines.obj 2)ᘁ, (SignLines.obj 1)ᘁ] (pivotalCap (SignLines.obj 3)) []
      [(SignLines.obj 2)ᘁ, (SignLines.obj 1)ᘁ, SignLines.obj 3, (SignLines.obj 3)ᘁ]
      [(SignLines.obj 2)ᘁ, (SignLines.obj 1)ᘁ]

/-- The circular coupon of the number `c`, with strands of degrees `n` and `-n` leaving it. -/
def circLine (n : ℤ) (c : ℚ) :
    row ([] : List SignLines) ⟶ row [SignLines.obj n, SignLines.obj (-n)] :=
  layer [] (circ [SignLines.obj n, SignLines.obj (-n)]
    (Pointed.ofScalar c (deg_tensorUnit_eq n))) [] [] [SignLines.obj n, SignLines.obj (-n)]

/-- The rectangular coupon of the number `c`, with no strand entering and strands of degrees
`n` and `-n` leaving it. -/
def circCouponLine (n : ℤ) (c : ℚ) :
    row ([] : List SignLines) ⟶ row [SignLines.obj n, SignLines.obj (-n)] :=
  layer [] (coupon [] [SignLines.obj n, SignLines.obj (-n)]
    (Pointed.ofScalar c (deg_tensorUnit_eq n))) [] [] [SignLines.obj n, SignLines.obj (-n)]

/-- The circular coupon of the number `c`, with strands of degrees `n` and `-n` leaving it,
turned so that its last strand comes first: the strand of degree `-n` passes under the coupon,
by a cup of the duality on the left and a cap of the sign pivotal structure on the right. -/
def rotateLine (n : ℤ) (c : ℚ) :
    row ([] : List SignLines) ⟶ row [SignLines.obj (-n), SignLines.obj n] :=
  layer [] (cup (SignLines.obj (-n))) [] [] [SignLines.obj (-n), (SignLines.obj (-n))ᘁ] ≫
    layer [SignLines.obj (-n)] (circ [SignLines.obj n, SignLines.obj (-n)]
        (Pointed.ofScalar c (deg_tensorUnit_eq n)))
      [(SignLines.obj (-n))ᘁ] [SignLines.obj (-n), (SignLines.obj (-n))ᘁ]
      [SignLines.obj (-n), SignLines.obj n, SignLines.obj (-n), (SignLines.obj (-n))ᘁ] ≫
    layer [SignLines.obj (-n), SignLines.obj n] (pivotalCap (SignLines.obj (-n))) []
      [SignLines.obj (-n), SignLines.obj n, SignLines.obj (-n), (SignLines.obj (-n))ᘁ]
      [SignLines.obj (-n), SignLines.obj n]

/-- The coupon of the number `c` on the strand of the line of degree `n` denotes `c`. -/
theorem scalar_planarCalculus_map_couponLine (n : ℤ) (c : ℚ) :
    SignLines.scalar ((planarCalculus SignLines).map (couponLine n c)) = c := by
  let : PivotalCategoryB Lines :=
    Pointed.pivotalOfCharacter Pointed.intSignCharacter Pointed.intSignCharacter_add
  show Pointed.scalar ((planarCalculus Lines).map
    (layer [] (coupon [line n] [line n] (Pointed.ofScalar c rfl)) [] [line n] [line n])) = c
  erw [planarCalculus_map_layer]
  simp [layerValue, PlanarPiece.value, coupon, rowAppend, rowObj, PlanarPiece.dom,
    PlanarPiece.cod]

/-- The zigzag of the strand of the line of degree `n` and the straight strand are the same
diagram up to isotopy, and the zigzag denotes the identity. -/
theorem layer_zigzag_line (n : ℤ) :
    zigzagLine n = 𝟙 (row [SignLines.obj n]) ∧
      (planarCalculus SignLines).map (zigzagLine n) = 𝟙 (SignLines.obj n) :=
  have h : zigzagLine n = 𝟙 (row [SignLines.obj n]) := layer_zigzag (SignLines.obj n)
  ⟨h, (congrArg _ h).trans ((planarCalculus SignLines).map_id _)⟩

/-- The coupon of a number `c` on the strand of the line of degree `n`, turned through 360
degrees, is isotopic to the coupon, and it denotes `c`. -/
theorem layer_fullTurn_line (n : ℤ) (c : ℚ) :
    fullTurnLine n c = couponLine n c ∧
      SignLines.scalar ((planarCalculus SignLines).map (fullTurnLine n c)) = c :=
  have h : fullTurnLine n c = couponLine n c := layer_fullTurn _
  ⟨h, (congrArg (fun d => SignLines.scalar ((planarCalculus SignLines).map d)) h).trans
    (scalar_planarCalculus_map_couponLine n c)⟩

/-- The coupon of a number `c` with the strands of the lines of degrees `1` and `2` entering
and the strand of the line of degree `3` leaving, turned through 180 degrees to the right, is
isotopic to the same coupon turned through 180 degrees to the left, and the two diagrams denote
the same morphism. -/
theorem layer_turn_two_line (c : ℚ) :
    rightTurnLine c = leftTurnLine c ∧
      (planarCalculus SignLines).map (rightTurnLine c) =
        (planarCalculus SignLines).map (leftTurnLine c) :=
  have h : rightTurnLine c = leftTurnLine c := layer_turn_two _
  ⟨h, congrArg _ h⟩

/-- The circular coupon of a number `c`, with strands of degrees `n` and `-n` leaving it, is
the rectangular coupon of `c` with no strand entering, and it denotes `c`. -/
theorem layer_circ_eq_coupon_line (n : ℤ) (c : ℚ) :
    circLine n c = circCouponLine n c ∧
      SignLines.scalar ((planarCalculus SignLines).map (circLine n c)) = c := by
  refine ⟨layer_circ_eq_coupon _ _, ?_⟩
  let : PivotalCategoryB Lines :=
    Pointed.pivotalOfCharacter Pointed.intSignCharacter Pointed.intSignCharacter_add
  show Pointed.scalar ((planarCalculus Lines).map
    (layer [] (circ [line n, line (-n)] (Pointed.ofScalar c (deg_tensorUnit_eq n))) [] []
      [line n, line (-n)])) = c
  erw [planarCalculus_map_layer]
  simp [layerValue, PlanarPiece.value, circ, rowAppend, rowObj, PlanarPiece.dom,
    PlanarPiece.cod]

/-- The coupon of the number `2` below the coupon of the number `3`, on the strand of the line
of degree `n`, is not isotopic to the coupon of the composite of the two numbers, although both
diagrams denote the number `6`. -/
theorem layer_coupon_coupon_ne_line (n : ℤ) :
    couponLine n 2 ≫ couponLine n 3 ≠ productLine n ∧
      SignLines.scalar ((planarCalculus SignLines).map (couponLine n 2 ≫ couponLine n 3)) = 6 ∧
      SignLines.scalar ((planarCalculus SignLines).map (productLine n)) = 6 := by
  refine ⟨(layer_coupon_coupon_ne _ _).2, ?_, ?_⟩
  · rw [Functor.map_comp]
    refine (SignLines.scalar_comp _ _).trans ?_
    rw [scalar_planarCalculus_map_couponLine, scalar_planarCalculus_map_couponLine]
    norm_num
  · let : PivotalCategoryB Lines :=
      Pointed.pivotalOfCharacter Pointed.intSignCharacter Pointed.intSignCharacter_add
    show Pointed.scalar ((planarCalculus Lines).map
      (layer [] (coupon [line n] [line n] (Pointed.ofScalar 2 rfl ≫ Pointed.ofScalar 3 rfl))
        [] [line n] [line n])) = 6
    erw [planarCalculus_map_layer]
    simp [layerValue, PlanarPiece.value, coupon, rowAppend, rowObj, PlanarPiece.dom,
      PlanarPiece.cod]
    norm_num

/-- The cap and the cup of the duality of the line of degree `n` denote the number `1`. -/
theorem scalar_planarCalculus_map_cap (n : ℤ) :
    SignLines.scalar ((planarCalculus SignLines).map
        (layer [] (cap (SignLines.obj n)) [] _ _ rfl rfl)) = 1 ∧
      SignLines.scalar ((planarCalculus SignLines).map
        (layer [] (cup (SignLines.obj n)) [] _ _ rfl rfl)) = 1 := by
  let : PivotalCategoryB Lines :=
    Pointed.pivotalOfCharacter Pointed.intSignCharacter Pointed.intSignCharacter_add
  show Pointed.scalar ((planarCalculus Lines).map (layer [] (cap (line n)) [] _ _ rfl rfl)) = 1 ∧
    Pointed.scalar ((planarCalculus Lines).map (layer [] (cup (line n)) [] _ _ rfl rfl)) = 1
  constructor
  · erw [planarCalculus_map_layer]
    simp [layerValue, PlanarPiece.value, cap, rowAppend, rowObj, PlanarPiece.dom,
      PlanarPiece.cod]
  · erw [planarCalculus_map_layer]
    simp [layerValue, PlanarPiece.value, cup, rowAppend, rowObj, PlanarPiece.dom,
      PlanarPiece.cod]

/-- The cap of the sign pivotal structure of the line of degree `n` denotes the number
`(-1) ^ n`. -/
theorem scalar_planarCalculus_map_pivotalCap (n : ℤ) :
    SignLines.scalar ((planarCalculus SignLines).map
      (layer [] (pivotalCap (SignLines.obj n)) [] _ _ rfl rfl)) = (-1) ^ n := by
  let : PivotalCategoryB Lines :=
    Pointed.pivotalOfCharacter Pointed.intSignCharacter Pointed.intSignCharacter_add
  show Pointed.scalar ((planarCalculus Lines).map
    (layer [] (pivotalCap (line n)) [] _ _ rfl rfl)) = (-1) ^ n
  erw [planarCalculus_map_layer]
  simp [layerValue, PlanarPiece.value, pivotalCap, rowAppend, rowObj, PlanarPiece.dom,
    PlanarPiece.cod]
  exact Pointed.coe_intSignCharacter n

/-- The cup of the sign pivotal structure of the line of degree `n` denotes the number
`(-1) ^ n`. -/
theorem scalar_planarCalculus_map_pivotalCup (n : ℤ) :
    SignLines.scalar ((planarCalculus SignLines).map
      (layer [] (pivotalCup (SignLines.obj n)) [] _ _ rfl rfl)) = (-1) ^ n := by
  let : PivotalCategoryB Lines :=
    Pointed.pivotalOfCharacter Pointed.intSignCharacter Pointed.intSignCharacter_add
  show Pointed.scalar ((planarCalculus Lines).map
    (layer [] (pivotalCup (line n)) [] _ _ rfl rfl)) = (-1) ^ n
  erw [planarCalculus_map_layer]
  simp [layerValue, PlanarPiece.value, pivotalCup, rowAppend, rowObj, PlanarPiece.dom,
    PlanarPiece.cod]
  rw [show (line n).deg = n from rfl, Pointed.coe_intSignCharacter, ← inv_zpow, inv_neg_one]

/-- A closed strand of the line of degree `n`, a cup of the duality below a cap of the sign
pivotal structure, denotes the number `(-1) ^ n`: for an odd degree it is `-1`, and not `1`. -/
theorem scalar_planarCalculus_map_circle (n : ℤ) :
    SignLines.scalar ((planarCalculus SignLines).map
      (layer [] (cup (SignLines.obj n)) [] [] [SignLines.obj n, (SignLines.obj n)ᘁ] ≫
        layer [] (pivotalCap (SignLines.obj n)) [] [SignLines.obj n, (SignLines.obj n)ᘁ]
          [])) = (-1) ^ n := by
  rw [Functor.map_comp]
  refine (SignLines.scalar_comp _ _).trans ?_
  exact (congrArg₂ (· * ·) (scalar_planarCalculus_map_cap n).2
    (scalar_planarCalculus_map_pivotalCap n)).trans (one_mul _)

/-- The circular coupon of a number `c`, with strands of degrees `n` and `-n` leaving it,
turned so that its last strand comes first, denotes the number `(-1) ^ n * c`. -/
theorem scalar_planarCalculus_map_rotate (n : ℤ) (c : ℚ) :
    SignLines.scalar ((planarCalculus SignLines).map (rotateLine n c)) = (-1) ^ n * c := by
  let : PivotalCategoryB Lines :=
    Pointed.pivotalOfCharacter Pointed.intSignCharacter Pointed.intSignCharacter_add
  show Pointed.scalar ((planarCalculus Lines).map
      (layer [] (cup (line (-n))) [] [] [line (-n), (line (-n))ᘁ] ≫
        layer [line (-n)] (circ [line n, line (-n)] (Pointed.ofScalar c (deg_tensorUnit_eq n)))
          [(line (-n))ᘁ] [line (-n), (line (-n))ᘁ] [line (-n), line n, line (-n), (line (-n))ᘁ] ≫
        layer [line (-n), line n] (pivotalCap (line (-n))) []
          [line (-n), line n, line (-n), (line (-n))ᘁ] [line (-n), line n])) = (-1) ^ n * c
  simp only [Functor.map_comp]
  repeat erw [planarCalculus_map_layer]
  simp [layerValue, PlanarPiece.value, pivotalCap, cup, circ, rowAppend, rowObj,
    PlanarPiece.dom, PlanarPiece.cod]
  rw [show (line (-n)).deg = -n from rfl, Pointed.coe_intSignCharacter, zpow_neg, ← inv_zpow,
    inv_neg_one, mul_comm]

/-! #### The pivotal structure `2 ^ n` -/

/-- The strand of the line of degree `n` closed on the right: a cup of the duality below a cap
of the pivotal structure. -/
def closeRightLine (n : ℤ) : row ([] : List TwoPowLines) ⟶ row [] :=
  layer [] (cup (TwoPowLines.obj n)) [] [] [TwoPowLines.obj n, (TwoPowLines.obj n)ᘁ] ≫
    layer [] (pivotalCap (TwoPowLines.obj n)) [] [TwoPowLines.obj n, (TwoPowLines.obj n)ᘁ] []

/-- The strand of the line of degree `n` closed on the left: a cup of the pivotal structure
below a cap of the duality. -/
def closeLeftLine (n : ℤ) : row ([] : List TwoPowLines) ⟶ row [] :=
  layer [] (pivotalCup (TwoPowLines.obj n)) [] [] [(TwoPowLines.obj n)ᘁ, TwoPowLines.obj n] ≫
    layer [] (cap (TwoPowLines.obj n)) [] [(TwoPowLines.obj n)ᘁ, TwoPowLines.obj n] []

/-- For the pivotal structure `2 ^ n`, the strand of the line of degree `n` closed on the
right denotes the number `2 ^ n`. -/
theorem scalar_planarCalculus_map_closeRight (n : ℤ) :
    TwoPowLines.scalar ((planarCalculus TwoPowLines).map (closeRightLine n)) = 2 ^ n := by
  let : PivotalCategoryB Lines :=
    Pointed.pivotalOfCharacter Pointed.twoPowCharacter Pointed.twoPowCharacter_add
  show Pointed.scalar ((planarCalculus Lines).map
      (layer [] (cup (line n)) [] [] [line n, (line n)ᘁ] ≫
        layer [] (pivotalCap (line n)) [] [line n, (line n)ᘁ] [])) = 2 ^ n
  simp only [Functor.map_comp]
  repeat erw [planarCalculus_map_layer]
  simp [layerValue, PlanarPiece.value, pivotalCap, cup, rowAppend, rowObj,
    PlanarPiece.dom, PlanarPiece.cod]
  exact Pointed.coe_twoPowCharacter n

/-- For the pivotal structure `2 ^ n`, the strand of the line of degree `n` closed on the
left denotes the number `2 ^ (-n)`. -/
theorem scalar_planarCalculus_map_closeLeft (n : ℤ) :
    TwoPowLines.scalar ((planarCalculus TwoPowLines).map (closeLeftLine n)) = 2 ^ (-n) := by
  let : PivotalCategoryB Lines :=
    Pointed.pivotalOfCharacter Pointed.twoPowCharacter Pointed.twoPowCharacter_add
  show Pointed.scalar ((planarCalculus Lines).map
      (layer [] (pivotalCup (line n)) [] [] [(line n)ᘁ, line n] ≫
        layer [] (cap (line n)) [] [(line n)ᘁ, line n] [])) = 2 ^ (-n)
  simp only [Functor.map_comp]
  repeat erw [planarCalculus_map_layer]
  simp [layerValue, PlanarPiece.value, pivotalCup, cap, rowAppend, rowObj,
    PlanarPiece.dom, PlanarPiece.cod]
  rw [show (line n).deg = n from rfl, Pointed.coe_twoPowCharacter]

/-- In a pivotal category that is not spherical a strand closed on the left and the same strand
closed on the right may denote different morphisms, and then they are not isotopic in the
plane. -/
theorem planarCalculus_map_closeLeft_ne_closeRight :
    (planarCalculus TwoPowLines).map (closeLeftLine 1) ≠
        (planarCalculus TwoPowLines).map (closeRightLine 1) ∧
      closeLeftLine 1 ≠ closeRightLine 1 := by
  have h : (planarCalculus TwoPowLines).map (closeLeftLine 1) ≠
      (planarCalculus TwoPowLines).map (closeRightLine 1) := by
    intro h
    have h' := congrArg TwoPowLines.scalar h
    rw [scalar_planarCalculus_map_closeLeft, scalar_planarCalculus_map_closeRight] at h'
    norm_num at h'
  exact ⟨h, fun h' => h (congrArg _ h')⟩

end Model

end CategoryTheory.PivotalCategoryB.PlanarCalculusSanity
