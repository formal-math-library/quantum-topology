/-
The planar graphical calculus of a pivotal category.
-/
import Canon.CategoryTheory.Monoidal.Ribbon.DiagramContext
import Canon.Lemmas.TensorCat.PivotalDim
import Mathlib.CategoryTheory.Quotient

/-!
# The planar graphical calculus of a pivotal category

In a pivotal category, and so in a spherical category, the morphisms are drawn as planar
diagrams without crossings, read from the bottom to the top: strands labelled by objects,
coupons labelled by morphisms, and caps and cups for the evaluations and the coevaluations and
for their counterparts through the pivotal structure.  A strand that runs down and carries the
label `V` is a strand that runs up and carries the dual of `V`, so that the ends of strands are
labelled by objects.

The dual `V*` is the right dual `Vᘁ` of Mathlib, with evaluation `Vᘁ ⊗ V ⟶ 𝟙` and coevaluation
`𝟙 ⟶ V ⊗ Vᘁ`.  The category is not asked to be strict: the double dual of `V` is identified with
`V` by the pivotal isomorphism.  The diagrams are taken up to isotopy of the plane: a diagram
is cut into layers, and two diagrams are identified when moves of isotopy lead from one to the
other.

## Main definitions

* `CategoryTheory.PivotalCategoryB.PlanarPiece`: the rectangular and the circular coupons, the
  caps and the cups.
* `CategoryTheory.PivotalCategoryB.rightTurn`, `CategoryTheory.PivotalCategoryB.leftTurn`: a
  coupon turned through 180 degrees, with all its strands, to the right and to the left.
* `CategoryTheory.PivotalCategoryB.PlanarMove`: the moves of isotopy between planar diagrams cut
  into layers.
* `CategoryTheory.PivotalCategoryB.planarCalculus`: the morphism that a planar diagram, taken up
  to isotopy, denotes.

## Main results

* `CategoryTheory.PivotalCategoryB.value_map_rightTurn_eq_leftTurn`: a coupon turned to the
  right and the same coupon turned to the left denote the same morphism.
* `CategoryTheory.PivotalCategoryB.containsPlanarMoves_value_eq`: the two diagrams of a move
  denote the same morphism.
-/

namespace CategoryTheory

open MonoidalCategory

universe v u

namespace PivotalCategoryB

open StringDiagram

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- The pieces of the planar diagrams of `C`, as a sum of four types: the rectangular coupons,
named by two rows and a morphism from the object of the first to the object of the second; the
circular coupons, named by a row and a morphism from the unit object to the object of the row;
the caps and the cups of the duality, named by an object, the caps on the left and the cups on
the right; and, in the same way, the caps and the cups of the pivotal structure. -/
abbrev PlanarPiece : Type max u v :=
  ((Σ a : List C × List C, (rowObj a.1 ⟶ rowObj a.2)) ⊕ (Σ a : List C, (𝟙_ C ⟶ rowObj a))) ⊕
    ((C ⊕ C) ⊕ (C ⊕ C))

namespace PlanarPiece

variable {C}

/-- The rectangular coupon of the morphism `f`, with the strands `a` entering from below and
the strands `b` leaving above. -/
def coupon (a b : List C) (f : rowObj a ⟶ rowObj b) : PlanarPiece C :=
  .inl (.inl ⟨(a, b), f⟩)

/-- The circular coupon of the morphism `φ` from the unit object to the tensor product of the
labels `a`, with the strands `a` leaving it. -/
def circ (a : List C) (φ : 𝟙_ C ⟶ rowObj a) : PlanarPiece C :=
  .inl (.inr ⟨a, φ⟩)

/-- The cap of the evaluation of `V`: its two ends, at the bottom, are labelled by the dual of
`V` and by `V`. -/
def cap (V : C) : PlanarPiece C :=
  .inr (.inl (.inl V))

/-- The cup of the coevaluation of `V`: its two ends, at the top, are labelled by `V` and by
the dual of `V`. -/
def cup (V : C) : PlanarPiece C :=
  .inr (.inl (.inr V))

/-- The cap of the pivotal structure: its two ends, at the bottom, are labelled by `V` and by
the dual of `V`. -/
def pivotalCap (V : C) : PlanarPiece C :=
  .inr (.inr (.inl V))

/-- The cup of the pivotal structure: its two ends, at the top, are labelled by the dual of
`V` and by `V`. -/
def pivotalCup (V : C) : PlanarPiece C :=
  .inr (.inr (.inr V))

variable [RightRigidCategory C]

/-- The row of labels at the bottom of a piece. -/
def dom : PlanarPiece C → List C
  | .inl (.inl f) => f.1.1
  | .inl (.inr _) => []
  | .inr (.inl (.inl V)) => [Vᘁ, V]
  | .inr (.inl (.inr _)) => []
  | .inr (.inr (.inl V)) => [V, Vᘁ]
  | .inr (.inr (.inr _)) => []

/-- The row of labels at the top of a piece. -/
def cod : PlanarPiece C → List C
  | .inl (.inl f) => f.1.2
  | .inl (.inr φ) => φ.1
  | .inr (.inl (.inl _)) => []
  | .inr (.inl (.inr V)) => [V, Vᘁ]
  | .inr (.inr (.inl _)) => []
  | .inr (.inr (.inr V)) => [Vᘁ, V]

variable [PivotalCategoryB C]

/-- The morphism that a piece denotes: a rectangular coupon and a circular coupon denote their
morphisms; the cap and the cup of the duality of `V` denote the evaluation `Vᘁ ⊗ V ⟶ 𝟙` and the
coevaluation `𝟙 ⟶ V ⊗ Vᘁ`; the cap of the pivotal structure denotes the pivotal isomorphism of
`V` on the left factor followed by the evaluation `Vᘁᘁ ⊗ Vᘁ ⟶ 𝟙` of the dual of `V`, and the
cup of the pivotal structure the coevaluation `𝟙 ⟶ Vᘁ ⊗ Vᘁᘁ` of the dual of `V` followed by the
inverse of the pivotal isomorphism of `V` on the right factor. -/
def value : ∀ x : PlanarPiece C, rowObj x.dom ⟶ rowObj x.cod
  | .inl (.inl f) => f.2
  | .inl (.inr φ) => φ.2
  | .inr (.inl (.inl V)) => ε_ V Vᘁ
  | .inr (.inl (.inr V)) => η_ V Vᘁ
  | .inr (.inr (.inl V)) => (pivotalIso V).hom ▷ Vᘁ ≫ ε_ Vᘁ Vᘁᘁ
  | .inr (.inr (.inr V)) => η_ Vᘁ Vᘁᘁ ≫ Vᘁ ◁ (pivotalIso V).inv

end PlanarPiece

section Diagram

variable {C} [RightRigidCategory C]

/-- A row of ends of strands, as an object of the category of planar diagrams cut into
layers. -/
def planarRow (a : List C) : Paths (Rows (PlanarPiece.dom (C := C)) PlanarPiece.cod) :=
  a

/-- The planar diagram of one layer: the piece `x` between the vertical strands `p` on its
left and the vertical strands `q` on its right, from the row `a` at the bottom to the row `b`
at the top. -/
def planarLayer (p : List C) (x : PlanarPiece C) (q : List C) (a b : List C)
    (ha : p ++ (x.dom ++ q) = a := by exact id rfl)
    (hb : p ++ (x.cod ++ q) = b := by exact id rfl) :
    planarRow a ⟶ planarRow b :=
  Quiver.Hom.toPath ⟨(p, x, q), ha, hb⟩

open PlanarPiece

/-- The duals of the labels of a row, in the opposite order. -/
def dualRow : List C → List C
  | [] => []
  | V :: a => dualRow a ++ [Vᘁ]

/-- The cups of the duality for the strands `a`, one inside the other. -/
def rowCups : ∀ a : List C, planarRow ([] : List C) ⟶ planarRow (a ++ dualRow a)
  | [] => 𝟙 _
  | V :: a =>
    planarLayer [] (cup V) [] [] [V, Vᘁ] ≫
      (leftStrands [V]).map ((rightStrands [Vᘁ]).map (rowCups a)) ≫
      eqToHom (congrArg (fun l => planarRow (V :: l)) (List.append_assoc a (dualRow a) [Vᘁ]))

/-- The caps of the duality for the strands `b`, one inside the other. -/
def rowCaps : ∀ b : List C, planarRow (dualRow b ++ b) ⟶ planarRow ([] : List C)
  | [] => 𝟙 _
  | W :: b =>
    planarLayer (dualRow b) (cap W) b (dualRow (W :: b) ++ (W :: b)) (dualRow b ++ b)
      (by simp [dualRow, PlanarPiece.dom, cap]) rfl ≫ rowCaps b

/-- The cups of the pivotal structure for the strands `a`, one inside the other. -/
def rowPivotalCups : ∀ a : List C, planarRow ([] : List C) ⟶ planarRow (dualRow a ++ a)
  | [] => 𝟙 _
  | V :: a =>
    rowPivotalCups a ≫
      planarLayer (dualRow a) (pivotalCup V) a (dualRow a ++ a) (dualRow (V :: a) ++ (V :: a))
        rfl (by simp [dualRow, PlanarPiece.cod, pivotalCup])

/-- The caps of the pivotal structure for the strands `b`, one inside the other. -/
def rowPivotalCaps : ∀ b : List C, planarRow (b ++ dualRow b) ⟶ planarRow ([] : List C)
  | [] => 𝟙 _
  | W :: b =>
    eqToHom (congrArg (fun l => planarRow (W :: l)) (List.append_assoc b (dualRow b) [Wᘁ]).symm) ≫
      (leftStrands [W]).map ((rightStrands [Wᘁ]).map (rowPivotalCaps b)) ≫
      planarLayer [] (pivotalCap W) [] [W, Wᘁ] []

/-- The coupon of `f` turned through 180 degrees to the right. -/
def rightTurn (a b : List C) (f : rowObj a ⟶ rowObj b) :
    planarRow (dualRow b) ⟶ planarRow (dualRow a) :=
  eqToHom (congrArg planarRow (List.append_nil (dualRow b)).symm) ≫
    (leftStrands (dualRow b)).map (rowCups a) ≫
    planarLayer (dualRow b) (coupon a b f) (dualRow a) (dualRow b ++ (a ++ dualRow a))
      ((dualRow b ++ b) ++ dualRow a) rfl (List.append_assoc _ _ _).symm ≫
    (rightStrands (dualRow a)).map (rowCaps b)

/-- The coupon of `f` turned through 180 degrees to the left. -/
def leftTurn (a b : List C) (f : rowObj a ⟶ rowObj b) :
    planarRow (dualRow b) ⟶ planarRow (dualRow a) :=
  (rightStrands (dualRow b)).map (rowPivotalCups a) ≫
    planarLayer (dualRow a) (coupon a b f) (dualRow b) ((dualRow a ++ a) ++ dualRow b)
      (dualRow a ++ (b ++ dualRow b)) (List.append_assoc _ _ _).symm rfl ≫
    (leftStrands (dualRow a)).map (rowPivotalCaps b) ≫
    eqToHom (congrArg planarRow (List.append_nil (dualRow a)))

end Diagram

open PlanarPiece in
/-- A relation `r` between planar diagrams cut into layers, with the same row at the bottom
and the same row at the top, contains the moves of isotopy when:

* two related diagrams remain related with the vertical strands `p` on their left, and with
  the vertical strands `q` on their right;
* the exchange of heights: of two diagrams side by side, either one may be drawn below the
  other one;
* the four zigzag moves: a strand with a cup and a cap in opposite senses, of the duality or
  of the pivotal structure, is a straight strand;
* the turn of a coupon: a coupon turned through 180 degrees to the right, by cups of the
  duality for the strands that enter it and caps of the duality for the strands that leave it,
  is the same coupon turned through 180 degrees to the left, by cups and caps of the pivotal
  structure;
* a circular coupon is the rectangular coupon of the same morphism with no strand
  entering. -/
def ContainsPlanarMoves [RightRigidCategory C]
    (r : HomRel (Paths (Rows (PlanarPiece.dom (C := C)) PlanarPiece.cod))) : Prop :=
  (∀ (p : List C) ⦃a b : Paths (Rows (PlanarPiece.dom (C := C)) PlanarPiece.cod)⦄
      ⦃d e : a ⟶ b⦄, r d e →
      r ((leftStrands p).map d) ((leftStrands p).map e)) ∧
  (∀ (q : List C) ⦃a b : Paths (Rows (PlanarPiece.dom (C := C)) PlanarPiece.cod)⦄
      ⦃d e : a ⟶ b⦄, r d e →
      r ((rightStrands q).map d) ((rightStrands q).map e)) ∧
  (∀ ⦃a a' b b' : Paths (Rows (PlanarPiece.dom (C := C)) PlanarPiece.cod)⦄
      (d : a ⟶ a') (e : b ⟶ b'),
      r ((rightStrands b).map d ≫ (leftStrands a').map e)
        ((leftStrands a).map e ≫ (rightStrands b').map d)) ∧
  (∀ V : C,
      r (planarLayer [] (cup V) [V] [V] [V, Vᘁ, V] ≫ planarLayer [V] (cap V) [] [V, Vᘁ, V] [V])
        (𝟙 (planarRow [V]))) ∧
  (∀ V : C,
      r (planarLayer [Vᘁ] (cup V) [] [Vᘁ] [Vᘁ, V, Vᘁ] ≫
          planarLayer [] (cap V) [Vᘁ] [Vᘁ, V, Vᘁ] [Vᘁ])
        (𝟙 (planarRow [Vᘁ]))) ∧
  (∀ V : C,
      r (planarLayer [V] (pivotalCup V) [] [V] [V, Vᘁ, V] ≫
          planarLayer [] (pivotalCap V) [V] [V, Vᘁ, V] [V])
        (𝟙 (planarRow [V]))) ∧
  (∀ V : C,
      r (planarLayer [] (pivotalCup V) [Vᘁ] [Vᘁ] [Vᘁ, V, Vᘁ] ≫
          planarLayer [Vᘁ] (pivotalCap V) [] [Vᘁ, V, Vᘁ] [Vᘁ])
        (𝟙 (planarRow [Vᘁ]))) ∧
  (∀ (a b : List C) (f : rowObj a ⟶ rowObj b), r (rightTurn a b f) (leftTurn a b f)) ∧
  (∀ (a : List C) (φ : 𝟙_ C ⟶ rowObj a),
      r (planarLayer [] (circ a φ) [] [] (a ++ [])) (planarLayer [] (coupon [] a φ) [] [] (a ++ [])))

/-- The moves of isotopy between planar diagrams cut into layers: two diagrams with the same
row at the bottom and the same row at the top are related when every relation that contains
the moves of isotopy relates them.  Two diagrams are isotopic when a sequence of such moves,
applied to parts of the diagrams, leads from one to the other. -/
def PlanarMove [RightRigidCategory C] :
    HomRel (Paths (Rows (PlanarPiece.dom (C := C)) PlanarPiece.cod)) :=
  fun _ _ d e => ∀ r, ContainsPlanarMoves C r → r d e

namespace PlanarMove

open PlanarPiece

variable {C} [RightRigidCategory C]

/-- A move with the vertical strands `p` on the left of its two diagrams is a move. -/
theorem leftStrands (p : List C)
    {a b : Paths (Rows (PlanarPiece.dom (C := C)) PlanarPiece.cod)} {d e : a ⟶ b}
    (h : PlanarMove C d e) :
    PlanarMove C ((StringDiagram.leftStrands p).map d) ((StringDiagram.leftStrands p).map e) :=
  fun r hr => hr.1 p (h r hr)

/-- A move with the vertical strands `q` on the right of its two diagrams is a move. -/
theorem rightStrands (q : List C)
    {a b : Paths (Rows (PlanarPiece.dom (C := C)) PlanarPiece.cod)} {d e : a ⟶ b}
    (h : PlanarMove C d e) :
    PlanarMove C ((StringDiagram.rightStrands q).map d) ((StringDiagram.rightStrands q).map e) :=
  fun r hr => hr.2.1 q (h r hr)

/-- The exchange of heights: of two diagrams side by side, either one may be drawn below the
other one. -/
theorem exchange {a a' b b' : Paths (Rows (PlanarPiece.dom (C := C)) PlanarPiece.cod)}
    (d : a ⟶ a') (e : b ⟶ b') :
    PlanarMove C
      ((StringDiagram.rightStrands b).map d ≫ (StringDiagram.leftStrands a').map e)
      ((StringDiagram.leftStrands a).map e ≫ (StringDiagram.rightStrands b').map d) :=
  fun _ hr => hr.2.2.1 d e

/-- A zigzag of the duality on a strand labelled `V` is a straight strand. -/
theorem zigzag (V : C) :
    PlanarMove C
      (planarLayer [] (cup V) [V] [V] [V, Vᘁ, V] ≫ planarLayer [V] (cap V) [] [V, Vᘁ, V] [V])
      (𝟙 (planarRow [V])) :=
  fun _ hr => hr.2.2.2.1 V

/-- A zigzag of the duality on a strand labelled `Vᘁ` is a straight strand. -/
theorem zigzag_dual (V : C) :
    PlanarMove C
      (planarLayer [Vᘁ] (cup V) [] [Vᘁ] [Vᘁ, V, Vᘁ] ≫
        planarLayer [] (cap V) [Vᘁ] [Vᘁ, V, Vᘁ] [Vᘁ])
      (𝟙 (planarRow [Vᘁ])) :=
  fun _ hr => hr.2.2.2.2.1 V

/-- A zigzag of the pivotal structure on a strand labelled `V` is a straight strand. -/
theorem pivotalZigzag (V : C) :
    PlanarMove C
      (planarLayer [V] (pivotalCup V) [] [V] [V, Vᘁ, V] ≫
        planarLayer [] (pivotalCap V) [V] [V, Vᘁ, V] [V])
      (𝟙 (planarRow [V])) :=
  fun _ hr => hr.2.2.2.2.2.1 V

/-- A zigzag of the pivotal structure on a strand labelled `Vᘁ` is a straight strand. -/
theorem pivotalZigzag_dual (V : C) :
    PlanarMove C
      (planarLayer [] (pivotalCup V) [Vᘁ] [Vᘁ] [Vᘁ, V, Vᘁ] ≫
        planarLayer [Vᘁ] (pivotalCap V) [] [Vᘁ, V, Vᘁ] [Vᘁ])
      (𝟙 (planarRow [Vᘁ])) :=
  fun _ hr => hr.2.2.2.2.2.2.1 V

/-- The turn of a coupon: a coupon turned through 180 degrees to the right is the same coupon
turned through 180 degrees to the left. -/
theorem turn (a b : List C) (f : rowObj a ⟶ rowObj b) :
    PlanarMove C (rightTurn a b f) (leftTurn a b f) :=
  fun _ hr => hr.2.2.2.2.2.2.2.1 a b f

/-- A circular coupon is the rectangular coupon of the same morphism with no strand
entering. -/
theorem circ_coupon (a : List C) (φ : 𝟙_ C ⟶ rowObj a) :
    PlanarMove C (planarLayer [] (circ a φ) [] [] (a ++ []))
      (planarLayer [] (coupon [] a φ) [] [] (a ++ [])) :=
  fun _ hr => hr.2.2.2.2.2.2.2.2 a φ

end PlanarMove

variable {C} [RightRigidCategory C] [PivotalCategoryB C]

/-- The value of a planar diagram of one layer is the value of the layer. -/
theorem value_map_planarLayer (p : List C) (x : PlanarPiece C) (q : List C) :
    (StringDiagram.value PlanarPiece.value).map (planarLayer p x q _ _ rfl rfl) =
      layerValue PlanarPiece.value (p, x, q) :=
  (Paths.lift_toPath _ _).trans ((Category.id_comp _).trans (Category.comp_id _))

/-- The value of a row of ends of strands is the tensor product of its labels. -/
@[simp]
theorem value_obj_planarRow (a : List C) :
    (StringDiagram.value PlanarPiece.value).obj (planarRow a) = rowObj a :=
  rfl

omit [RightRigidCategory C] [PivotalCategoryB C] in
private theorem exchange_aux {A A' B B' S₁ S₂ S₃ S₄ : C} (f : A ⟶ A') (g : B ⟶ B')
    (e₁ : S₁ ≅ A ⊗ B) (e₂ : S₂ ≅ A' ⊗ B) (e₃ : S₃ ≅ A ⊗ B') (e₄ : S₄ ≅ A' ⊗ B') :
    (e₁.hom ≫ f ▷ B ≫ e₂.inv) ≫ e₂.hom ≫ A' ◁ g ≫ e₄.inv =
      (e₁.hom ≫ A ◁ g ≫ e₃.inv) ≫ e₃.hom ≫ f ▷ B' ≫ e₄.inv := by
  simp [whisker_exchange_assoc]

section Turn

open PlanarPiece

/-! ### The duals of a row -/

/-- The exact pairing that makes the object of the row of duals a right dual of the object of
the row. -/
@[instance_reducible]
def rowPairing : ∀ a : List C, ExactPairing (rowObj a) (rowObj (dualRow a))
  | [] => exactPairingUnit
  | V :: a =>
    @exactPairingCongr C _ _ (rowObj (V :: a)) (V ⊗ rowObj a) (rowObj (dualRow a ++ [Vᘁ]))
      (rowObj (dualRow a) ⊗ Vᘁ)
      (@ExactPairing.tensor C _ _ V (rowObj a) Vᘁ (rowObj (dualRow a)) _ (rowPairing a))
      (rowAppend [V] a) (rowAppend (dualRow a) [Vᘁ])

/-- The exact pairing that makes the object of the row of duals a left dual of the object of
the row. -/
@[instance_reducible]
def rowLeftPairing : ∀ a : List C, ExactPairing (rowObj (dualRow a)) (rowObj a)
  | [] => exactPairingUnit
  | V :: a =>
    @exactPairingCongr C _ _ (rowObj (dualRow a ++ [Vᘁ])) (rowObj (dualRow a) ⊗ Vᘁ)
      (rowObj (V :: a)) (V ⊗ rowObj a)
      (@ExactPairing.tensor C _ _ (rowObj (dualRow a)) Vᘁ (rowObj a) V (rowLeftPairing a)
        (leftDualPairing V))
      (rowAppend (dualRow a) [Vᘁ]) (rowAppend [V] a)

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- The two mates of an isomorphism along which a two-sided dual is carried agree. -/
theorem matesAgree_congr_hom {Z Z' W W' : C} [ExactPairing Z W] [ExactPairing W Z]
    (e : Z' ≅ Z) (e' : W' ≅ W) :
    @Pivotal.MatesAgree C _ _ Z' W' Z W (exactPairingCongr e e') (exactPairingCongr e' e) _ _
      e.hom := by
  let : ExactPairing Z' W' := exactPairingCongr e e'
  let : ExactPairing W' Z' := exactPairingCongr e' e
  have h1 : e'.inv = Pivotal.rightMate Z' W' Z W e.hom := by
    apply CenterInduction.eq_rightMate_of_evaluation
    show e'.inv ▷ Z' ≫ (W' ◁ e.hom ≫ e'.hom ▷ Z ≫ ε_ Z W) = _
    rw [whisker_exchange_assoc, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight,
      Category.id_comp]
  have h2 : e'.inv = Pivotal.leftMate Z' W' Z W e.hom := by
    apply CenterInduction.eq_leftMate_of_evaluation
    show Z' ◁ e'.inv ≫ (Z' ◁ e'.hom ≫ e.hom ▷ W ≫ ε_ W Z) = _
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
  exact h1.symm.trans h2

/-- The two-sided dual of the object of a row is compatible with the pivotal structure. -/
theorem matesAgree_id_row : ∀ a : List C,
    @Pivotal.MatesAgree C _ _ (rowObj a) (rowObj (dualRow a)) (rowObj a) ((rowObj a)ᘁ)
      (rowPairing a) (rowLeftPairing a) _ (leftDualPairing (rowObj a)) (𝟙 (rowObj a))
  | [] => matesAgree_id_unit
  | V :: a => by
    let P : ExactPairing (V ⊗ rowObj a) (rowObj (dualRow a) ⊗ Vᘁ) :=
      @ExactPairing.tensor C _ _ V (rowObj a) Vᘁ (rowObj (dualRow a)) _ (rowPairing a)
    let Q : ExactPairing (rowObj (dualRow a) ⊗ Vᘁ) (V ⊗ rowObj a) :=
      @ExactPairing.tensor C _ _ (rowObj (dualRow a)) Vᘁ (rowObj a) V (rowLeftPairing a)
        (leftDualPairing V)
    have h1 : @Pivotal.MatesAgree C _ _ (V ⊗ rowObj a) (rowObj (dualRow a) ⊗ Vᘁ)
        (V ⊗ rowObj a) ((V ⊗ rowObj a)ᘁ) P Q _ (leftDualPairing _) (𝟙 _) :=
      @matesAgree_id_tensor C _ _ _ _ V Vᘁ (rowObj a) (rowObj (dualRow a)) _
        (leftDualPairing V) (rowPairing a) (rowLeftPairing a)
        (@CenterInduction.matesAgree_id C _ _ V Vᘁ _ (leftDualPairing V)) (matesAgree_id_row a)
    have h2 : @Pivotal.MatesAgree C _ _ (rowObj (V :: a)) (rowObj (dualRow (V :: a)))
        (V ⊗ rowObj a) (rowObj (dualRow a) ⊗ Vᘁ) (rowPairing (V :: a))
        (rowLeftPairing (V :: a)) P Q (rowAppend [V] a).hom :=
      @matesAgree_congr_hom C _ _ _ _ _ _ P Q (rowAppend [V] a) (rowAppend (dualRow a) [Vᘁ])
    have h3 : @Pivotal.MatesAgree C _ _ (V ⊗ rowObj a) ((V ⊗ rowObj a)ᘁ) (rowObj (V :: a))
        ((rowObj (V :: a))ᘁ) _ (leftDualPairing _) _ (leftDualPairing _)
        (rowAppend [V] a).inv :=
      matesAgree _
    have h4 := @CenterInduction.matesAgree_comp C _ _ _ _ _ _ (rowPairing (V :: a))
      (rowLeftPairing (V :: a)) P Q _ _ _ (leftDualPairing _) _ _ h2
      (@CenterInduction.matesAgree_comp C _ _ _ _ _ _ P Q _ (leftDualPairing _) _ _ _
        (leftDualPairing _) _ _ h1 h3)
    rw [Category.id_comp, Iso.hom_inv_id] at h4
    exact h4

/-! ### The values of the cups and caps of a row -/

omit [RightRigidCategory C] [PivotalCategoryB C] in
private theorem caps_step {B' Bo W Wd S0 S1 S2 S3 S4 S5 : C} (εW : Wd ⊗ W ⟶ 𝟙_ C)
    (εb : B' ⊗ Bo ⟶ 𝟙_ C) (k₁ : S1 ≅ B' ⊗ S2) (k₂ : S2 ≅ (Wd ⊗ W) ⊗ Bo) (k₃ : S4 ≅ B' ⊗ Bo)
    (e : S3 ≅ W ⊗ Bo) (e' : S5 ≅ B' ⊗ Wd) (m : S0 ≅ S5 ⊗ S3) (z : S2 ≅ Wd ⊗ S3) (w : S0 ⟶ S1)
    (w' : S4 ⟶ S4) (hw' : w' = 𝟙 S4)
    (hA : m.hom ≫ e'.hom ▷ S3 = w ≫ k₁.hom ≫ B' ◁ z.hom ≫ (α_ B' Wd S3).inv)
    (hk : k₂.hom = z.hom ≫ Wd ◁ e.hom ≫ (α_ Wd W Bo).inv) :
    (w ≫ (k₁.hom ≫ B' ◁ (k₂.hom ≫ εW ▷ Bo ≫ (λ_ Bo).hom) ≫ k₃.inv) ≫ w') ≫ k₃.hom ≫ εb =
      m.hom ≫ S5 ◁ e.hom ≫ e'.hom ▷ (W ⊗ Bo) ≫ (𝟙 _ ⊗≫ B' ◁ (εW ▷ Bo) ⊗≫ εb) := by
  subst hw'
  have h1 : m.hom ≫ S5 ◁ e.hom ≫ e'.hom ▷ (W ⊗ Bo) =
      w ≫ k₁.hom ≫ B' ◁ z.hom ≫ (α_ B' Wd S3).inv ≫ (B' ⊗ Wd) ◁ e.hom := by
    rw [whisker_exchange, reassoc_of% hA]
  rw [reassoc_of% h1, hk]
  simp only [Category.assoc, Category.comp_id, Iso.inv_hom_id_assoc]
  congr 2
  monoidal

/-- The value of the caps of the duality for the strands `b` is the evaluation of the pairing
of the row. -/
theorem value_map_rowCaps : ∀ b : List C,
    (StringDiagram.value PlanarPiece.value).map (rowCaps b) =
      (rowAppend (dualRow b) b).hom ≫ @ExactPairing.evaluation C _ _ _ _ (rowPairing b)
  | [] => by
    show 𝟙 (𝟙_ C) = (λ_ (𝟙_ C)).inv ≫ (ρ_ (𝟙_ C)).hom
    rw [← unitors_equal, Iso.inv_hom_id]
  | W :: b => by
    have ih := value_map_rowCaps b
    rw [rowCaps, Functor.map_comp, ih]
    erw [value_map_toPath]
    exact caps_step (ε_ W Wᘁ) _ (rowAppend (dualRow b) ([Wᘁ, W] ++ b)) (rowAppend [Wᘁ, W] b)
      (rowAppend (dualRow b) b) (rowAppend [W] b) (rowAppend (dualRow b) [Wᘁ])
      (rowAppend (dualRow b ++ [Wᘁ]) (W :: b)) (rowAppend [Wᘁ] (W :: b)) _ _ rfl
      (rowAppend_assoc (dualRow b) [Wᘁ] (W :: b)) (by simp [rowAppend])

omit [RightRigidCategory C] [PivotalCategoryB C] in
private theorem pivotalCups_step {A' Ao V Vd S0 S1 S2 S3 S4 S5 : C} (ηV : 𝟙_ C ⟶ Vd ⊗ V)
    (ηa : 𝟙_ C ⟶ A' ⊗ Ao) (k₁ : S1 ≅ A' ⊗ S2) (k₂ : S2 ≅ (Vd ⊗ V) ⊗ Ao) (k₃ : S4 ≅ A' ⊗ Ao)
    (e : S3 ≅ V ⊗ Ao) (e' : S5 ≅ A' ⊗ Vd) (m : S0 ≅ S5 ⊗ S3) (z : S2 ≅ Vd ⊗ S3) (w₀ : S0 ⟶ S1)
    (w : S1 ⟶ S0) (w' : S4 ⟶ S4) (hw' : w' = 𝟙 S4) (hw : w ≫ w₀ = 𝟙 S1)
    (hA : m.hom ≫ e'.hom ▷ S3 = w₀ ≫ k₁.hom ≫ A' ◁ z.hom ≫ (α_ A' Vd S3).inv)
    (hk : k₂.hom = z.hom ≫ Vd ◁ e.hom ≫ (α_ Vd V Ao).inv) :
    (ηa ≫ k₃.inv) ≫ w' ≫ (k₃.hom ≫ A' ◁ ((λ_ Ao).inv ≫ ηV ▷ Ao ≫ k₂.inv) ≫ k₁.inv) ≫ w =
      (((ηa ⊗≫ (A' ◁ ηV) ▷ Ao ⊗≫ 𝟙 _) ≫ (A' ⊗ Vd) ◁ e.inv) ≫ e'.inv ▷ S3) ≫ m.inv := by
  subst hw'
  have hk' : k₂.inv ≫ z.hom = (α_ Vd V Ao).hom ≫ Vd ◁ e.inv := by
    rw [Iso.inv_comp_eq, hk]
    simp
  rw [← cancel_mono (m.hom ≫ e'.hom ▷ S3)]
  have h2 : ((((ηa ⊗≫ (A' ◁ ηV) ▷ Ao ⊗≫ 𝟙 _) ≫ (A' ⊗ Vd) ◁ e.inv) ≫ e'.inv ▷ S3) ≫ m.inv) ≫
      m.hom ≫ e'.hom ▷ S3 = (ηa ⊗≫ (A' ◁ ηV) ▷ Ao ⊗≫ 𝟙 _) ≫ (A' ⊗ Vd) ◁ e.inv := by
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← comp_whiskerRight, Iso.inv_hom_id,
      id_whiskerRight, Category.comp_id]
  rw [h2, hA]
  simp only [Category.assoc, Category.id_comp, Iso.inv_hom_id_assoc, reassoc_of% hw]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc]
  simp only [Category.assoc, hk']
  monoidal

/-- The value of the cups of the pivotal structure for the strands `a` is the coevaluation of
the left pairing of the row. -/
theorem value_map_rowPivotalCups : ∀ a : List C,
    (StringDiagram.value PlanarPiece.value).map (rowPivotalCups a) =
      @ExactPairing.coevaluation C _ _ _ _ (rowLeftPairing a) ≫ (rowAppend (dualRow a) a).inv
  | [] => by
    show 𝟙 (𝟙_ C) = (ρ_ (𝟙_ C)).inv ≫ (λ_ (𝟙_ C)).hom
    rw [unitors_equal, Iso.inv_hom_id]
  | V :: a => by
    have ih := value_map_rowPivotalCups a
    rw [rowPivotalCups, Functor.map_comp, ih]
    erw [value_map_toPath]
    exact pivotalCups_step (PlanarPiece.value (pivotalCup V)) _
      (rowAppend (dualRow a) ([Vᘁ, V] ++ a)) (rowAppend [Vᘁ, V] a)
      (rowAppend (dualRow a) a) (rowAppend [V] a) (rowAppend (dualRow a) [Vᘁ])
      (rowAppend (dualRow a ++ [Vᘁ]) (V :: a)) (rowAppend [Vᘁ] (V :: a))
      (eqToHom (congrArg rowObj (List.append_assoc (dualRow a) [Vᘁ] (V :: a)))) _ _ rfl
      ((eqToHom_trans _ _).trans (eqToHom_refl _ _))
      (rowAppend_assoc (dualRow a) [Vᘁ] (V :: a)) (by simp [rowAppend])

omit [RightRigidCategory C] [PivotalCategoryB C] in
private theorem rowAppend_singleton_eqToHom (V : C) {l₁ l₂ : List C} (h : l₁ = l₂) :
    (rowAppend [V] l₁).hom ≫ V ◁ eqToHom (congrArg rowObj h) =
      eqToHom (congrArg (fun l => rowObj (V :: l)) h) ≫ (rowAppend [V] l₂).hom := by
  subst h
  simp

omit [RightRigidCategory C] [PivotalCategoryB C] in
private theorem cups_step {A' Ao V Vd S0 S1 S2 S3 S4 S5 S6 : C} (ηV : 𝟙_ C ⟶ V ⊗ Vd)
    (ηa : 𝟙_ C ⟶ Ao ⊗ A') (k₁ : S1 ≅ V ⊗ S2) (k₂ : S2 ≅ S4 ⊗ Vd) (k₃ : S4 ≅ Ao ⊗ A')
    (e : S3 ≅ V ⊗ Ao) (e' : S5 ≅ A' ⊗ Vd) (m : S0 ≅ S3 ⊗ S5) (n : S6 ≅ Ao ⊗ S5)
    (c : S0 ≅ V ⊗ S6) (u : S2 ⟶ S6) (w : S1 ⟶ S0) (j : V ⊗ Vd ⟶ V ⊗ Vd) (hj : j = 𝟙 _)
    (hA : k₂.hom ≫ k₃.hom ▷ Vd = u ≫ n.hom ≫ Ao ◁ e'.hom ≫ (α_ Ao A' Vd).inv)
    (hC : m.hom ≫ e.hom ▷ S5 = c.hom ≫ V ◁ n.hom ≫ (α_ V Ao S5).inv)
    (hE : k₁.hom ≫ V ◁ u = w ≫ c.hom) :
    ηV ≫ (j ≫ V ◁ ((λ_ Vd).inv ≫ (ηa ≫ k₃.inv) ▷ Vd ≫ k₂.inv) ≫ k₁.inv) ≫ w =
      (((ηV ⊗≫ (V ◁ ηa) ▷ Vd ⊗≫ 𝟙 _) ≫ (V ⊗ Ao) ◁ e'.inv) ≫ e.inv ▷ S5) ≫ m.inv := by
  subst hj
  have hA' : k₂.inv ≫ u ≫ n.hom = k₃.hom ▷ Vd ≫ (α_ Ao A' Vd).hom ≫ Ao ◁ e'.inv := by
    rw [Iso.inv_comp_eq, ← cancel_mono (Ao ◁ e'.hom ≫ (α_ Ao A' Vd).inv)]
    simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
      MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.hom_inv_id, Category.comp_id]
    exact hA.symm
  rw [← cancel_mono (m.hom ≫ e.hom ▷ S5)]
  have h2 : ((((ηV ⊗≫ (V ◁ ηa) ▷ Vd ⊗≫ 𝟙 _) ≫ (V ⊗ Ao) ◁ e'.inv) ≫ e.inv ▷ S5) ≫ m.inv) ≫
      m.hom ≫ e.hom ▷ S5 = (ηV ⊗≫ (V ◁ ηa) ▷ Vd ⊗≫ 𝟙 _) ≫ (V ⊗ Ao) ◁ e'.inv := by
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← comp_whiskerRight, Iso.inv_hom_id,
      id_whiskerRight, Category.comp_id]
  rw [h2, hC]
  simp only [Category.assoc, Category.id_comp]
  rw [← reassoc_of% hE, Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc]
  have h3 : (ηa ≫ k₃.inv) ▷ Vd ≫ k₃.hom ▷ Vd = ηa ▷ Vd := by
    rw [← comp_whiskerRight, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  simp only [Category.assoc, hA', reassoc_of% h3]
  monoidal

/-- The value of the layer of a cup of the duality. -/
theorem value_map_cup (V : C) :
    (StringDiagram.value PlanarPiece.value).map (planarLayer [] (cup V) [] [] [V, Vᘁ]) =
      η_ V Vᘁ := by
  erw [value_map_planarLayer]
  simp only [layerValue, PlanarPiece.value, PlanarPiece.cup, rowAppend, rowObj, PlanarPiece.dom,
    PlanarPiece.cod, List.nil_append, Iso.symm_hom, Iso.symm_inv, Iso.trans_inv,
    whiskerLeftIso_inv]
  monoidal

/-- The value of the cups of the duality for the strands `a` is the coevaluation of the pairing
of the row. -/
theorem value_map_rowCups : ∀ a : List C,
    (StringDiagram.value PlanarPiece.value).map (rowCups a) =
      @ExactPairing.coevaluation C _ _ _ _ (rowPairing a) ≫ (rowAppend a (dualRow a)).inv
  | [] => by
    show 𝟙 (𝟙_ C) = (ρ_ (𝟙_ C)).inv ≫ (λ_ (𝟙_ C)).hom
    rw [unitors_equal, Iso.inv_hom_id]
  | V :: a => by
    have ih := value_map_rowCups a
    have h2 := value_map_leftStrands PlanarPiece.value [V]
      ((rightStrands [Vᘁ]).map (rowCups a))
    rw [value_map_rightStrands, ih] at h2
    rw [rowCups]
    refine (Functor.map_comp _ _ _).trans ?_
    refine (congrArg₂ (· ≫ ·) (value_map_cup V) ((Functor.map_comp _ _ _).trans
      (congrArg₂ (· ≫ ·) h2 (eqToHom_map _ _)))).trans ?_
    exact cups_step (η_ V Vᘁ) _ (rowAppend [V] ((a ++ dualRow a) ++ [Vᘁ]))
      (rowAppend (a ++ dualRow a) [Vᘁ]) (rowAppend a (dualRow a)) (rowAppend [V] a)
      (rowAppend (dualRow a) [Vᘁ]) (rowAppend (V :: a) (dualRow a ++ [Vᘁ]))
      (rowAppend a (dualRow a ++ [Vᘁ])) (rowAppend [V] (a ++ (dualRow a ++ [Vᘁ])))
      (eqToHom (congrArg rowObj (List.append_assoc a (dualRow a) [Vᘁ]))) _ _ rfl
      (rowAppend_assoc a (dualRow a) [Vᘁ]) (rowAppend_cons_hom V a (dualRow a ++ [Vᘁ]))
      (rowAppend_singleton_eqToHom V (List.append_assoc a (dualRow a) [Vᘁ]))

omit [RightRigidCategory C] [PivotalCategoryB C] in
private theorem pivotalCaps_step {B' Bo W Wd S0 S1 S2 S3 S4 S5 S6 : C} (εW : W ⊗ Wd ⟶ 𝟙_ C)
    (εb : Bo ⊗ B' ⟶ 𝟙_ C) (k₁ : S1 ≅ W ⊗ S2) (k₂ : S2 ≅ S4 ⊗ Wd) (k₃ : S4 ≅ Bo ⊗ B')
    (e : S3 ≅ W ⊗ Bo) (e' : S5 ≅ B' ⊗ Wd) (m : S0 ≅ S3 ⊗ S5) (n : S6 ≅ Bo ⊗ S5)
    (c : S0 ≅ W ⊗ S6) (u : S2 ⟶ S6) (w : S0 ⟶ S1) (w' : S1 ⟶ S0) (j : W ⊗ Wd ⟶ W ⊗ Wd)
    (hj : j = 𝟙 _) (hw : w ≫ w' = 𝟙 S0)
    (hA : k₂.hom ≫ k₃.hom ▷ Wd = u ≫ n.hom ≫ Bo ◁ e'.hom ≫ (α_ Bo B' Wd).inv)
    (hC : m.hom ≫ e.hom ▷ S5 = c.hom ≫ W ◁ n.hom ≫ (α_ W Bo S5).inv)
    (hE : k₁.hom ≫ W ◁ u = w' ≫ c.hom) :
    w ≫ (k₁.hom ≫ W ◁ (k₂.hom ≫ (k₃.hom ≫ εb) ▷ Wd ≫ (λ_ Wd).hom) ≫ j) ≫ εW =
      m.hom ≫ S3 ◁ e'.hom ≫ e.hom ▷ (B' ⊗ Wd) ≫ (𝟙 _ ⊗≫ W ◁ (εb ▷ Wd) ⊗≫ εW) := by
  subst hj
  have h3 : k₂.hom ≫ (k₃.hom ≫ εb) ▷ Wd =
      u ≫ n.hom ≫ Bo ◁ e'.hom ≫ (α_ Bo B' Wd).inv ≫ εb ▷ Wd := by
    rw [comp_whiskerRight, reassoc_of% hA]
  have h4 : m.hom ≫ S3 ◁ e'.hom ≫ e.hom ▷ (B' ⊗ Wd) =
      c.hom ≫ W ◁ n.hom ≫ (α_ W Bo S5).inv ≫ (W ⊗ Bo) ◁ e'.hom := by
    rw [whisker_exchange, reassoc_of% hC]
  rw [reassoc_of% h4, reassoc_of% h3, MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc, Category.id_comp]
  rw [reassoc_of% hE, reassoc_of% hw]
  congr 1
  monoidal

/-- The value of the layer of a cap of the pivotal structure. -/
theorem value_map_pivotalCap (W : C) :
    (StringDiagram.value PlanarPiece.value).map (planarLayer [] (pivotalCap W) [] [W, Wᘁ] []) =
      (pivotalIso W).hom ▷ Wᘁ ≫ ε_ Wᘁ Wᘁᘁ := by
  erw [value_map_planarLayer]
  simp only [layerValue, PlanarPiece.value, PlanarPiece.pivotalCap, rowAppend, rowObj,
    PlanarPiece.dom, PlanarPiece.cod, List.nil_append, Iso.symm_hom, Iso.symm_inv, Iso.trans_hom,
    whiskerLeftIso_hom]
  monoidal

/-- The value of the caps of the pivotal structure for the strands `b` is the evaluation of
the left pairing of the row. -/
theorem value_map_rowPivotalCaps : ∀ b : List C,
    (StringDiagram.value PlanarPiece.value).map (rowPivotalCaps b) =
      (rowAppend b (dualRow b)).hom ≫ @ExactPairing.evaluation C _ _ _ _ (rowLeftPairing b)
  | [] => by
    show 𝟙 (𝟙_ C) = (λ_ (𝟙_ C)).inv ≫ (ρ_ (𝟙_ C)).hom
    rw [← unitors_equal, Iso.inv_hom_id]
  | W :: b => by
    have ih := value_map_rowPivotalCaps b
    have h2 := value_map_leftStrands PlanarPiece.value [W]
      ((rightStrands [Wᘁ]).map (rowPivotalCaps b))
    rw [value_map_rightStrands, ih] at h2
    rw [rowPivotalCaps]
    refine (Functor.map_comp _ _ _).trans ?_
    refine (congrArg₂ (· ≫ ·) (eqToHom_map _ _) ((Functor.map_comp _ _ _).trans
      (congrArg₂ (· ≫ ·) h2 (value_map_pivotalCap W)))).trans ?_
    exact pivotalCaps_step _ _ (rowAppend [W] ((b ++ dualRow b) ++ [Wᘁ]))
      (rowAppend (b ++ dualRow b) [Wᘁ]) (rowAppend b (dualRow b)) (rowAppend [W] b)
      (rowAppend (dualRow b) [Wᘁ]) (rowAppend (W :: b) (dualRow b ++ [Wᘁ]))
      (rowAppend b (dualRow b ++ [Wᘁ])) (rowAppend [W] (b ++ (dualRow b ++ [Wᘁ])))
      (eqToHom (congrArg rowObj (List.append_assoc b (dualRow b) [Wᘁ]))) _
      (eqToHom (congrArg (fun l => rowObj (W :: l)) (List.append_assoc b (dualRow b) [Wᘁ])))
      _ rfl ((eqToHom_trans _ _).trans (eqToHom_refl _ _))
      (rowAppend_assoc b (dualRow b) [Wᘁ]) (rowAppend_cons_hom W b (dualRow b ++ [Wᘁ]))
      (rowAppend_singleton_eqToHom W (List.append_assoc b (dualRow b) [Wᘁ]))

/-! ### The value of a coupon turned through 180 degrees -/

omit [RightRigidCategory C] [PivotalCategoryB C] in
private theorem eqToHom_rowObj_cons_cons (X Y : C) {l₁ l₂ : List C} (h : l₁ = l₂) :
    eqToHom (congrArg (fun l => rowObj (X :: Y :: l)) h) =
      X ◁ eqToHom (congrArg (fun l => rowObj (Y :: l)) h) := by
  subst h
  simp

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- The isomorphism for a row and the empty row is the unit isomorphism. -/
theorem eqToHom_comp_rowAppend_nil : ∀ a : List C,
    eqToHom (congrArg rowObj (List.append_nil a).symm) ≫ (rowAppend a []).hom =
      (ρ_ (rowObj a)).inv
  | [] => by
    show 𝟙 _ ≫ (λ_ (𝟙_ C)).inv = (ρ_ (𝟙_ C)).inv
    rw [Category.id_comp, unitors_inv_equal]
  | [X] => Category.id_comp _
  | X :: Y :: l => by
    have ih := eqToHom_comp_rowAppend_nil (Y :: l)
    have h1 : eqToHom (congrArg rowObj (List.append_nil (X :: Y :: l)).symm) =
        X ◁ eqToHom (congrArg rowObj (List.append_nil (Y :: l)).symm) :=
      eqToHom_rowObj_cons_cons X Y (List.append_nil l).symm
    rw [h1]
    show X ◁ _ ≫ X ◁ (rowAppend (Y :: l) []).hom ≫ (α_ X (rowObj (Y :: l)) (𝟙_ C)).inv = _
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, ih]
    monoidal

omit [RightRigidCategory C] [PivotalCategoryB C] in
private theorem rightTurn_aux {X X' Y Y' S1 S2 S3 S4 S5 S6 S7 : C} (η : 𝟙_ C ⟶ X ⊗ X')
    (ε : Y' ⊗ Y ⟶ 𝟙_ C) (f : X ⟶ Y) (r₁ : S1 ≅ Y' ⊗ 𝟙_ C) (i₂ : S2 ≅ X ⊗ X')
    (i₃ : S3 ≅ Y' ⊗ S2) (i₄ : S4 ≅ Y ⊗ X') (i₅ : S5 ≅ Y' ⊗ S4) (i₆ : S6 ≅ S7 ⊗ X')
    (i₇ : S7 ≅ Y' ⊗ Y) (t₁ : Y' ⟶ S1) (v₁ : S3 ⟶ S3) (v₂ : S5 ⟶ S6) (u : S6 ⟶ S5)
    (h₁ : t₁ ≫ r₁.hom = (ρ_ Y').inv) (hv₁ : v₁ = 𝟙 S3) (hv₂ : v₂ ≫ u = 𝟙 S5)
    (hA : i₆.hom ≫ i₇.hom ▷ X' = u ≫ i₅.hom ≫ Y' ◁ i₄.hom ≫ (α_ Y' Y X').inv) :
    t₁ ≫ (r₁.hom ≫ Y' ◁ (η ≫ i₂.inv) ≫ i₃.inv) ≫
        (v₁ ≫ (i₃.hom ≫ Y' ◁ (i₂.hom ≫ f ▷ X' ≫ i₄.inv) ≫ i₅.inv) ≫ v₂) ≫
        i₆.hom ≫ (i₇.hom ≫ ε) ▷ X' ≫ (λ_ X').hom =
      (ρ_ Y').inv ≫ Y' ◁ η ≫ Y' ◁ f ▷ X' ≫ (α_ Y' Y X').inv ≫ ε ▷ X' ≫ (λ_ X').hom := by
  subst hv₁
  simp only [Category.assoc, Category.id_comp, MonoidalCategory.whiskerLeft_comp,
    comp_whiskerRight, reassoc_of% h₁, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc,
    reassoc_of% hA, reassoc_of% hv₂]

/-- The value of a coupon turned through 180 degrees to the right is the right mate of its
morphism, for the pairings of the rows. -/
theorem value_map_rightTurn (a b : List C) (f : rowObj a ⟶ rowObj b) :
    (StringDiagram.value PlanarPiece.value).map (rightTurn a b f) =
      @Pivotal.rightMate C _ _ (rowObj a) (rowObj (dualRow a)) (rowObj b) (rowObj (dualRow b))
        (rowPairing a) (rowPairing b) f := by
  have h2 := value_map_leftStrands PlanarPiece.value (dualRow b) (rowCups a)
  rw [value_map_rowCups] at h2
  have h4 := value_map_rightStrands PlanarPiece.value (dualRow a) (rowCaps b)
  rw [value_map_rowCaps] at h4
  rw [rightTurn]
  refine (Functor.map_comp _ _ _).trans ?_
  refine (congrArg₂ (· ≫ ·) (eqToHom_map _ _) ((Functor.map_comp _ _ _).trans
    (congrArg₂ (· ≫ ·) h2 ((Functor.map_comp _ _ _).trans
      (congrArg₂ (· ≫ ·) (value_map_toPath _ _) h4))))).trans ?_
  exact rightTurn_aux _ _ f (rowAppend (dualRow b) []) (rowAppend a (dualRow a))
    (rowAppend (dualRow b) (a ++ dualRow a)) (rowAppend b (dualRow a))
    (rowAppend (dualRow b) (b ++ dualRow a)) (rowAppend (dualRow b ++ b) (dualRow a))
    (rowAppend (dualRow b) b) _ _ _
    (eqToHom (congrArg rowObj (List.append_assoc (dualRow b) b (dualRow a))))
    (eqToHom_comp_rowAppend_nil (dualRow b)) rfl ((eqToHom_trans _ _).trans (eqToHom_refl _ _))
    (rowAppend_assoc (dualRow b) b (dualRow a))

omit [RightRigidCategory C] [PivotalCategoryB C] in
private theorem leftTurn_aux {X X' Y Y' T2 T3 T4 T5 T6 T7 T8 : C} (η : 𝟙_ C ⟶ X' ⊗ X)
    (ε : Y ⊗ Y' ⟶ 𝟙_ C) (f : X ⟶ Y) (r : T8 ≅ X' ⊗ 𝟙_ C) (j₂ : T2 ≅ X ⊗ Y')
    (j₃ : T3 ≅ X' ⊗ T2) (j₄ : T4 ≅ Y ⊗ Y') (j₅ : T5 ≅ X' ⊗ T4) (j₆ : T6 ≅ T7 ⊗ Y')
    (j₇ : T7 ≅ X' ⊗ X) (t : T8 ⟶ X') (u : T6 ⟶ T3) (v₂ : T5 ⟶ T5)
    (h₁ : r.inv ≫ t = (ρ_ X').hom) (hv₂ : v₂ = 𝟙 T5)
    (hA : j₆.hom ≫ j₇.hom ▷ Y' = u ≫ j₃.hom ≫ X' ◁ j₂.hom ≫ (α_ X' X Y').inv) :
    ((λ_ Y').inv ≫ (η ≫ j₇.inv) ▷ Y' ≫ j₆.inv) ≫
        (u ≫ (j₃.hom ≫ X' ◁ (j₂.hom ≫ f ▷ Y' ≫ j₄.inv) ≫ j₅.inv) ≫ v₂) ≫
        (j₅.hom ≫ X' ◁ (j₄.hom ≫ ε) ≫ r.inv) ≫ t =
      (λ_ Y').inv ≫ η ▷ Y' ≫ (X' ◁ f) ▷ Y' ≫ (α_ X' Y Y').hom ≫ X' ◁ ε ≫ (ρ_ X').hom := by
  subst hv₂
  have hA' : j₇.inv ▷ Y' ≫ j₆.inv ≫ u ≫ j₃.hom ≫ X' ◁ j₂.hom = (α_ X' X Y').hom := by
    have h := congrArg (· ≫ (α_ X' X Y').hom) hA
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h
    rw [← h, Iso.inv_hom_id_assoc, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight,
      Category.id_comp]
  rw [associator_naturality_middle_assoc]
  simp only [Category.assoc, Category.comp_id, MonoidalCategory.whiskerLeft_comp,
    comp_whiskerRight, reassoc_of% hA', h₁, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc]

/-- The value of a coupon turned through 180 degrees to the left is the left mate of its
morphism, for the left pairings of the rows. -/
theorem value_map_leftTurn (a b : List C) (f : rowObj a ⟶ rowObj b) :
    (StringDiagram.value PlanarPiece.value).map (leftTurn a b f) =
      @Pivotal.leftMate C _ _ (rowObj a) (rowObj (dualRow a)) (rowObj b) (rowObj (dualRow b))
        (rowLeftPairing a) (rowLeftPairing b) f := by
  have h2 := value_map_rightStrands PlanarPiece.value (dualRow b) (rowPivotalCups a)
  rw [value_map_rowPivotalCups] at h2
  have h4 := value_map_leftStrands PlanarPiece.value (dualRow a) (rowPivotalCaps b)
  rw [value_map_rowPivotalCaps] at h4
  rw [leftTurn]
  refine (Functor.map_comp _ _ _).trans ?_
  refine (congrArg₂ (· ≫ ·) h2 ((Functor.map_comp _ _ _).trans
    (congrArg₂ (· ≫ ·) (value_map_toPath _ _) ((Functor.map_comp _ _ _).trans
      (congrArg₂ (· ≫ ·) h4 (eqToHom_map _ _)))))).trans ?_
  have h₁ : (rowAppend (dualRow a) []).inv ≫
      eqToHom (congrArg rowObj (List.append_nil (dualRow a))) = (ρ_ (rowObj (dualRow a))).hom := by
    have h := eqToHom_comp_rowAppend_nil (dualRow a)
    rw [← cancel_epi (eqToHom (congrArg rowObj (List.append_nil (dualRow a)).symm) ≫
      (rowAppend (dualRow a) []).hom), Category.assoc, Iso.hom_inv_id_assoc, eqToHom_trans,
      eqToHom_refl, h, Iso.inv_hom_id]
  exact leftTurn_aux _ _ f (rowAppend (dualRow a) []) (rowAppend a (dualRow b))
    (rowAppend (dualRow a) (a ++ dualRow b)) (rowAppend b (dualRow b))
    (rowAppend (dualRow a) (b ++ dualRow b)) (rowAppend (dualRow a ++ a) (dualRow b))
    (rowAppend (dualRow a) a) _
    (eqToHom (congrArg rowObj (List.append_assoc (dualRow a) a (dualRow b)))) _ h₁ rfl
    (rowAppend_assoc (dualRow a) a (dualRow b))

/-- A coupon turned through 180 degrees to the right and the same coupon turned through 180
degrees to the left denote the same morphism. -/
theorem value_map_rightTurn_eq_leftTurn (a b : List C) (f : rowObj a ⟶ rowObj b) :
    (StringDiagram.value PlanarPiece.value).map (rightTurn a b f) =
      (StringDiagram.value PlanarPiece.value).map (leftTurn a b f) := by
  have h : @Pivotal.rightMate C _ _ (rowObj a) (rowObj (dualRow a)) (rowObj b)
      (rowObj (dualRow b)) (rowPairing a) (rowPairing b) f =
      @Pivotal.leftMate C _ _ (rowObj a) (rowObj (dualRow a)) (rowObj b) (rowObj (dualRow b))
        (rowLeftPairing a) (rowLeftPairing b) f :=
    @matesAgree_of_matesAgree_id C _ _ _ _ (rowObj a) (rowObj (dualRow a)) (rowObj b)
      (rowObj (dualRow b)) (rowPairing a) (rowLeftPairing a) (rowPairing b) (rowLeftPairing b)
      (matesAgree_id_row a) (matesAgree_id_row b) f
  exact (value_map_rightTurn a b f).trans (h.trans (value_map_leftTurn a b f).symm)

end Turn

/-- The relation between the diagrams that denote the same morphism contains the moves of
isotopy. -/
theorem containsPlanarMoves_value_eq :
    ContainsPlanarMoves C fun _ _ d e =>
      (StringDiagram.value PlanarPiece.value).map d =
        (StringDiagram.value PlanarPiece.value).map e := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p a b d e ih
    exact (value_map_leftStrands _ _ d).trans
      ((congrArg (fun t => _ ≫ rowObj p ◁ t ≫ _) ih).trans (value_map_leftStrands _ _ e).symm)
  · intro q a b d e ih
    exact (value_map_rightStrands _ _ d).trans
      ((congrArg (fun t => _ ≫ t ▷ rowObj q ≫ _) ih).trans (value_map_rightStrands _ _ e).symm)
  · intro a a' b b' d e
    refine (Functor.map_comp _ _ _).trans (Eq.trans ?_ (Functor.map_comp _ _ _).symm)
    exact (congrArg₂ (· ≫ ·) (value_map_rightStrands _ _ d) (value_map_leftStrands _ _ e)).trans
      ((exchange_aux _ _ (rowAppend _ _) (rowAppend _ _) (rowAppend _ _) (rowAppend _ _)).trans
        (congrArg₂ (· ≫ ·) (value_map_leftStrands _ _ e) (value_map_rightStrands _ _ d)).symm)
  · intro V
    simp only [Functor.map_comp, Functor.map_id]
    repeat erw [value_map_planarLayer]
    simp [layerValue, PlanarPiece.value, PlanarPiece.cap, PlanarPiece.cup, rowAppend, rowObj,
      PlanarPiece.dom, PlanarPiece.cod]
  · intro V
    simp only [Functor.map_comp, Functor.map_id]
    repeat erw [value_map_planarLayer]
    simp [layerValue, PlanarPiece.value, PlanarPiece.cap, PlanarPiece.cup, rowAppend, rowObj,
      PlanarPiece.dom, PlanarPiece.cod]
  · intro V
    simp only [Functor.map_comp, Functor.map_id]
    repeat erw [value_map_planarLayer]
    simp [layerValue, PlanarPiece.value, PlanarPiece.pivotalCap, PlanarPiece.pivotalCup,
      rowAppend, rowObj, PlanarPiece.dom, PlanarPiece.cod]
    have h := @ExactPairing.coevaluation_evaluation C _ _ (Vᘁ) V (leftDualPairing V)
    rw [leftDualPairing_coevaluation, leftDualPairing_evaluation] at h
    simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc] at h
    rw [reassoc_of% h]
    simp
  · intro V
    simp only [Functor.map_comp, Functor.map_id]
    repeat erw [value_map_planarLayer]
    simp [layerValue, PlanarPiece.value, PlanarPiece.pivotalCap, PlanarPiece.pivotalCup,
      rowAppend, rowObj, PlanarPiece.dom, PlanarPiece.cod]
  · exact value_map_rightTurn_eq_leftTurn
  · intro a φ
    rfl

variable (C) in
/-- The graphical calculus of planar diagrams of a pivotal category `C`, and so of a spherical
category: the functor that sends a planar diagram without crossings, with strands labelled by
objects of `C` and coupons labelled by morphisms of `C`, taken up to isotopy of the plane, to
the morphism that it denotes.

A diagram with strands labelled `V₁, …, Vₖ` at its lower edge and `W₁, …, Wₙ` at its upper edge
denotes a morphism `V₁ ⊗ ⋯ ⊗ Vₖ ⟶ W₁ ⊗ ⋯ ⊗ Wₙ`.  Every strand is read as running up: a strand
that runs down and carries the label `V` is a strand that runs up and carries `V*`.  A diagram
is cut into layers, the lowest first, and denotes the composite of its layers, the lower one
applied first; a layer holds one piece, between vertical strands on its left and on its
right, and denotes the tensor product, the left factor first, of the identities of these
strands with the morphism of the piece; a vertical strand labelled `V` denotes the identity of
`V`.  The pieces are:

* the rectangular coupon of a morphism `f : A₁ ⊗ ⋯ ⊗ Aₚ ⟶ B₁ ⊗ ⋯ ⊗ B_q`, with the strands
  `A₁, …, Aₚ` entering from below and `B₁, …, B_q` leaving above, which denotes `f`;
* the cap and the cup which denote the evaluation `ev_V : V* ⊗ V ⟶ 𝟙` and the coevaluation
  `coev_V : 𝟙 ⟶ V ⊗ V*`;
* the cap and the cup which denote their pivotal counterparts `V ⊗ V* ⟶ 𝟙` and `𝟙 ⟶ V* ⊗ V`:
  the evaluation and the coevaluation of `V*`, with `V**` identified with `V` by the pivotal
  structure;
* the circular coupon of a morphism `φ : 𝟙 ⟶ V₁ ⊗ ⋯ ⊗ Vₙ`, with the strands `V₁, …, Vₙ`
  leaving it, which is read as the rectangular coupon of `φ` with no strand entering and
  denotes `φ`.

The diagrams are taken up to isotopy of the plane fixing their ends: two diagrams cut into
layers are the same morphism of the category of diagrams when moves of `PlanarMove` lead from
one to the other: the exchange of heights of two parts side by side, the straightening of a
zigzag, and the turn of a coupon, with all its strands, through 180 degrees to the right or to
the left, so that a coupon turned through 360 degrees is the coupon.  By
`containsPlanarMoves_value_eq` the morphism does not depend on the decomposition or on the
isotopy.  There is no braiding, and the diagrams have no crossings.

See more: kirillov-balsam-turaev-viro-extended-tqft p.3

Convention: isotopy of the plane is combinatorial: the moves of `PlanarMove` on diagrams cut into layers; `C` is any pivotal category (`CategoryTheory.PivotalCategoryB`), not asked to be strict nor spherical: `V**` is identified with `V` by the pivotal isomorphism; the dual `V*` is the right dual of Mathlib; rows are bracketed to the right, with the unit object for the empty row; the moves are the exchange of heights, the four zigzags, the turn of a coupon with all its strands, and the reading of a circular coupon as a rectangular one. -/
def planarCalculus : Quotient (PlanarMove C) ⥤ C :=
  Quotient.lift (PlanarMove C) (StringDiagram.value PlanarPiece.value)
    fun _ _ _ _ h => h _ containsPlanarMoves_value_eq

end PivotalCategoryB

end CategoryTheory
