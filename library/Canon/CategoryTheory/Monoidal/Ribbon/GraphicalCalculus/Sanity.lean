/-
Tests for the ribbon graphical calculus of a balanced monoidal category.
-/
import Canon.CategoryTheory.Monoidal.Ribbon.GraphicalCalculus
import Canon.CategoryTheory.Monoidal.Fusion.Multiplicity
import Canon.Lemmas.TensorCat.PointedTwoPow

/-!
# Tests for the ribbon graphical calculus of a balanced monoidal category

* The pieces: a box denotes its morphism, the crossing of two ribbons the braiding or the
  inverse of the braiding in the other order, the full twist of a ribbon the twist or its
  inverse; the crossing and the full twist of bundles of ribbons denote the braiding and the
  twist of the tensor products.
* Diagrams: stacking denotes composition and parallel ribbons beside a piece denote the tensor
  product with identities; two boxes side by side may be drawn in either order.
* The moves of ribbons hold for the morphisms: the second and the third Reidemeister move, the
  slide of a box through a crossing and through a full twist, and the full twist of a bundle of
  two ribbons is the double crossing of the two ribbons followed by the full twist of each.
* In the pointed category of the bicharacter `2 ^ (m * n)` on the integers the crossing over
  and the crossing under denote different morphisms, a full twist is not a straight ribbon, the
  two senses of a full twist differ, and turning a bundle of two ribbons together differs from
  twisting each of the two ribbons.
-/

namespace CategoryTheory.BalancedCategory.RibbonCalculusSanity

open MonoidalCategory StringDiagram RibbonPiece

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [BalancedCategory C]

/-- A row of ribbons, as an object of the category of ribbon diagrams. -/
def row (a : List C) : Paths (Rows (RibbonPiece.dom (C := C)) RibbonPiece.cod) :=
  a

/-- The diagram of one layer: the piece `x` between the ribbons `p` and the ribbons `q`, from
the row `a` to the row `b`. -/
def layer (p : List C) (x : RibbonPiece C) (q : List C) (a b : List C)
    (ha : p ++ (x.dom ++ q) = a := by exact id rfl)
    (hb : p ++ (x.cod ++ q) = b := by exact id rfl) :
    row a ⟶ row b :=
  Quiver.Hom.toPath ⟨(p, x, q), ha, hb⟩

/-- The calculus sends a row to the tensor product of its labels. -/
@[simp]
theorem ribbonCalculus_obj (a : List C) : (ribbonCalculus C).obj (row a) = rowObj a :=
  rfl

/-- The calculus sends a row to the iterated tensor product of its labels, in the sense of
`CategoryTheory.MonoidalCategory.tensorList`. -/
theorem ribbonCalculus_obj_eq_tensorList :
    ∀ a : List C, (ribbonCalculus C).obj (row a) = tensorList a
  | [] => rfl
  | [_] => rfl
  | X :: Y :: a => congrArg (X ⊗ ·) (ribbonCalculus_obj_eq_tensorList (Y :: a))

/-- The calculus sends a diagram of one layer to the value of the layer. -/
theorem ribbonCalculus_map_layer (p : List C) (x : RibbonPiece C) (q : List C) :
    (ribbonCalculus C).map (layer p x q _ _ rfl rfl) = layerValue RibbonPiece.value (p, x, q) :=
  (Paths.lift_toPath _ _).trans ((Category.id_comp _).trans (Category.comp_id _))

/-! ### The pieces -/

/-- A box denotes its morphism. -/
theorem ribbonCalculus_map_box {X Y : C} (f : X ⟶ Y) :
    (ribbonCalculus C).map (layer [] (box [X] [Y] f) [] [X] [Y]) = f := by
  repeat erw [ribbonCalculus_map_layer]
  simp [layerValue, RibbonPiece.value, box, rowAppend, rowObj, RibbonPiece.dom, RibbonPiece.cod]

/-- The crossing of the ribbon of `X` over the ribbon of `Y` denotes the braiding `c_{X,Y}`. -/
theorem ribbonCalculus_map_cross (X Y : C) :
    (ribbonCalculus C).map (layer [] (cross [X] [Y] true) [] [X, Y] [Y, X]) = (β_ X Y).hom := by
  repeat erw [ribbonCalculus_map_layer]
  simp [layerValue, RibbonPiece.value, cross, rowAppend, rowObj, RibbonPiece.dom, RibbonPiece.cod]

/-- The crossing of the ribbon of `X` under the ribbon of `Y` denotes the inverse of the
braiding `c_{Y,X}`. -/
theorem ribbonCalculus_map_cross_under (X Y : C) :
    (ribbonCalculus C).map (layer [] (cross [X] [Y] false) [] [X, Y] [Y, X]) = (β_ Y X).inv := by
  repeat erw [ribbonCalculus_map_layer]
  simp [layerValue, RibbonPiece.value, cross, rowAppend, rowObj, RibbonPiece.dom, RibbonPiece.cod]

/-- The full twist of the ribbon of `X` denotes the twist `θ_X`. -/
theorem ribbonCalculus_map_fullTwist (X : C) :
    (ribbonCalculus C).map (layer [] (fullTwist [X] true) [] [X] [X]) = (twist X).hom := by
  repeat erw [ribbonCalculus_map_layer]
  simp [layerValue, RibbonPiece.value, fullTwist, rowAppend, rowObj, RibbonPiece.dom,
    RibbonPiece.cod]

/-- The full twist of the ribbon of `X` in the other sense denotes the inverse of `θ_X`. -/
theorem ribbonCalculus_map_fullTwist_inv (X : C) :
    (ribbonCalculus C).map (layer [] (fullTwist [X] false) [] [X] [X]) = (twist X).inv := by
  repeat erw [ribbonCalculus_map_layer]
  simp [layerValue, RibbonPiece.value, fullTwist, rowAppend, rowObj, RibbonPiece.dom,
    RibbonPiece.cod]

/-- The full twist of the bundle of the ribbons of `X` and of `Y`, turned together, denotes the
twist of the tensor product `X ⊗ Y`. -/
theorem ribbonCalculus_map_fullTwist_bundle (X Y : C) :
    (ribbonCalculus C).map (layer [] (fullTwist [X, Y] true) [] [X, Y] [X, Y]) =
      (twist (X ⊗ Y)).hom := by
  repeat erw [ribbonCalculus_map_layer]
  simp [layerValue, RibbonPiece.value, fullTwist, rowAppend, rowObj, RibbonPiece.dom,
    RibbonPiece.cod]

/-- The crossing of the ribbon of `X` over the bundle of the ribbons of `Y` and of `Z` denotes
the braiding of `X` and of the tensor product `Y ⊗ Z`. -/
theorem ribbonCalculus_map_cross_bundle (X Y Z : C) :
    (ribbonCalculus C).map (layer [] (cross [X] [Y, Z] true) [] [X, Y, Z] [Y, Z, X]) =
      (β_ X (Y ⊗ Z)).hom ≫ (α_ Y Z X).hom := by
  repeat erw [ribbonCalculus_map_layer]
  simp [layerValue, RibbonPiece.value, cross, rowAppend, rowObj, RibbonPiece.dom, RibbonPiece.cod]

/-! ### Diagrams -/

/-- Stacking denotes composition: the diagram `d` followed by the diagram `e` denotes the
composite of the morphisms of `d` and of `e`. -/
theorem ribbonCalculus_map_stack {a b c : List C} (d : row a ⟶ row b) (e : row b ⟶ row c) :
    (ribbonCalculus C).map (d ≫ e) = (ribbonCalculus C).map d ≫ (ribbonCalculus C).map e :=
  Functor.map_comp _ _ _

/-- The diagram without layers denotes the identity. -/
theorem ribbonCalculus_map_empty (a : List C) :
    (ribbonCalculus C).map (𝟙 (row a)) = 𝟙 (rowObj a) :=
  Functor.map_id _ _

/-- Parallel ribbons beside a piece denote the tensor product with identities: a box of `f`
with the ribbon of `W` on its left and the ribbon of `Z` on its right denotes `W ⊗ f ⊗ Z`. -/
theorem ribbonCalculus_map_box_between {X Y : C} (W Z : C) (f : X ⟶ Y) :
    (ribbonCalculus C).map (layer [W] (box [X] [Y] f) [Z] [W, X, Z] [W, Y, Z]) =
      W ◁ f ▷ Z := by
  repeat erw [ribbonCalculus_map_layer]
  simp [layerValue, RibbonPiece.value, box, rowAppend, rowObj, RibbonPiece.dom, RibbonPiece.cod]

/-- Two boxes side by side denote the tensor product of their morphisms, in whichever order
the two boxes are drawn. -/
theorem ribbonCalculus_map_box_beside {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    (ribbonCalculus C).map (layer [] (box [X] [X'] f) [Y] [X, Y] [X', Y] ≫
        layer [X'] (box [Y] [Y'] g) [] [X', Y] [X', Y']) = f ⊗ₘ g ∧
      (ribbonCalculus C).map (layer [X] (box [Y] [Y'] g) [] [X, Y] [X, Y'] ≫
        layer [] (box [X] [X'] f) [Y'] [X, Y'] [X', Y']) = f ⊗ₘ g := by
  constructor
  · simp only [Functor.map_comp]
    repeat erw [ribbonCalculus_map_layer]
    simp [layerValue, RibbonPiece.value, box, rowAppend, rowObj, RibbonPiece.dom,
      RibbonPiece.cod, MonoidalCategory.tensorHom_def]
  · simp only [Functor.map_comp]
    repeat erw [ribbonCalculus_map_layer]
    simp [layerValue, RibbonPiece.value, box, rowAppend, rowObj, RibbonPiece.dom,
      RibbonPiece.cod, MonoidalCategory.tensorHom_def']

/-! ### The moves of ribbons -/

/-- The second Reidemeister move: a crossing followed by the crossing back, the same ribbon
staying over, denotes the identity. -/
theorem ribbonCalculus_map_cross_cross_under (X Y : C) :
    (ribbonCalculus C).map (layer [] (cross [X] [Y] true) [] [X, Y] [Y, X] ≫
        layer [] (cross [Y] [X] false) [] [Y, X] [X, Y]) =
      (ribbonCalculus C).map (𝟙 (row [X, Y])) := by
  simp only [Functor.map_comp, Functor.map_id]
  repeat erw [ribbonCalculus_map_layer]
  simp [layerValue, RibbonPiece.value, cross, rowAppend, rowObj, RibbonPiece.dom, RibbonPiece.cod]

/-- The third Reidemeister move, for three ribbons of which the first passes over the other
two and the third under the other two. -/
theorem ribbonCalculus_map_reidemeister_three (X Y Z : C) :
    (ribbonCalculus C).map (layer [] (cross [X] [Y] true) [Z] [X, Y, Z] [Y, X, Z] ≫
        layer [Y] (cross [X] [Z] true) [] [Y, X, Z] [Y, Z, X] ≫
        layer [] (cross [Y] [Z] true) [X] [Y, Z, X] [Z, Y, X]) =
      (ribbonCalculus C).map (layer [X] (cross [Y] [Z] true) [] [X, Y, Z] [X, Z, Y] ≫
        layer [] (cross [X] [Z] true) [Y] [X, Z, Y] [Z, X, Y] ≫
        layer [Z] (cross [X] [Y] true) [] [Z, X, Y] [Z, Y, X]) := by
  simp only [Functor.map_comp]
  repeat erw [ribbonCalculus_map_layer]
  simp [layerValue, RibbonPiece.value, cross, rowAppend, rowObj, RibbonPiece.dom, RibbonPiece.cod]
  exact BraidedCategory.yang_baxter X Y Z

/-- A full twist followed by the full twist in the other sense denotes the identity. -/
theorem ribbonCalculus_map_fullTwist_fullTwist_inv (X : C) :
    (ribbonCalculus C).map (layer [] (fullTwist [X] true) [] [X] [X] ≫
        layer [] (fullTwist [X] false) [] [X] [X]) =
      (ribbonCalculus C).map (𝟙 (row [X])) := by
  simp only [Functor.map_comp, Functor.map_id]
  repeat erw [ribbonCalculus_map_layer]
  simp [layerValue, RibbonPiece.value, fullTwist, rowAppend, rowObj, RibbonPiece.dom,
    RibbonPiece.cod]

/-- The full twist of a bundle of two ribbons, turned together, denotes the same morphism as
the double crossing of the two ribbons followed by the full twist of each of them. -/
theorem ribbonCalculus_map_fullTwist_bundle_eq (X Y : C) :
    (ribbonCalculus C).map (layer [] (fullTwist [X, Y] true) [] [X, Y] [X, Y]) =
      (ribbonCalculus C).map (layer [] (cross [X] [Y] true) [] [X, Y] [Y, X] ≫
        layer [] (cross [Y] [X] true) [] [Y, X] [X, Y] ≫
        layer [] (fullTwist [X] true) [Y] [X, Y] [X, Y] ≫
        layer [X] (fullTwist [Y] true) [] [X, Y] [X, Y]) := by
  simp only [Functor.map_comp]
  repeat erw [ribbonCalculus_map_layer]
  simp [layerValue, RibbonPiece.value, cross, fullTwist, rowAppend, rowObj, RibbonPiece.dom,
    RibbonPiece.cod, twist_tensor, MonoidalCategory.tensorHom_def]

/-- The crossing of a ribbon over a bundle of two ribbons denotes the same morphism as the
crossing of the ribbon over the first of the two followed by its crossing over the second. -/
theorem ribbonCalculus_map_cross_bundle_eq (X Y Z : C) :
    (ribbonCalculus C).map (layer [] (cross [X] [Y, Z] true) [] [X, Y, Z] [Y, Z, X]) =
      (ribbonCalculus C).map (layer [] (cross [X] [Y] true) [Z] [X, Y, Z] [Y, X, Z] ≫
        layer [Y] (cross [X] [Z] true) [] [Y, X, Z] [Y, Z, X]) := by
  simp only [Functor.map_comp]
  repeat erw [ribbonCalculus_map_layer]
  simp [layerValue, RibbonPiece.value, cross, rowAppend, rowObj, RibbonPiece.dom, RibbonPiece.cod]

/-- A box slides through a full twist. -/
theorem ribbonCalculus_map_box_fullTwist {X Y : C} (f : X ⟶ Y) :
    (ribbonCalculus C).map (layer [] (box [X] [Y] f) [] [X] [Y] ≫
        layer [] (fullTwist [Y] true) [] [Y] [Y]) =
      (ribbonCalculus C).map (layer [] (fullTwist [X] true) [] [X] [X] ≫
        layer [] (box [X] [Y] f) [] [X] [Y]) := by
  simp only [Functor.map_comp]
  repeat erw [ribbonCalculus_map_layer]
  simp [layerValue, RibbonPiece.value, box, fullTwist, rowAppend, rowObj, RibbonPiece.dom,
    RibbonPiece.cod]
  exact twist_naturality f

/-- A box slides under a crossing: the box of `f` on the ribbon that passes under may be drawn
before the crossing or after it. -/
theorem ribbonCalculus_map_box_cross {X Y Z : C} (f : Y ⟶ Z) :
    (ribbonCalculus C).map (layer [X] (box [Y] [Z] f) [] [X, Y] [X, Z] ≫
        layer [] (cross [X] [Z] true) [] [X, Z] [Z, X]) =
      (ribbonCalculus C).map (layer [] (cross [X] [Y] true) [] [X, Y] [Y, X] ≫
        layer [] (box [Y] [Z] f) [X] [Y, X] [Z, X]) := by
  simp only [Functor.map_comp]
  repeat erw [ribbonCalculus_map_layer]
  simp [layerValue, RibbonPiece.value, box, cross, rowAppend, rowObj, RibbonPiece.dom,
    RibbonPiece.cod]

/-- A full twist slides through a crossing. -/
theorem ribbonCalculus_map_fullTwist_cross (X Y : C) :
    (ribbonCalculus C).map (layer [] (fullTwist [X] true) [Y] [X, Y] [X, Y] ≫
        layer [] (cross [X] [Y] true) [] [X, Y] [Y, X]) =
      (ribbonCalculus C).map (layer [] (cross [X] [Y] true) [] [X, Y] [Y, X] ≫
        layer [Y] (fullTwist [X] true) [] [Y, X] [Y, X]) := by
  simp only [Functor.map_comp]
  repeat erw [ribbonCalculus_map_layer]
  simp [layerValue, RibbonPiece.value, cross, fullTwist, rowAppend, rowObj, RibbonPiece.dom,
    RibbonPiece.cod]

/-! ### The pointed category of the bicharacter `2 ^ (m * n)` on the integers -/

section Model

open TensorCat

attribute [local instance] Pointed.twoPowBalanced

/-- The object of degree `n` of the pointed category of the bicharacter `2 ^ (m * n)`. -/
def pt (n : ℤ) : Pointed Bicharacter.twoPow :=
  ⟨n⟩

/-- The crossing of the ribbon of degree `m` over the ribbon of degree `n` denotes the scalar
`2 ^ (m * n)`. -/
theorem scalar_ribbonCalculus_map_cross (m n : ℤ) :
    Pointed.scalar ((ribbonCalculus (Pointed Bicharacter.twoPow)).map
      (layer [] (cross [pt m] [pt n] true) [] [pt m, pt n] [pt n, pt m])) = 2 ^ (m * n) := by
  rw [ribbonCalculus_map_cross]
  exact Pointed.scalar_twoPow_braiding_hom _ _

/-- The crossing of the ribbon of degree `m` under the ribbon of degree `n` denotes the scalar
`2 ^ (-(n * m))`. -/
theorem scalar_ribbonCalculus_map_cross_under (m n : ℤ) :
    Pointed.scalar ((ribbonCalculus (Pointed Bicharacter.twoPow)).map
      (layer [] (cross [pt m] [pt n] false) [] [pt m, pt n] [pt n, pt m])) = 2 ^ (-(n * m)) := by
  rw [ribbonCalculus_map_cross_under]
  exact Pointed.scalar_twoPow_braiding_inv _ _

/-- The full twist of the ribbon of degree `n` denotes the scalar `2 ^ (n * n)`. -/
theorem scalar_ribbonCalculus_map_fullTwist (n : ℤ) :
    Pointed.scalar ((ribbonCalculus (Pointed Bicharacter.twoPow)).map
      (layer [] (fullTwist [pt n] true) [] [pt n] [pt n])) = 2 ^ (n * n) := by
  rw [ribbonCalculus_map_fullTwist]
  exact Pointed.scalar_twoPow_twist_hom _

/-- The full twist in the other sense of the ribbon of degree `n` denotes the scalar
`2 ^ (-(n * n))`. -/
theorem scalar_ribbonCalculus_map_fullTwist_inv (n : ℤ) :
    Pointed.scalar ((ribbonCalculus (Pointed Bicharacter.twoPow)).map
      (layer [] (fullTwist [pt n] false) [] [pt n] [pt n])) = 2 ^ (-(n * n)) := by
  rw [ribbonCalculus_map_fullTwist_inv]
  exact Pointed.scalar_twoPow_twist_inv _

/-- The full twist of the bundle of two ribbons of degree `1`, turned together, denotes the
scalar `16`: the double crossing of the two ribbons gives `4` and the full twist of each of them
gives `2`. -/
theorem scalar_ribbonCalculus_map_fullTwist_bundle :
    Pointed.scalar ((ribbonCalculus (Pointed Bicharacter.twoPow)).map
      (layer [] (fullTwist [pt 1, pt 1] true) [] [pt 1, pt 1] [pt 1, pt 1])) = 16 := by
  rw [ribbonCalculus_map_fullTwist_bundle]
  refine (Pointed.scalar_twoPow_twist_hom _).trans ?_
  norm_num [pt]

/-- The crossing of a ribbon over a ribbon and its crossing under it denote different
morphisms. -/
theorem ribbonCalculus_map_cross_ne_cross_under :
    (ribbonCalculus (Pointed Bicharacter.twoPow)).map
        (layer [] (cross [pt 1] [pt 1] true) [] [pt 1, pt 1] [pt 1, pt 1]) ≠
      (ribbonCalculus (Pointed Bicharacter.twoPow)).map
        (layer [] (cross [pt 1] [pt 1] false) [] [pt 1, pt 1] [pt 1, pt 1]) := by
  intro h
  have h' := congrArg Pointed.scalar h
  rw [scalar_ribbonCalculus_map_cross, scalar_ribbonCalculus_map_cross_under] at h'
  norm_num at h'

/-- A ribbon is not a wire: a full twist of a ribbon does not denote the identity. -/
theorem ribbonCalculus_map_fullTwist_ne_id :
    (ribbonCalculus (Pointed Bicharacter.twoPow)).map
        (layer [] (fullTwist [pt 1] true) [] [pt 1] [pt 1]) ≠
      (ribbonCalculus (Pointed Bicharacter.twoPow)).map (𝟙 (row [pt 1])) := by
  intro h
  have h' := congrArg Pointed.scalar h
  rw [scalar_ribbonCalculus_map_fullTwist, Functor.map_id] at h'
  norm_num at h'

/-- The full twists of a ribbon in the two senses denote different morphisms. -/
theorem ribbonCalculus_map_fullTwist_ne_fullTwist_inv :
    (ribbonCalculus (Pointed Bicharacter.twoPow)).map
        (layer [] (fullTwist [pt 1] true) [] [pt 1] [pt 1]) ≠
      (ribbonCalculus (Pointed Bicharacter.twoPow)).map
        (layer [] (fullTwist [pt 1] false) [] [pt 1] [pt 1]) := by
  intro h
  have h' := congrArg Pointed.scalar h
  rw [scalar_ribbonCalculus_map_fullTwist, scalar_ribbonCalculus_map_fullTwist_inv] at h'
  norm_num at h'

/-- Turning a bundle of two ribbons together is not twisting each of the two ribbons: the
full twist of the bundle and the full twists of the two ribbons, one after the other, denote
different morphisms. -/
theorem ribbonCalculus_map_fullTwist_bundle_ne :
    (ribbonCalculus (Pointed Bicharacter.twoPow)).map
        (layer [] (fullTwist [pt 1, pt 1] true) [] [pt 1, pt 1] [pt 1, pt 1]) ≠
      (ribbonCalculus (Pointed Bicharacter.twoPow)).map
        (layer [] (fullTwist [pt 1] true) [pt 1] [pt 1, pt 1] [pt 1, pt 1] ≫
          layer [pt 1] (fullTwist [pt 1] true) [] [pt 1, pt 1] [pt 1, pt 1]) := by
  intro h
  have h' := congrArg Pointed.scalar h
  rw [scalar_ribbonCalculus_map_fullTwist_bundle, Functor.map_comp] at h'
  repeat erw [ribbonCalculus_map_layer] at h'
  simp [layerValue, RibbonPiece.value, fullTwist, rowAppend, rowObj, RibbonPiece.dom,
    RibbonPiece.cod, Pointed.scalar_twoPow_twist_hom, pt] at h'
  norm_num at h'

/-- The calculus is not that of a symmetric category: the double crossing of two ribbons does
not denote the identity. -/
theorem ribbonCalculus_map_cross_cross_ne_id :
    (ribbonCalculus (Pointed Bicharacter.twoPow)).map
        (layer [] (cross [pt 1] [pt 1] true) [] [pt 1, pt 1] [pt 1, pt 1] ≫
          layer [] (cross [pt 1] [pt 1] true) [] [pt 1, pt 1] [pt 1, pt 1]) ≠
      (ribbonCalculus (Pointed Bicharacter.twoPow)).map (𝟙 (row [pt 1, pt 1])) := by
  intro h
  have h' := congrArg Pointed.scalar h
  rw [Functor.map_comp, Functor.map_id, Pointed.scalar_comp,
    scalar_ribbonCalculus_map_cross] at h'
  norm_num at h'

end Model

end CategoryTheory.BalancedCategory.RibbonCalculusSanity
