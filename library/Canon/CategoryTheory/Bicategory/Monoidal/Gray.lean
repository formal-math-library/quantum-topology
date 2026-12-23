import Mathlib.CategoryTheory.Bicategory.Strict.Basic

namespace CategoryTheory

universe w v u

namespace Bicategory

open Bicategory

structure GrayMonoid (B : Type u) [Bicategory.{w, v} B] [Bicategory.Strict B] where
  tensorObj : B → B → B
  tensorUnit : B
  tensorObj_assoc (a b c : B) : tensorObj (tensorObj a b) c = tensorObj a (tensorObj b c)
  tensorObj_unit_left (a : B) : tensorObj tensorUnit a = a
  tensorObj_unit_right (a : B) : tensorObj a tensorUnit = a
  leftTensor (a : B) {x y : B} : (x ⟶ y) ⥤ (tensorObj a x ⟶ tensorObj a y)
  rightTensor (b : B) {x y : B} : (x ⟶ y) ⥤ (tensorObj x b ⟶ tensorObj y b)
  leftTensor_id (a x : B) : (leftTensor a).obj (𝟙 x) = 𝟙 (tensorObj a x)
  leftTensor_comp (a : B) {x y z : B} (f : x ⟶ y) (g : y ⟶ z) :
    (leftTensor a).obj (f ≫ g) = (leftTensor a).obj f ≫ (leftTensor a).obj g
  rightTensor_id (b x : B) : (rightTensor b).obj (𝟙 x) = 𝟙 (tensorObj x b)
  rightTensor_comp (b : B) {x y z : B} (f : x ⟶ y) (g : y ⟶ z) :
    (rightTensor b).obj (f ≫ g) = (rightTensor b).obj f ≫ (rightTensor b).obj g
  leftTensor_whiskerLeft (a : B) {x y z : B} (f : x ⟶ y) {g g' : y ⟶ z} (θ : g ⟶ g') :
    (leftTensor a).map (f ◁ θ) = eqToHom (leftTensor_comp a f g) ≫
      ((leftTensor a).obj f ◁ (leftTensor a).map θ) ≫ eqToHom (leftTensor_comp a f g').symm
  leftTensor_whiskerRight (a : B) {x y z : B} {f f' : x ⟶ y} (η : f ⟶ f') (g : y ⟶ z) :
    (leftTensor a).map (η ▷ g) = eqToHom (leftTensor_comp a f g) ≫
      ((leftTensor a).map η ▷ (leftTensor a).obj g) ≫ eqToHom (leftTensor_comp a f' g).symm
  rightTensor_whiskerLeft (b : B) {x y z : B} (f : x ⟶ y) {g g' : y ⟶ z} (θ : g ⟶ g') :
    (rightTensor b).map (f ◁ θ) = eqToHom (rightTensor_comp b f g) ≫
      ((rightTensor b).obj f ◁ (rightTensor b).map θ) ≫ eqToHom (rightTensor_comp b f g').symm
  rightTensor_whiskerRight (b : B) {x y z : B} {f f' : x ⟶ y} (η : f ⟶ f') (g : y ⟶ z) :
    (rightTensor b).map (η ▷ g) = eqToHom (rightTensor_comp b f g) ≫
      ((rightTensor b).map η ▷ (rightTensor b).obj g) ≫ eqToHom (rightTensor_comp b f' g).symm
  leftTensor_unit (x y : B) : HEq (leftTensor tensorUnit (x := x) (y := y)) (𝟭 (x ⟶ y))
  rightTensor_unit (x y : B) : HEq (rightTensor tensorUnit (x := x) (y := y)) (𝟭 (x ⟶ y))
  leftTensor_tensor (a b x y : B) :
    HEq (leftTensor b (x := x) (y := y) ⋙ leftTensor a)
      (leftTensor (tensorObj a b) (x := x) (y := y))
  rightTensor_tensor (a b x y : B) :
    HEq (rightTensor a (x := x) (y := y) ⋙ rightTensor b)
      (rightTensor (tensorObj a b) (x := x) (y := y))
  leftTensor_rightTensor (a b x y : B) :
    HEq (rightTensor b (x := x) (y := y) ⋙ leftTensor a)
      (leftTensor a (x := x) (y := y) ⋙ rightTensor b)
  interchange {a a' b b' : B} (f : a ⟶ a') (g : b ⟶ b') :
    (rightTensor b).obj f ≫ (leftTensor a').obj g ≅ (leftTensor a).obj g ≫ (rightTensor b').obj f
  interchange_naturality_left {a a' b b' : B} {f f' : a ⟶ a'} (η : f ⟶ f') (g : b ⟶ b') :
    ((rightTensor b).map η ▷ (leftTensor a').obj g) ≫ (interchange f' g).hom =
      (interchange f g).hom ≫ ((leftTensor a).obj g ◁ (rightTensor b').map η)
  interchange_naturality_right {a a' b b' : B} (f : a ⟶ a') {g g' : b ⟶ b'} (θ : g ⟶ g') :
    ((rightTensor b).obj f ◁ (leftTensor a').map θ) ≫ (interchange f g').hom =
      (interchange f g).hom ≫ ((leftTensor a).map θ ▷ (rightTensor b').obj f)
  interchange_comp_left {a a' a'' b b' : B} (f : a ⟶ a') (f' : a' ⟶ a'') (g : b ⟶ b') :
    (interchange (f ≫ f') g).hom = eqToHom (by rw [rightTensor_comp]) ≫ (α_ _ _ _).hom ≫
      ((rightTensor b).obj f ◁ (interchange f' g).hom) ≫ (α_ _ _ _).inv ≫
      ((interchange f g).hom ▷ (rightTensor b').obj f') ≫ (α_ _ _ _).hom ≫
      eqToHom (by rw [rightTensor_comp])
  interchange_comp_right {a a' b b' b'' : B} (f : a ⟶ a') (g : b ⟶ b') (g' : b' ⟶ b'') :
    (interchange f (g ≫ g')).hom = eqToHom (by rw [leftTensor_comp]) ≫ (α_ _ _ _).inv ≫
      ((interchange f g).hom ▷ (leftTensor a').obj g') ≫ (α_ _ _ _).hom ≫
      ((leftTensor a).obj g ◁ (interchange f g').hom) ≫ (α_ _ _ _).inv ≫
      eqToHom (by rw [leftTensor_comp])
  leftTensor_interchange (c : B) {a a' b b' : B} (f : a ⟶ a') (g : b ⟶ b') :
    HEq ((leftTensor c).map (interchange f g).hom) (interchange ((leftTensor c).obj f) g).hom
  rightTensor_interchange (c : B) {a a' b b' : B} (f : a ⟶ a') (g : b ⟶ b') :
    HEq ((rightTensor c).map (interchange f g).hom) (interchange f ((rightTensor c).obj g)).hom
  interchange_middle (c : B) {a a' b b' : B} (f : a ⟶ a') (g : b ⟶ b') :
    HEq (interchange ((rightTensor c).obj f) g).hom (interchange f ((leftTensor c).obj g)).hom

namespace GrayMonoid

private def endUnitTransport {B : Type u} [Bicategory.{w, v} B] {u X : B} (f g : u ⟶ u)
    (hX : X = u) (R L : (u ⟶ u) ⥤ (X ⟶ X)) (hR : HEq R (𝟭 (u ⟶ u))) (hL : HEq L (𝟭 (u ⟶ u)))
    (e : R.obj f ≫ L.obj g ≅ L.obj g ≫ R.obj f) : f ≫ g ≅ g ≫ f := by
  subst hX
  obtain rfl := eq_of_heq hR
  obtain rfl := eq_of_heq hL
  exact e

private theorem endUnitTransport_hom {B : Type u} [Bicategory.{w, v} B] {u X : B}
    (f g : u ⟶ u) (hX : X = u) (R L : (u ⟶ u) ⥤ (X ⟶ X)) (hR : HEq R (𝟭 (u ⟶ u)))
    (hL : HEq L (𝟭 (u ⟶ u))) (e : R.obj f ≫ L.obj g ≅ L.obj g ≫ R.obj f) :
    HEq (endUnitTransport f g hX R L hR hL e).hom e.hom := by
  subst hX
  obtain rfl := eq_of_heq hR
  obtain rfl := eq_of_heq hL
  rfl

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] (M : GrayMonoid B)

def endUnitBraiding (f g : M.tensorUnit ⟶ M.tensorUnit) : f ≫ g ≅ g ≫ f :=
  endUnitTransport f g (M.tensorObj_unit_left _) _ _ (M.rightTensor_unit _ _)
    (M.leftTensor_unit _ _) (M.interchange f g)

theorem endUnitBraiding_hom (f g : M.tensorUnit ⟶ M.tensorUnit) :
    HEq (M.endUnitBraiding f g).hom (M.interchange f g).hom :=
  endUnitTransport_hom _ _ _ _ _ _ _ _

end GrayMonoid

end Bicategory

end CategoryTheory
