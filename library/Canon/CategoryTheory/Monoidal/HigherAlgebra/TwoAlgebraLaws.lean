/-
The pentagon and triangle equations for bimodules that multiply modules.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Pseudomonoid

/-!
# The pentagon and the triangle equation for products of modules

In a bicategory whose 1-cells `P ⟶ X` are the `(P, X)`-bimodules, a 1-cell `xy : XY ⟶ X ⊗ Y`
multiplies modules: it takes a left `X`-module and a left `Y`-module to a left `XY`-module. This
file states when associators and unitors for several such products are coherent. The equations are
those of a monoidal category, or of a category with actions of monoidal categories; they are stated
for cells of any monoidal bicategory.

## Main definitions

* `ComplementaryLemmas.TwoAlgebraLaws.Pentagon`: the pentagon equation for four factors.
* `ComplementaryLemmas.TwoAlgebraLaws.Triangle`: the triangle equation for a unit between two factors.
-/

universe w v u

open CategoryTheory Bicategory

namespace ComplementaryLemmas.TwoAlgebraLaws

variable {B : Type u} [Bicategory.{w, v} B] {S : TensorAssociator B}

section Cells

variable (S)

/-- Two 1-cells `f : X'' ⟶ X ⊗ X'` and `g : Y'' ⟶ Y ⊗ Y'` commute: the invertible 2-cell from `f`
before `g` to `g` before `f`, in which the identity of a tensor product is written as a tensor
product of identities. -/
def interchange {X X' X'' Y Y' Y'' : B} (f : X'' ⟶ S.tensorObj X X') (g : Y'' ⟶ S.tensorObj Y Y') :
    S.tensorHom f (𝟙 Y'') ≫ S.tensorHom (S.tensorHom (𝟙 X) (𝟙 X')) g ≅
      S.tensorHom (𝟙 X'') g ≫ S.tensorHom f (S.tensorHom (𝟙 Y) (𝟙 Y')) :=
  whiskerLeftIso _ (S.tensorHomIso (S.tensorIdIso X X') (Iso.refl g)) ≪≫
    S.tensorInterchange f g ≪≫
    whiskerLeftIso _ (S.tensorHomIso (Iso.refl f) (S.tensorIdIso Y Y').symm)

/-- The 2-cell `1 ⊗ e`, for an invertible 2-cell `e` from a composite of three 1-cells to an
identity. -/
def tensorLeftToId (X : B) {a b c : B} {x : a ⟶ b} {y : b ⟶ c} {z : c ⟶ a}
    (e : x ≫ y ≫ z ≅ 𝟙 a) :
    S.tensorHom (𝟙 X) x ≫ S.tensorHom (𝟙 X) y ≫ S.tensorHom (𝟙 X) z ≅ S.tensorHom (𝟙 X) (𝟙 a) :=
  whiskerLeftIso _ (S.tensorCompLeft X y z).symm ≪≫ (S.tensorCompLeft X x (y ≫ z)).symm ≪≫
    S.tensorHomIso (Iso.refl (𝟙 X)) e

/-- The 2-cell `e ⊗ 1`, for an invertible 2-cell `e` from a composite of three 1-cells to an
identity. -/
def tensorRightToId {a b c : B} {x : a ⟶ b} {y : b ⟶ c} {z : c ⟶ a} (e : x ≫ y ≫ z ≅ 𝟙 a)
    (Z : B) :
    S.tensorHom x (𝟙 Z) ≫ S.tensorHom y (𝟙 Z) ≫ S.tensorHom z (𝟙 Z) ≅ S.tensorHom (𝟙 a) (𝟙 Z) :=
  whiskerLeftIso _ (S.tensorCompRight y z Z).symm ≪≫ (S.tensorCompRight x (y ≫ z) Z).symm ≪≫
    S.tensorHomIso e (Iso.refl (𝟙 Z))

end Cells

/-- The *pentagon equation* for a product of four factors `X`, `Y`, `Z`, `W`. The 1-cells
`xy : XY ⟶ X ⊗ Y`, `xy_z : XYZ ⟶ XY ⊗ Z` and so on are the products of two factors each, and the
invertible 2-cells compare the two bracketings of a product of three: `xyz` for the factors `X`, `Y`,
`Z`, then `yzw` for `Y`, `Z`, `W`, `xy_z_w` for `XY`, `Z`, `W`, `x_yz_w` for `X`, `YZ`, `W` and
`x_y_zw` for `X`, `Y`, `ZW`. The equation says that the two 2-cells from the product `x(y(zw))` to
the product `((xy)z)w` agree. The first applies `yzw`, `x_yz_w` and `xyz`, the second `x_y_zw` and
`xy_z_w`; in between come naturality squares of the associativity equivalence `a` of the bicategory
and the interchange of `xy` with `zw`, and the pentagonator makes the ends equal. -/
def Pentagon (π : Pentagonator S) {X Y Z W XY YZ ZW XYZ YZW T : B} {xy : XY ⟶ S.tensorObj X Y}
    {yz : YZ ⟶ S.tensorObj Y Z} {zw : ZW ⟶ S.tensorObj Z W} {xy_z : XYZ ⟶ S.tensorObj XY Z}
    {x_yz : XYZ ⟶ S.tensorObj X YZ} {yz_w : YZW ⟶ S.tensorObj YZ W} {y_zw : YZW ⟶ S.tensorObj Y ZW}
    {xyz_w : T ⟶ S.tensorObj XYZ W} {xy_zw : T ⟶ S.tensorObj XY ZW} {x_yzw : T ⟶ S.tensorObj X YZW}
    (xyz : x_yz ≫ S.tensorHom (𝟙 X) yz ≅ xy_z ≫ S.tensorHom xy (𝟙 Z) ≫ S.assocApp X Y Z)
    (yzw : y_zw ≫ S.tensorHom (𝟙 Y) zw ≅ yz_w ≫ S.tensorHom yz (𝟙 W) ≫ S.assocApp Y Z W)
    (xy_z_w : xy_zw ≫ S.tensorHom (𝟙 XY) zw ≅
      xyz_w ≫ S.tensorHom xy_z (𝟙 W) ≫ S.assocApp XY Z W)
    (x_yz_w : x_yzw ≫ S.tensorHom (𝟙 X) yz_w ≅
      xyz_w ≫ S.tensorHom x_yz (𝟙 W) ≫ S.assocApp X YZ W)
    (x_y_zw : x_yzw ≫ S.tensorHom (𝟙 X) y_zw ≅
      xy_zw ≫ S.tensorHom xy (𝟙 ZW) ≫ S.assocApp X Y ZW) : Prop :=
  𝟙 (x_yzw ≫ S.tensorHom (𝟙 X) y_zw ≫ S.tensorHom (𝟙 X) (S.tensorHom (𝟙 Y) zw)) ⊗≫
      x_yzw ◁ (S.tensorLeftIso₂₃ X yzw).hom ⊗≫
      x_yz_w.hom ▷
        (S.tensorHom (𝟙 X) (S.tensorHom yz (𝟙 W)) ≫ S.tensorHom (𝟙 X) (S.assocApp Y Z W)) ⊗≫
      (xyz_w ≫ S.tensorHom x_yz (𝟙 W)) ◁ (S.assocNat (𝟙 X) yz (𝟙 W)).inv ▷
        S.tensorHom (𝟙 X) (S.assocApp Y Z W) ⊗≫
      xyz_w ◁ (S.tensorRightIso₂₃ xyz W).hom ▷
        (S.assocApp X (S.tensorObj Y Z) W ≫ S.tensorHom (𝟙 X) (S.assocApp Y Z W)) ⊗≫
      (xyz_w ≫ S.tensorHom xy_z (𝟙 W) ≫ S.tensorHom (S.tensorHom xy (𝟙 Z)) (𝟙 W)) ◁
        (π.app X Y Z W).hom ⊗≫
      𝟙 (xyz_w ≫ S.tensorHom xy_z (𝟙 W) ≫ S.tensorHom (S.tensorHom xy (𝟙 Z)) (𝟙 W) ≫
        S.assocApp (S.tensorObj X Y) Z W ≫ S.assocApp X Y (S.tensorObj Z W)) =
    𝟙 (x_yzw ≫ S.tensorHom (𝟙 X) y_zw ≫ S.tensorHom (𝟙 X) (S.tensorHom (𝟙 Y) zw)) ⊗≫
      x_y_zw.hom ▷ S.tensorHom (𝟙 X) (S.tensorHom (𝟙 Y) zw) ⊗≫
      (xy_zw ≫ S.tensorHom xy (𝟙 ZW)) ◁ (S.assocNat (𝟙 X) (𝟙 Y) zw).inv ⊗≫
      xy_zw ◁ (interchange S xy zw).hom ▷ S.assocApp X Y (S.tensorObj Z W) ⊗≫
      xy_z_w.hom ▷
        (S.tensorHom xy (S.tensorHom (𝟙 Z) (𝟙 W)) ≫ S.assocApp X Y (S.tensorObj Z W)) ⊗≫
      (xyz_w ≫ S.tensorHom xy_z (𝟙 W)) ◁ (S.assocNat xy (𝟙 Z) (𝟙 W)).inv ▷
        S.assocApp X Y (S.tensorObj Z W) ⊗≫
      𝟙 (xyz_w ≫ S.tensorHom xy_z (𝟙 W) ≫ S.tensorHom (S.tensorHom xy (𝟙 Z)) (𝟙 W) ≫
        S.assocApp (S.tensorObj X Y) Z W ≫ S.assocApp X Y (S.tensorObj Z W))

/-- The *triangle equation* for a unit `e : Y ⟶ I` between two factors `X` and `Z`. The object `Y`
acts on `X` from the right by `xy` and on `Z` from the left by `yz`, the 1-cell `xz` is the product
of `X` and `Z`, `xyz` compares the two bracketings of the product of `X`, `Y` and `Z`, and `left`,
`right` say that `e` acts as an identity on `Z` and on `X`. The equation says that `left` is `xyz`
followed by `right`, up to a naturality square of the associativity equivalence and the middle
2-unitor of the bicategory. -/
def Triangle {U : TensorUnit S} (ν : TwoUnitors U) {X Y Z T : B} {xy : X ⟶ S.tensorObj X Y}
    {yz : Z ⟶ S.tensorObj Y Z} {xz : T ⟶ S.tensorObj X Z} {e : Y ⟶ U.unit}
    (xyz : xz ≫ S.tensorHom (𝟙 X) yz ≅ xz ≫ S.tensorHom xy (𝟙 Z) ≫ S.assocApp X Y Z)
    (left : yz ≫ S.tensorHom e (𝟙 Z) ≫ U.lApp Z ≅ 𝟙 Z)
    (right : xy ≫ S.tensorHom (𝟙 X) e ≫ U.rApp X ≅ 𝟙 X) : Prop :=
  xz ◁ (tensorLeftToId S X left).hom =
    𝟙 (xz ≫ S.tensorHom (𝟙 X) yz ≫ S.tensorHom (𝟙 X) (S.tensorHom e (𝟙 Z)) ≫
        S.tensorHom (𝟙 X) (U.lApp Z)) ⊗≫
      xyz.hom ▷ (S.tensorHom (𝟙 X) (S.tensorHom e (𝟙 Z)) ≫ S.tensorHom (𝟙 X) (U.lApp Z)) ⊗≫
      (xz ≫ S.tensorHom xy (𝟙 Z)) ◁ (S.assocNat (𝟙 X) e (𝟙 Z)).inv ▷
        S.tensorHom (𝟙 X) (U.lApp Z) ⊗≫
      (xz ≫ S.tensorHom xy (𝟙 Z) ≫ S.tensorHom (S.tensorHom (𝟙 X) e) (𝟙 Z)) ◁
        (ν.middleApp X Z).hom ⊗≫
      xz ◁ (tensorRightToId S right Z).hom

end ComplementaryLemmas.TwoAlgebraLaws
