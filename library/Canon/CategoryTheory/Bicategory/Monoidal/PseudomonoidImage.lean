/-
The image of a pseudomonoid under a monoidal homomorphism.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.BraidedHomomorphism
import Canon.CategoryTheory.Bicategory.Monoidal.Pseudomonoid

/-!
# The image of a pseudomonoid under a monoidal homomorphism

A monoidal homomorphism `H` carries a pseudomonoid `(A, m, u, α, λ, ρ)` to cells on the object
`H A`: the multiplication `χ ≫ H m`, the unit `ι ≫ H u`, and the images of the three 2-cells
pasted with the constraint cells `ω`, `γ`, `δ` of `H`.  A braided monoidal homomorphism carries
a braiding `β : m ≅ b ≫ m` to a braiding of the image, pasted with its constraint cell `u`, and
a twist `θ : 1 ≅ 1` to a twist.  This file defines these cells.  It is in this way that a field
theory `Z` makes a braided monoidal category with a twist of the category `Z(S¹)`.

The cells depend only on the homomorphism of bicategories, the transformation `χ`, the 1-cell
`ι` and the constraint cells; in the namespace `CategoryTheory.Bicategory.TensorComparison` they
are built from these components, before any axiom is used.

## Main definitions

For a monoidal homomorphism `H` and a pseudomonoid `P`:

* `H.mapMul P`, `H.mapOne P`: the 1-cells `χ ≫ H m : H A ⊗ H A → H A` and `ι ≫ H u : I → H A`.
* `H.mapAssoc P`, `H.mapLeftUnit P`, `H.mapRightUnit P`: the associator and the unitors of the
  image.
* `H.mapBraid β`, `H.mapTwist θ`: the images of a braiding and of a twist.

This file only defines the cells; the equations of a balanced pseudomonoid for them are
statements about `H` and `P`.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace CategoryTheory.Bicategory

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {B' : Type u₂} [Bicategory.{w₂, v₂} B']

/-- The image under a homomorphism of bicategories `F` of an invertible 2-cell `θ` on the
identity of `A`: the 2-cell `F θ` on the identity of `F A`, through the comparison
`F 1 ≅ 1`. -/
def _root_.CategoryTheory.Pseudofunctor.mapTwist (F : B ⥤ᵖ B') {A : B} (θ : 𝟙 A ≅ 𝟙 A) :
    𝟙 (F.obj A) ≅ 𝟙 (F.obj A) :=
  (F.mapId A).symm ≪≫ F.map₂Iso θ ≪≫ F.mapId A

namespace TensorComparison

variable {C : MonoidalBicategory B} {C' : MonoidalBicategory B'} {F : B ⥤ᵖ B'}
  (χ : (F.prod F).comp C'.tensor ⟶ C.tensor.comp F)

/-- The pseudonaturality 2-cell of `χ` at a 1-cell tensored with an identity on the right:
`(F f ⊗′ 1) ≫ χ ≅ χ ≫ F (f ⊗ 1)`, made of `1 ≅ F 1` and the naturality of `χ`. -/
def χNatRight {X X' : B} (f : X ⟶ X') (Z : B) :
    C'.tensorHom (F.map f) (𝟙 (F.obj Z)) ≫ χApp χ X' Z ≅
      χApp χ X Z ≫ F.map (C.tensorHom f (𝟙 Z)) :=
  whiskerRightIso (C'.tensorHomIso (Iso.refl (F.map f)) (F.mapId Z).symm) _ ≪≫ χNat χ f (𝟙 Z)

/-- The pseudonaturality 2-cell of `χ` at a 1-cell tensored with an identity on the left:
`(1 ⊗′ F f) ≫ χ ≅ χ ≫ F (1 ⊗ f)`, made of `1 ≅ F 1` and the naturality of `χ`. -/
def χNatLeft (Z : B) {X X' : B} (f : X ⟶ X') :
    C'.tensorHom (𝟙 (F.obj Z)) (F.map f) ≫ χApp χ Z X' ≅
      χApp χ Z X ≫ F.map (C.tensorHom (𝟙 Z) f) :=
  whiskerRightIso (C'.tensorHomIso (F.mapId Z).symm (Iso.refl (F.map f))) _ ≪≫ χNat χ (𝟙 Z) f

variable (P : Pseudomonoid C)

/-- The 1-cell `χ ≫ F m : F A ⊗′ F A → F A`. -/
abbrev mapMul : C'.tensorObj (F.obj P.carrier) (F.obj P.carrier) ⟶ F.obj P.carrier :=
  χApp χ P.carrier P.carrier ≫ F.map P.mul

/-- The 1-cell `ι ≫ F u : I′ → F A`. -/
abbrev mapOne (ι : C'.tensorUnit.unit ⟶ F.obj C.tensorUnit.unit) :
    C'.tensorUnit.unit ⟶ F.obj P.carrier :=
  ι ≫ F.map P.one

/-- For a 1-cell `g ≫ F f` into `F A`, the invertible 2-cell
`((g ≫ F f) ⊗′ 1) ≫ χ ≫ F m ≅ (g ⊗′ 1) ≫ χ ≫ F (f ⊗ 1) ≫ F m`, which splits the tensor product
with the identity and moves `F f` past `χ`. -/
def mapMulLeft {X : B} {Y : B'} (g : Y ⟶ F.obj X) (f : X ⟶ P.carrier) :
    C'.tensorHom (g ≫ F.map f) (𝟙 (F.obj P.carrier)) ≫ mapMul χ P ≅
      C'.tensorHom g (𝟙 (F.obj P.carrier)) ≫ χApp χ X P.carrier ≫
        F.map (C.tensorHom f (𝟙 P.carrier)) ≫ F.map P.mul :=
  whiskerRightIso (C'.tensorCompRight g (F.map f) (F.obj P.carrier)) _ ≪⊗≫
    whiskerLeftIso (C'.tensorHom g (𝟙 (F.obj P.carrier)))
      (whiskerRightIso (χNatRight χ f P.carrier) (F.map P.mul)) ≪⊗≫ Iso.refl _

/-- For a 1-cell `g ≫ F f` into `F A`, the invertible 2-cell
`(1 ⊗′ (g ≫ F f)) ≫ χ ≫ F m ≅ (1 ⊗′ g) ≫ χ ≫ F (1 ⊗ f) ≫ F m`, which splits the tensor product
with the identity and moves `F f` past `χ`. -/
def mapMulRight {X : B} {Y : B'} (g : Y ⟶ F.obj X) (f : X ⟶ P.carrier) :
    C'.tensorHom (𝟙 (F.obj P.carrier)) (g ≫ F.map f) ≫ mapMul χ P ≅
      C'.tensorHom (𝟙 (F.obj P.carrier)) g ≫ χApp χ P.carrier X ≫
        F.map (C.tensorHom (𝟙 P.carrier) f) ≫ F.map P.mul :=
  whiskerRightIso (C'.tensorCompLeft (F.obj P.carrier) g (F.map f)) _ ≪⊗≫
    whiskerLeftIso (C'.tensorHom (𝟙 (F.obj P.carrier)) g)
      (whiskerRightIso (χNatLeft χ P.carrier f) (F.map P.mul)) ≪⊗≫ Iso.refl _

/-- The image of the associator of `P` pasted with an associativity cell of `χ`. -/
def mapAssoc (ω : ∀ A B C, AssocCell χ A B C) :
    C'.tensorHom (mapMul χ P) (𝟙 (F.obj P.carrier)) ≫ mapMul χ P ≅
      C'.assocApp (F.obj P.carrier) (F.obj P.carrier) (F.obj P.carrier) ≫
        C'.tensorHom (𝟙 (F.obj P.carrier)) (mapMul χ P) ≫ mapMul χ P :=
  mapMulLeft χ P (χApp χ P.carrier P.carrier) P.mul ≪≫
    whiskerLeftIso _ (whiskerLeftIso _
      ((F.mapComp _ _).symm ≪≫ F.map₂Iso P.assoc ≪≫ F.mapComp₃ _ _ _)) ≪⊗≫
    whiskerRightIso (ωFig χ ω P.carrier P.carrier P.carrier).symm
      (F.map (C.tensorHom (𝟙 P.carrier) P.mul) ≫ F.map P.mul) ≪⊗≫
    whiskerLeftIso (C'.assocApp (F.obj P.carrier) (F.obj P.carrier) (F.obj P.carrier))
      (mapMulRight χ P (χApp χ P.carrier P.carrier) P.mul).symm

variable {ι : C'.tensorUnit.unit ⟶ F.obj C.tensorUnit.unit}

/-- The image of the left unitor of `P` pasted with a left unit cell of `χ`. -/
def mapLeftUnit (γ : ∀ A, LeftUnitCell χ ι A) :
    C'.tensorHom (mapOne P ι) (𝟙 (F.obj P.carrier)) ≫ mapMul χ P ≅
      C'.tensorUnit.lApp (F.obj P.carrier) :=
  mapMulLeft χ P ι P.one ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ ((F.mapComp _ _).symm ≪≫ F.map₂Iso P.leftUnit)) ≪≫
    γFig χ ι γ P.carrier

/-- The image of the right unitor of `P` pasted with a right unit cell of `χ`. -/
def mapRightUnit (δ : ∀ A, RightUnitCell χ ι A) :
    C'.tensorHom (𝟙 (F.obj P.carrier)) (mapOne P ι) ≫ mapMul χ P ≅
      C'.tensorUnit.rApp (F.obj P.carrier) :=
  mapMulRight χ P ι P.one ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ ((F.mapComp _ _).symm ≪≫ F.map₂Iso P.rightUnit)) ≪≫
    (show C'.tensorHom (𝟙 (F.obj P.carrier)) ι ≫
        χApp χ P.carrier C.tensorUnit.unit ≫ F.map (C.tensorUnit.rApp P.carrier) ≅
      C'.tensorUnit.rApp (F.obj P.carrier) from δ P.carrier)

/-- The image of a braiding `β : m ≅ b ≫ m` of a multiplication `m : A ⊗ A → A`, pasted with
the inverse of a braiding cell of `χ`. -/
def mapBraid {Br : BraidedMonoidalBicategory C.toTensorAssociator C.pentagonator C.associahedron
      C.tensorUnit C.twoUnitors}
    {Br' : BraidedMonoidalBicategory C'.toTensorAssociator C'.pentagonator C'.associahedron
      C'.tensorUnit C'.twoUnitors}
    (u : ∀ A B, BraidingCell χ Br Br' A B) {A : B} {m : C.tensorObj A A ⟶ A}
    (β : m ≅ Br.braiding.bApp A A ≫ m) :
    χApp χ A A ≫ F.map m ≅
      Br'.braiding.bApp (F.obj A) (F.obj A) ≫ χApp χ A A ≫ F.map m :=
  whiskerLeftIso (χApp χ A A) (F.map₂Iso β ≪≫ F.mapComp _ _) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (show χApp χ A A ≫ F.map (Br.braiding.bApp A A) ≅
      Br'.braiding.bApp (F.obj A) (F.obj A) ≫ χApp χ A A from (u A A).symm)
      (F.map m) ≪≫ α_ _ _ _

end TensorComparison

namespace MonoidalHomomorphism

variable {C : MonoidalBicategory B} {C' : MonoidalBicategory B'}
  (H : MonoidalHomomorphism C C') (P : Pseudomonoid C)

/-- The multiplication of the image of a pseudomonoid `P` under `H`: the 1-cell
`χ ≫ H m : H A ⊗′ H A → H A`. -/
abbrev mapMul : C'.tensorObj (H.obj P.carrier) (H.obj P.carrier) ⟶ H.obj P.carrier :=
  TensorComparison.mapMul H.χ.hom P

/-- The unit of the image of a pseudomonoid `P` under `H`: the 1-cell `ι ≫ H u : I′ → H A`. -/
abbrev mapOne : C'.tensorUnit.unit ⟶ H.obj P.carrier :=
  TensorComparison.mapOne P H.ι.hom

/-- The *associator of the image* of a pseudomonoid `P` under a monoidal homomorphism `H`: the
invertible 2-cell from `(m′ ⊗′ 1) ≫ m′` to `a′ ≫ (1 ⊗′ m′) ≫ m′`, where `m′ = χ ≫ H m` is the
multiplication of the image and `a′` is the associativity equivalence of the target.  It moves
the inner `H m` past `χ`, applies the image `H α` of the associator of `P`, then the inverse of
the constraint cell `ωFig : a′ ≫ (1 ⊗′ χ) ≫ χ ≅ (χ ⊗′ 1) ≫ χ ≫ H a` of `H`, and moves `H m`
back.

For a field theory `Z`, the circle and the pair of pants, this is the cell between the two
bracketings `(x ⊗ y) ⊗ z` and `x ⊗ (y ⊗ z)` of the tensor product on the category `Z(S¹)`.

See more: carqueville-runkel-introductory-lectures-tqft p.36
See more: bdsv-modular-categories-bordism p.15
Convention: the source applies a field theory to the bordisms between the decompositions of the sphere with four holes and leaves out its constraint cells; the definition is for every monoidal homomorphism and pseudomonoid, and pastes the image of the associator with these cells. -/
def mapAssoc :
    C'.tensorHom (H.mapMul P) (𝟙 (H.obj P.carrier)) ≫ H.mapMul P ≅
      C'.assocApp (H.obj P.carrier) (H.obj P.carrier) (H.obj P.carrier) ≫
        C'.tensorHom (𝟙 (H.obj P.carrier)) (H.mapMul P) ≫ H.mapMul P :=
  TensorComparison.mapAssoc H.χ.hom P H.ω

/-- The *left unitor of the image* of a pseudomonoid `P` under a monoidal homomorphism `H`: the
invertible 2-cell from `(u′ ⊗′ 1) ≫ m′` to the left unit equivalence `l′` of the object `H A`
of the target, where `m′ = χ ≫ H m` and `u′ = ι ≫ H u` are the multiplication and the unit of
the image.  It moves `H u` past `χ`, applies the image `H λ` of the left unitor of `P`, then
the constraint cell `γFig : (ι ⊗′ 1) ≫ χ ≫ H l ≅ l′` of `H`.

For a field theory `Z`, the circle, the pair of pants and the disc, this is the cell between
`1 ⊗ x` and `x`, for the tensor product and its unit object `1` on the category `Z(S¹)`.

See more: carqueville-runkel-introductory-lectures-tqft p.36
See more: bdsv-modular-categories-bordism p.15
Convention: the source obtains the unit constraints from the cylinder made by gluing a disc into a leg of the pair of pants and leaves out the constraint cells of the field theory; the definition is for every monoidal homomorphism and pseudomonoid, and pastes the image of the left unitor with these cells. -/
def mapLeftUnit :
    C'.tensorHom (H.mapOne P) (𝟙 (H.obj P.carrier)) ≫ H.mapMul P ≅
      C'.tensorUnit.lApp (H.obj P.carrier) :=
  TensorComparison.mapLeftUnit H.χ.hom P H.γ

/-- The *right unitor of the image* of a pseudomonoid `P` under a monoidal homomorphism `H`:
the invertible 2-cell from `(1 ⊗′ u′) ≫ m′` to the right unit equivalence `r′` of the object
`H A` of the target, where `m′ = χ ≫ H m` and `u′ = ι ≫ H u` are the multiplication and the
unit of the image.  It moves `H u` past `χ`, applies the image `H ρ` of the right unitor of
`P`, then the constraint cell `δ : (1 ⊗′ ι) ≫ χ ≫ H r ≅ r′` of `H`, the field of `H` for
the unit equivalences `r : A ⊗ I → A`, `r′`.

For a field theory `Z`, the circle, the pair of pants and the disc, this is the cell between
`x ⊗ 1` and `x`, for the tensor product and its unit object `1` on the category `Z(S¹)`.

See more: carqueville-runkel-introductory-lectures-tqft p.36
See more: bdsv-modular-categories-bordism p.15
Convention: the source obtains the unit constraints from the cylinder made by gluing a disc into a leg of the pair of pants and leaves out the constraint cells of the field theory; the definition is for every monoidal homomorphism and pseudomonoid, and pastes the image of the right unitor with these cells. -/
def mapRightUnit :
    C'.tensorHom (𝟙 (H.obj P.carrier)) (H.mapOne P) ≫ H.mapMul P ≅
      C'.tensorUnit.rApp (H.obj P.carrier) :=
  TensorComparison.mapRightUnit H.χ.hom P H.δ

end MonoidalHomomorphism

/-- The image under a braided monoidal homomorphism `H` of a braiding `β : m ≅ b ≫ m` of a
multiplication `m : A ⊗ A → A`, a braiding of `m′ = χ ≫ H m`: it applies `H β` and then the
inverse of the constraint `u : b′ ≫ χ ≅ χ ≫ H b` of `H`. -/
def BraidedMonoidalHomomorphism.mapBraid {C : MonoidalBicategory B} {C' : MonoidalBicategory B'}
    {Br : BraidedMonoidalBicategory C.toTensorAssociator C.pentagonator C.associahedron
      C.tensorUnit C.twoUnitors}
    {Br' : BraidedMonoidalBicategory C'.toTensorAssociator C'.pentagonator C'.associahedron
      C'.tensorUnit C'.twoUnitors}
    (H : BraidedMonoidalHomomorphism Br Br') {A : B} {m : C.tensorObj A A ⟶ A}
    (β : m ≅ Br.braiding.bApp A A ≫ m) :
    H.χApp A A ≫ H.map m ≅
      Br'.braiding.bApp (H.obj A) (H.obj A) ≫ H.χApp A A ≫ H.map m :=
  TensorComparison.mapBraid H.χ.hom H.u β

end CategoryTheory.Bicategory
