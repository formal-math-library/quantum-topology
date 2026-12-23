/-
The image of a Calabi–Yau object under a symmetric monoidal homomorphism.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.CalabiYauObject
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricHomomorphism
import Canon.CategoryTheory.Bicategory.Monoidal.PseudomonoidImage
import Canon.Lemmas.Bicategory.MapDualPair
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# The image of a Calabi–Yau object under a symmetric monoidal homomorphism

A symmetric monoidal homomorphism `Z : C ⟶ C′` of symmetric monoidal bicategories carries a
Calabi–Yau object `(X, λ)` of `C` to a Calabi–Yau object `(Z X, λ′)` of `C′`.  The object `Z X`
is dual to `Z X^∨`, with an evaluation `ev′` that is the image of the evaluation `ev` of `X` up
to the constraints `χ` and `ι` of `Z`, and a right adjoint of `ev′` that is likewise the image
of the right adjoint of `ev`.  The constraints of `Z` then give an invertible 2-cell
`Z S_X ≅ S_{Z X}` between the image of the Serre automorphism and the Serre automorphism of the
image, and `λ′` is the image `Z λ` read along it.

The duality data of `Z X` are determined by those of `X` only up to invertible 2-cells, so the
image is given as a relation between Calabi–Yau objects of `C` and of `C′`.

## Main definitions

* `TensorComparison.mapSerreAutomorphism Z D`: the comparison `Z S_X ≅ S_{Z X}` at a dual pair
  `D` of `X` with a right adjoint of its evaluation, the target being formed with the images of
  these data.
* `SymmetricMonoidalHomomorphism.IsCalabiYauImage Z X X′`: the Calabi–Yau object `X′` of the
  target is an image under `Z` of the Calabi–Yau object `X` of the source.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory.MonoidalBicategory

/-- The composite `r• ≫ (1 ⊗ evR) ≫ a• ≫ (b ⊗ 1) ≫ a ≫ (1 ⊗ ev) ≫ r` of a braided monoidal
bicategory; for a dual pair with `ev ⊣ evR` it is the Serre automorphism. -/
abbrev serreComposite {B : Type u₁} [Bicategory.{w₁, v₁} B] (C : MonoidalBicategory B)
    (Br : BraidedMonoidalBicategory C.toTensorAssociator C.pentagonator C.associahedron
      C.tensorUnit C.twoUnitors) {X Y : B} (evR : C.tensorUnit.unit ⟶ C.tensorObj X Y)
    (ev : C.tensorObj X Y ⟶ C.tensorUnit.unit) : X ⟶ X :=
  C.tensorUnit.rInvApp X ≫ C.tensorHom (𝟙 X) evR ≫ C.assocInvApp X X Y ≫
    C.tensorHom (Br.braiding.bApp X X) (𝟙 Y) ≫ C.assocApp X X Y ≫
    C.tensorHom (𝟙 X) ev ≫ C.tensorUnit.rApp X

end CategoryTheory.Bicategory.MonoidalBicategory

namespace CategoryTheory.Bicategory.TensorComparison

open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {B' : Type u₂} [Bicategory.{w₂, v₂} B']
  {C : MonoidalBicategory B} {C' : MonoidalBicategory B'}
  {Br : BraidedMonoidalBicategory C.toTensorAssociator C.pentagonator C.associahedron
    C.tensorUnit C.twoUnitors}
  {Br' : BraidedMonoidalBicategory C'.toTensorAssociator C'.pentagonator C'.associahedron
    C'.tensorUnit C'.twoUnitors}
  {F : B ⥤ᵖ B'} (χ : (F.prod F).comp C'.tensor ⟶ C.tensor.comp F)
  (ι : C'.tensorUnit.unit ⟶ F.obj C.tensorUnit.unit) (ω : ∀ A B C, AssocCell χ A B C)
  (δ : ∀ A, RightUnitCell χ ι A) (u : ∀ A B, BraidingCell χ Br Br' A B)

/-- The pasting of seven squares that compares Serre composites under the constraints `χ`, `ι`,
`ω`, `δ`, `u` of a braided monoidal homomorphism `H`.  For 1-cells `ev : X ⊗ Y ⟶ I`,
`evR : I ⟶ X ⊗ Y` of the source, `ev′`, `evR′` between the images in the target, and invertible
2-cells `εev : ev′ ≫ ι ≅ χ ≫ H ev`, `εR : evR′ ≫ χ ≅ ι ≫ H evR`, it goes from the image of
`r• ≫ (1 ⊗ evR) ≫ a• ≫ (b ⊗ 1) ≫ a ≫ (1 ⊗ ev) ≫ r` to the same composite of the target.  The
squares, one for each of the seven 1-cells, are

* the constraint `δ` of `H` for the inverse right unitor;
* the pseudonaturality of `χ` at `1 ⊗ evR` with `1 ⊗′ εR`;
* the mate of the constraint `ω` of `H` for the inverse associator;
* the pseudonaturality of `χ` at `b ⊗ 1` with the braiding constraint `u : b′ ≫ χ ≅ χ ≫ H b`
  of `H`, tensored with the identity;
* the constraint `ω` for the associator;
* the pseudonaturality of `χ` at `1 ⊗ ev` with `1 ⊗′ εev`;
* the constraint `δ` for the right unitor. -/
def serreSquarePasting {X Y : B} (ev : C.tensorObj X Y ⟶ C.tensorUnit.unit)
    (evR : C.tensorUnit.unit ⟶ C.tensorObj X Y)
    (ev' : C'.tensorObj (F.obj X) (F.obj Y) ⟶ C'.tensorUnit.unit)
    (evR' : C'.tensorUnit.unit ⟶ C'.tensorObj (F.obj X) (F.obj Y))
    (εev : ev' ≫ ι ≅ χApp χ X Y ≫ F.map ev)
    (εR : evR' ≫ χApp χ X Y ≅ ι ≫ F.map evR) :
    F.map (C.serreComposite Br evR ev) ≅ C'.serreComposite Br' evR' ev' :=
  let natLeft {W W' : B} (f : W ⟶ W') :
      C'.tensorHom (𝟙 (F.obj X)) (F.map f) ≫ χApp χ X W' ≅
        χApp χ X W ≫ F.map (C.tensorHom (𝟙 X) f) :=
    whiskerRightIso (C'.tensorHomIso (F.mapId X).symm (Iso.refl (F.map f))) _ ≪≫
      tensorComparisonNat χ (𝟙 X) f
  let natRight : C'.tensorHom (F.map (Br.braiding.bApp X X)) (𝟙 (F.obj Y)) ≫
        χApp χ (C.tensorObj X X) Y ≅
      χApp χ (C.tensorObj X X) Y ≫ F.map (C.tensorHom (Br.braiding.bApp X X) (𝟙 Y)) :=
    whiskerRightIso (C'.tensorHomIso (Iso.refl (F.map (Br.braiding.bApp X X))) (F.mapId Y).symm)
        _ ≪≫ tensorComparisonNat χ (Br.braiding.bApp X X) (𝟙 Y)
  let assocSquare : C'.assocApp (F.obj X) (F.obj X) (F.obj Y) ≫
        C'.tensorHom (𝟙 (F.obj X)) (χApp χ X Y) ≫ χApp χ X (C.tensorObj X Y) ≅
      C'.tensorHom (χApp χ X X) (𝟙 (F.obj Y)) ≫ χApp χ (C.tensorObj X X) Y ≫
        F.map (C.assocApp X X Y) :=
    (ω X X Y).symm
  let s₁ : 𝟙 (F.obj X) ≫ F.map (C.tensorUnit.rInvApp X) ≅
      C'.tensorUnit.rInvApp (F.obj X) ≫
        C'.tensorHom (𝟙 (F.obj X)) ι ≫ χApp χ X C.tensorUnit.unit :=
    λ_ _ ≪≫ ((λ_ _).symm ≪≫ whiskerRightIso (C'.tensorUnit.rCounitIso (F.obj X)).symm _ ≪≫
      α_ _ _ _ ≪≫ whiskerLeftIso _ (whiskerRightIso (δ X).symm _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (α_ _ _ _ ≪≫ whiskerLeftIso _ ((F.mapComp _ _).symm ≪≫
          F.map₂Iso (C.tensorUnit.rUnitIso X) ≪≫ F.mapId _) ≪≫ ρ_ _)))
  let s₂ : (C'.tensorHom (𝟙 (F.obj X)) ι ≫ χApp χ X C.tensorUnit.unit) ≫
        F.map (C.tensorHom (𝟙 X) evR) ≅
      C'.tensorHom (𝟙 (F.obj X)) evR' ≫
        C'.tensorHom (𝟙 (F.obj X)) (χApp χ X Y) ≫ χApp χ X (C.tensorObj X Y) :=
    Iso.refl _ ≪⊗≫
      whiskerLeftIso (C'.tensorHom (𝟙 (F.obj X)) ι) (natLeft evR).symm ≪⊗≫
      whiskerRightIso ((C'.tensorCompLeft (F.obj X) ι (F.map evR)).symm ≪≫
          C'.tensorHomIso (Iso.refl (𝟙 (F.obj X))) εR.symm ≪≫
          C'.tensorCompLeft (F.obj X) evR' (χApp χ X Y))
        (χApp χ X (C.tensorObj X Y)) ≪⊗≫ Iso.refl _
  let s₃ : (C'.tensorHom (𝟙 (F.obj X)) (χApp χ X Y) ≫ χApp χ X (C.tensorObj X Y)) ≫
        F.map (C.assocInvApp X X Y) ≅
      C'.assocInvApp (F.obj X) (F.obj X) (F.obj Y) ≫
        C'.tensorHom (χApp χ X X) (𝟙 (F.obj Y)) ≫ χApp χ (C.tensorObj X X) Y :=
    Iso.refl _ ≪⊗≫
      whiskerRightIso (C'.assocCounitIso (F.obj X) (F.obj X) (F.obj Y)).symm
        ((C'.tensorHom (𝟙 (F.obj X)) (χApp χ X Y) ≫ χApp χ X (C.tensorObj X Y)) ≫
          F.map (C.assocInvApp X X Y)) ≪⊗≫
      whiskerLeftIso (C'.assocInvApp (F.obj X) (F.obj X) (F.obj Y))
        (whiskerRightIso assocSquare (F.map (C.assocInvApp X X Y))) ≪⊗≫
      whiskerLeftIso (C'.assocInvApp (F.obj X) (F.obj X) (F.obj Y) ≫
          C'.tensorHom (χApp χ X X) (𝟙 (F.obj Y)) ≫ χApp χ (C.tensorObj X X) Y)
        ((F.mapComp (C.assocApp X X Y) (C.assocInvApp X X Y)).symm ≪≫
          F.map₂Iso (C.assocUnitIso X X Y).symm ≪≫ F.mapId _) ≪⊗≫ Iso.refl _
  let s₄ : (C'.tensorHom (χApp χ X X) (𝟙 (F.obj Y)) ≫ χApp χ (C.tensorObj X X) Y) ≫
        F.map (C.tensorHom (Br.braiding.bApp X X) (𝟙 Y)) ≅
      C'.tensorHom (Br'.braiding.bApp (F.obj X) (F.obj X)) (𝟙 (F.obj Y)) ≫
        C'.tensorHom (χApp χ X X) (𝟙 (F.obj Y)) ≫ χApp χ (C.tensorObj X X) Y :=
    Iso.refl _ ≪⊗≫
      whiskerLeftIso (C'.tensorHom (χApp χ X X) (𝟙 (F.obj Y)))
        natRight.symm ≪⊗≫
      whiskerRightIso ((C'.tensorCompRight (χApp χ X X) (F.map (Br.braiding.bApp X X))
            (F.obj Y)).symm ≪≫
          C'.tensorHomIso (show Br'.braiding.bApp (F.obj X) (F.obj X) ≫ χApp χ X X ≅
            χApp χ X X ≫ F.map (Br.braiding.bApp X X) from u X X).symm
            (Iso.refl (𝟙 (F.obj Y))) ≪≫
          C'.tensorCompRight (Br'.braiding.bApp (F.obj X) (F.obj X)) (χApp χ X X) (F.obj Y))
        (χApp χ (C.tensorObj X X) Y) ≪⊗≫ Iso.refl _
  let s₅ : (C'.tensorHom (χApp χ X X) (𝟙 (F.obj Y)) ≫ χApp χ (C.tensorObj X X) Y) ≫
        F.map (C.assocApp X X Y) ≅
      C'.assocApp (F.obj X) (F.obj X) (F.obj Y) ≫
        C'.tensorHom (𝟙 (F.obj X)) (χApp χ X Y) ≫ χApp χ X (C.tensorObj X Y) :=
    α_ _ _ _ ≪≫ assocSquare.symm
  let s₆ : (C'.tensorHom (𝟙 (F.obj X)) (χApp χ X Y) ≫ χApp χ X (C.tensorObj X Y)) ≫
        F.map (C.tensorHom (𝟙 X) ev) ≅
      C'.tensorHom (𝟙 (F.obj X)) ev' ≫
        C'.tensorHom (𝟙 (F.obj X)) ι ≫ χApp χ X C.tensorUnit.unit :=
    Iso.refl _ ≪⊗≫
      whiskerLeftIso (C'.tensorHom (𝟙 (F.obj X)) (χApp χ X Y)) (natLeft ev).symm ≪⊗≫
      whiskerRightIso ((C'.tensorCompLeft (F.obj X) (χApp χ X Y) (F.map ev)).symm ≪≫
          C'.tensorHomIso (Iso.refl (𝟙 (F.obj X))) εev.symm ≪≫
          C'.tensorCompLeft (F.obj X) ev' ι)
        (χApp χ X C.tensorUnit.unit) ≪⊗≫ Iso.refl _
  let s₇ : (C'.tensorHom (𝟙 (F.obj X)) ι ≫ χApp χ X C.tensorUnit.unit) ≫
        F.map (C.tensorUnit.rApp X) ≅ C'.tensorUnit.rApp (F.obj X) ≫ 𝟙 (F.obj X) :=
    α_ _ _ _ ≪≫ δ X ≪≫ (ρ_ _).symm
  F.mapComp _ _ ≪≫ whiskerLeftIso _ (F.mapComp _ _ ≪≫ whiskerLeftIso _ (F.mapComp _ _ ≪≫
    whiskerLeftIso _ (F.mapComp _ _ ≪≫ whiskerLeftIso _ (F.mapComp _ _ ≪≫
      whiskerLeftIso _ (F.mapComp _ _))))) ≪≫ (λ_ _).symm ≪≫
    pasteNat s₁ (pasteNat s₂ (pasteNat s₃ (pasteNat s₄ (pasteNat s₅ (pasteNat s₆ s₇))))) ≪≫
    ρ_ _

end CategoryTheory.Bicategory.TensorComparison

namespace CategoryTheory.Bicategory

open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

variable {M : SymMonBicat.{w₁, v₁, u₁}} {M' : SymMonBicat.{w₂, v₂, u₂}}

/-- The *comparison of Serre automorphisms* `Z S_X ≅ S_{Z X}` of a symmetric monoidal
homomorphism `Z` at a dual pair `(X, X^∨, ev, coev)` with a right adjoint `ev ⊣ evR`.  The Serre
automorphism of `Z X` is formed with the images `χ ≫ Z ev ≫ ι⁻¹` and `(ι ≫ Z evR) ≫ χ⁻¹` of the
evaluation and of its right adjoint, which are adjoint.  These are compared with `Z ev` and
`Z evR` by the counits of the adjoint equivalences `ι` and `χ`, two comparisons that are mates
of each other, and the 2-cell is the pasting of these with the constraints of `Z`
(`TensorComparison.serreSquarePasting`).

See more: standard textbooks
Convention: the comparison runs from the image of the Serre automorphism of `X` to the Serre automorphism of the image; composition is written in diagrammatic order. -/
def TensorComparison.mapSerreAutomorphism (Z : SymmetricMonoidalHomomorphism M M')
    (D : M.AdjointDualPair) :
    Z.map D.serre ≅ M'.monoidal.serreComposite M'.symmetric.toBraidedMonoidalBicategory
      ((Z.ι.hom ≫ Z.map D.evR) ≫ Z.χ.inv.app (D.pair.left, D.pair.right))
      (Z.mapEv D.pair.ev) :=
  TensorComparison.serreSquarePasting Z.χ.hom Z.ι.hom Z.ω Z.δ Z.u D.pair.ev D.evR
    (Z.mapEv D.pair.ev) _ (Z.mapEvSquare D.pair.ev)
    (α_ _ _ _ ≪≫ whiskerLeftIso _ (Z.χ.appEquivalence (D.pair.left, D.pair.right)).counit ≪≫
      ρ_ _)

end CategoryTheory.Bicategory

namespace CategoryTheory.Bicategory.SymmetricMonoidalHomomorphism

open scoped Pseudofunctor.StrongTrans

variable {M : SymMonBicat.{w₁, v₁, u₁}} {M' : SymMonBicat.{w₂, v₂, u₂}}

/-- The Calabi–Yau object `X′` of the target is an *image* of the Calabi–Yau object `(X, λ)` of
the source under the symmetric monoidal homomorphism `Z`, with constraints
`χ : Z A ⊗′ Z B ⟶ Z (A ⊗ B)` and `ι : I′ ⟶ Z I`.  Write `X^∨`, `ev : X ⊗ X^∨ ⟶ I` and
`evR : I ⟶ X ⊗ X^∨` for the dual, the evaluation and its right adjoint which `(X, λ)` carries.
The relation holds when there exist

* 1-cells `ev′ : Z X ⊗′ Z X^∨ ⟶ I′` and `coev′ : I′ ⟶ Z X^∨ ⊗′ Z X` with two invertible cusp
  2-cells, which make `Z X` and `Z X^∨` a dual pair;
* a 1-cell `evR′ : I′ ⟶ Z X ⊗′ Z X^∨` with an adjunction `ev′ ⊣ evR′`;
* invertible 2-cells `εev : ev′ ≫ ι ≅ χ ≫ Z ev` and `εR : evR′ ≫ χ ≅ ι ≫ Z evR`, which exhibit
  `ev′` and `evR′` as the images of `ev` and `evR` up to the constraints of `Z`,

such that `Z X` is fully dualizable, `εR` is the mate of the inverse of `εev` under the
adjunctions `ev′ ⊣ evR′` and `Z ev ⊣ Z evR`, and `X′` is the Calabi–Yau object with underlying
object `Z X`, these duality data, and the trivialisation `λ′ : S_{Z X} ⇒ 1` composed of the
inverse of the comparison `Z S_X ≅ S_{Z X}` that `εev` and `εR` give
(`TensorComparison.serreSquarePasting`), the image `Z λ : Z S_X ⇒ Z 1_X`, and
the unit constraint `Z 1_X ≅ 1_{Z X}` of `Z`.

See more: standard textbooks
Convention: the oriented setting: Calabi–Yau objects are fully dualizable objects with trivialised Serre automorphism (not Lurie's noncompact ones). The image is a relation, duality data and comparisons asserted to exist; coevaluation and cusps are not compared, the evaluation determining them up to iso. -/
def IsCalabiYauImage (Z : SymmetricMonoidalHomomorphism M M') (X : M.CalabiYauObject)
    (X' : M'.CalabiYauObject) : Prop :=
  ∃ (ev' : M'.monoidal.tensorObj (Z.obj X.dual.pair.left) (Z.obj X.dual.pair.right) ⟶
        M'.monoidal.tensorUnit.unit)
    (coev' : M'.monoidal.tensorUnit.unit ⟶
        M'.monoidal.tensorObj (Z.obj X.dual.pair.right) (Z.obj X.dual.pair.left))
    (cuspLeft' : M'.monoidal.leftCuspPath ev' coev' ≅ 𝟙 (Z.obj X.dual.pair.left))
    (cuspRight' : M'.monoidal.rightCuspPath ev' coev' ≅ 𝟙 (Z.obj X.dual.pair.right))
    (evR' : M'.monoidal.tensorUnit.unit ⟶
        M'.monoidal.tensorObj (Z.obj X.dual.pair.left) (Z.obj X.dual.pair.right))
    (adj' : ev' ⊣ evR')
    (hfd : M'.monoidal.IsFullyDualizableObject (Z.obj X.dual.pair.left))
    (εev : ev' ≫ Z.ι.hom ≅ Z.χApp X.dual.pair.left X.dual.pair.right ≫ Z.map X.dual.pair.ev)
    (εR : evR' ≫ Z.χApp X.dual.pair.left X.dual.pair.right ≅ Z.ι.hom ≫ Z.map X.dual.evR),
    mateEquiv adj' (Z.toPseudofunctor.mapAdjunction X.dual.adj) εev.inv = εR.hom ∧
    X' = ⟨⟨⟨Z.obj X.dual.pair.left, Z.obj X.dual.pair.right, ev', coev', cuspLeft', cuspRight'⟩,
        evR', adj'⟩, hfd,
      (TensorComparison.serreSquarePasting Z.χ.hom Z.ι.hom Z.ω Z.δ Z.u X.dual.pair.ev
        X.dual.evR ev' evR' εev εR).symm ≪≫ Z.map₂Iso X.triv ≪≫ Z.mapId _⟩

end CategoryTheory.Bicategory.SymmetricMonoidalHomomorphism
