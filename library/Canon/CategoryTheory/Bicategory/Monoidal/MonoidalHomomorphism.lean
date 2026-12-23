/-
Monoidal homomorphisms between monoidal bicategories.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Defs.MonoidalBicategory
import Canon.CategoryTheory.Bicategory.Monoidal.Symmetric
import Mathlib.CategoryTheory.Bicategory.EqToHom

/-!
# Monoidal homomorphisms

A monoidal homomorphism between monoidal bicategories is a pseudofunctor `F` with an adjoint
equivalence `χ` comparing the two tensor products, an adjoint equivalence `ι` comparing the two
units, and three invertible modifications `ω`, `γ`, `δ` for associativity and the two unit
laws, subject to the axioms (HTA1) and (HTA2).

The pieces of this definition depend only on `F`, on the transformation underlying `χ` and on
the 1-cell underlying `ι`; they are collected in the namespace
`CategoryTheory.Bicategory.TensorComparison`.

## Main definitions

* `CategoryTheory.Bicategory.MonoidalHomomorphism`: a monoidal homomorphism.
* `CategoryTheory.Bicategory.TensorComparison.AssocCell`, `LeftUnitCell`, `RightUnitCell`: the
  types of the components of `ω`, `γ`, `δ`.
* `CategoryTheory.Bicategory.TensorComparison.hta1Left`, `hta1Right`, `hta2Left`, `hta2Right`:
  the two sides of each axiom.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {S : TensorAssociator M} {S' : TensorAssociator M'}

/-- `F` applied to a square `p ≫ x' ≅ x ≫ q`, conjugated by the comparisons `F.mapComp`. -/
def _root_.CategoryTheory.Pseudofunctor.mapSquare (F : M ⥤ᵖ M') {a b c d : M} {p : a ⟶ b}
    {x' : b ⟶ d} {x : a ⟶ c} {q : c ⟶ d} (n : p ≫ x' ≅ x ≫ q) :
    F.map p ≫ F.map x' ≅ F.map x ≫ F.map q :=
  (F.mapComp p x').symm ≪≫ F.map₂Iso n ≪≫ F.mapComp x q

/-- The comparison `F(p ≫ q ≫ r) ≅ F(p) ≫ F(q) ≫ F(r)`. -/
def _root_.CategoryTheory.Pseudofunctor.mapComp₃ (F : M ⥤ᵖ M') {a b c d : M} (p : a ⟶ b)
    (q : b ⟶ c) (r : c ⟶ d) : F.map (p ≫ q ≫ r) ≅ F.map p ≫ F.map q ≫ F.map r :=
  F.mapComp p (q ≫ r) ≪≫ whiskerLeftIso (F.map p) (F.mapComp q r)

/-- The pseudonaturality 2-cell of a transformation `χ : F(-) ⊗ F(-) ⟶ F(- ⊗ -)` at a pair
of 1-cells. -/
def tensorComparisonNat {F : M ⥤ᵖ M'} (χ : (F.prod F).comp S'.tensor ⟶ S.tensor.comp F)
    {A B A' B' : M} (f : A ⟶ A') (g : B ⟶ B') :
    S'.tensorHom (F.map f) (F.map g) ≫ χ.app (A', B') ≅
      χ.app (A, B) ≫ F.map (S.tensorHom f g) :=
  χ.naturality (f ×ₘ g)

end CategoryTheory.Bicategory

namespace CategoryTheory.Bicategory.TensorAssociator

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] (S : TensorAssociator M)

/-- The tensor product of two invertible 2-cells between composites of three 1-cells, written
between composites of three tensor products by means of the tensorator. -/
def tensorIso33 {a b c d b' c' a' e f g e' f' : M} {x₁ : a ⟶ b} {x₂ : b ⟶ c} {x₃ : c ⟶ d}
    {y₁ : a ⟶ b'} {y₂ : b' ⟶ c'} {y₃ : c' ⟶ d} {z₁ : a' ⟶ e} {z₂ : e ⟶ f} {z₃ : f ⟶ g}
    {w₁ : a' ⟶ e'} {w₂ : e' ⟶ f'} {w₃ : f' ⟶ g} (e₁ : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂ ≫ y₃)
    (e₂ : z₁ ≫ z₂ ≫ z₃ ≅ w₁ ≫ w₂ ≫ w₃) :
    S.tensorHom x₁ z₁ ≫ S.tensorHom x₂ z₂ ≫ S.tensorHom x₃ z₃ ≅
      S.tensorHom y₁ w₁ ≫ S.tensorHom y₂ w₂ ≫ S.tensorHom y₃ w₃ :=
  whiskerLeftIso _ (tensorator S.tensor x₂ x₃ z₂ z₃) ≪≫ tensorator S.tensor x₁ _ z₁ _ ≪≫
    S.tensorHomIso e₁ e₂ ≪≫ (tensorator S.tensor y₁ _ w₁ _).symm ≪≫
    whiskerLeftIso _ (tensorator S.tensor y₂ y₃ w₂ w₃).symm

/-- The tensor product of two invertible 2-cells from single 1-cells to composites of three
1-cells, written with its target split by means of the tensorator. -/
def tensorIso13 {a d b' c' a' g e' f' : M} {x : a ⟶ d} {y₁ : a ⟶ b'} {y₂ : b' ⟶ c'}
    {y₃ : c' ⟶ d} {z : a' ⟶ g} {w₁ : a' ⟶ e'} {w₂ : e' ⟶ f'} {w₃ : f' ⟶ g}
    (e₁ : x ≅ y₁ ≫ y₂ ≫ y₃) (e₂ : z ≅ w₁ ≫ w₂ ≫ w₃) :
    S.tensorHom x z ≅ S.tensorHom y₁ w₁ ≫ S.tensorHom y₂ w₂ ≫ S.tensorHom y₃ w₃ :=
  S.tensorHomIso e₁ e₂ ≪≫ (tensorator S.tensor y₁ _ w₁ _).symm ≪≫
    whiskerLeftIso _ (tensorator S.tensor y₂ y₃ w₂ w₃).symm

end CategoryTheory.Bicategory.TensorAssociator

namespace CategoryTheory.TensorUnit

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {S : TensorAssociator M} (U : TensorUnit S)

/-- The right unitor in the direction `X ⟶ X ⊗ 1`: the component of the adjoint inverse of
`rightUnitor`. -/
abbrev rInvApp (X : M) : X ⟶ S.tensorObj X U.unit := U.rightUnitor.inv.app X

/-- The unit of the adjoint equivalence `rightUnitor` at `X`, inverted:
`rApp X ≫ rInvApp X ≅ 𝟙 (X ⊗ 1)`. -/
def rUnitIso (X : M) : U.rApp X ≫ U.rInvApp X ≅ 𝟙 (S.tensorObj X U.unit) where
  hom := U.rightUnitor.unit.inv.as.app X
  inv := U.rightUnitor.unit.hom.as.app X
  hom_inv_id := congrArg (fun m => m.as.app X) U.rightUnitor.unit.inv_hom_id
  inv_hom_id := congrArg (fun m => m.as.app X) U.rightUnitor.unit.hom_inv_id

/-- The counit of the adjoint equivalence `rightUnitor` at `X`:
`rInvApp X ≫ rApp X ≅ 𝟙 X`. -/
def rCounitIso (X : M) : U.rInvApp X ≫ U.rApp X ≅ 𝟙 X where
  hom := U.rightUnitor.counit.hom.as.app X
  inv := U.rightUnitor.counit.inv.as.app X
  hom_inv_id := congrArg (fun m => m.as.app X) U.rightUnitor.counit.hom_inv_id
  inv_hom_id := congrArg (fun m => m.as.app X) U.rightUnitor.counit.inv_hom_id

/-- The unit of the adjoint equivalence `leftUnitor` at `X`: `𝟙 (1 ⊗ X)` is `lApp X` followed by
the component of the inverse. -/
def lUnitIso (X : M) : 𝟙 (S.tensorObj U.unit X) ≅ U.lApp X ≫ U.leftUnitor.inv.app X where
  hom := U.leftUnitor.unit.hom.as.app X
  inv := U.leftUnitor.unit.inv.as.app X
  hom_inv_id := congrArg (fun m => m.as.app X) U.leftUnitor.unit.hom_inv_id
  inv_hom_id := congrArg (fun m => m.as.app X) U.leftUnitor.unit.inv_hom_id

/-- The left unitor at `1 ⊗ 1` is `1 ⊗ l`: both become equal after `l`, by pseudonaturality, and
`l` can be cancelled. -/
def lAppTensorUnit :
    S.tensorHom (𝟙 U.unit) (U.lApp U.unit) ≅ U.lApp (S.tensorObj U.unit U.unit) :=
  (ρ_ _).symm ≪≫ whiskerLeftIso _ (U.lUnitIso U.unit) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (U.lNat (U.lApp U.unit)) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (U.lUnitIso U.unit).symm ≪≫ ρ_ _

end CategoryTheory.TensorUnit

namespace CategoryTheory.Bicategory.TwoUnitors

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {S : TensorAssociator M} {U : TensorUnit S}
  (ν : TwoUnitors U)

/-- The middle 2-unitor closed up to an automorphism of `A ⊗ B`: the composite
`r• ⊗ 1, a, 1 ⊗ l` of the triangle is isomorphic to the identity, by `middleApp` and the counit
of the right unitor. -/
def μFig (A B : M) :
    S.tensorHom (U.rInvApp A) (𝟙 B) ≫ S.assocApp A U.unit B ≫ S.tensorHom (𝟙 A) (U.lApp B) ≅
      𝟙 (S.tensorObj A B) :=
  whiskerLeftIso _ (ν.middleApp A B) ≪≫ tensorator S.tensor _ _ _ _ ≪≫
    S.tensorHomIso (U.rCounitIso A) (λ_ (𝟙 B)) ≪≫ S.tensorIdIso A B

end CategoryTheory.Bicategory.TwoUnitors

namespace CategoryTheory.Bicategory.TensorComparison

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {S : TensorAssociator M} {S' : TensorAssociator M'} {F : M ⥤ᵖ M'}
  (χ : (F.prod F).comp S'.tensor ⟶ S.tensor.comp F)

/-- The component `χ_{A,B} : FA ⊗′ FB ⟶ F(A ⊗ B)`, typed in the objects `tensorObj`. -/
abbrev χApp (A B : M) : S'.tensorObj (F.obj A) (F.obj B) ⟶ F.obj (S.tensorObj A B) :=
  χ.app (A, B)

/-- The pseudonaturality 2-cell of `χ`, typed through `χApp`. -/
def χNat {A B A' B' : M} (f : A ⟶ A') (g : B ⟶ B') :
    S'.tensorHom (F.map f) (F.map g) ≫ χApp χ A' B' ≅ χApp χ A B ≫ F.map (S.tensorHom f g) :=
  tensorComparisonNat χ f g

/-- An associativity cell of `χ` at three objects: an invertible 2-cell from
`χ ⊗ 1, χ, F a` to `a′, 1 ⊗ χ, χ`. -/
abbrev AssocCell (A B C : M) :=
  S'.tensorHom (χ.app (A, B)) (𝟙 (F.obj C)) ≫ χ.app (S.tensorObj A B, C) ≫
      F.map (S.assocApp A B C) ≅
    S'.assocApp (F.obj A) (F.obj B) (F.obj C) ≫ S'.tensorHom (𝟙 (F.obj A)) (χ.app (B, C)) ≫
      χ.app (A, S.tensorObj B C)

/-- A family of associativity cells is a modification if it is natural in the three objects. -/
abbrev AssocCellNatural (ω : ∀ A B C, AssocCell χ A B C) : Prop :=
  ∀ {A B C A' B' C' : M} (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C'),
    S'.tensorHom (S'.tensorHom (F.map f) (F.map g)) (F.map h) ◁ (ω A' B' C').hom ≫
        (pasteNat (S'.assocNat (F.map f) (F.map g) (F.map h))
          (pasteNat (S'.tensorNat (idNat (F.map f)) (tensorComparisonNat χ g h))
            (tensorComparisonNat χ f (S.tensorHom g h)))).hom =
      (pasteNat (S'.tensorNat (tensorComparisonNat χ f g) (idNat (F.map h)))
          (pasteNat (tensorComparisonNat χ (S.tensorHom f g) h)
            (F.mapSquare (S.assocNat f g h)))).hom ≫
        (ω A B C).hom ▷ F.map (S.tensorHom f (S.tensorHom g h))

variable {U : TensorUnit S} {U' : TensorUnit S'} (ι : U'.unit ⟶ F.obj U.unit)

/-- A left unit cell at `A`: an invertible 2-cell from `l′` to `ι ⊗ 1, χ, F l`. -/
abbrev LeftUnitCell (A : M) :=
  U'.lApp (F.obj A) ≅ S'.tensorHom ι (𝟙 (F.obj A)) ≫ χ.app (U.unit, A) ≫ F.map (U.lApp A)

/-- A family of left unit cells is a modification if it is natural in the object. -/
abbrev LeftUnitCellNatural (γ : ∀ A, LeftUnitCell χ ι A) : Prop :=
  ∀ {A A' : M} (f : A ⟶ A'),
    S'.tensorHom (𝟙 U'.unit) (F.map f) ◁ (γ A').hom ≫
        (pasteNat (S'.tensorNat (λ_ ι ≪≫ (ρ_ ι).symm ≪≫
            whiskerLeftIso ι (F.mapId U.unit).symm) (idNat (F.map f)))
          (pasteNat (tensorComparisonNat χ (𝟙 U.unit) f)
            (F.mapSquare (U.lNat f)))).hom =
      (U'.lNat (F.map f)).hom ≫ (γ A).hom ▷ F.map f

/-- A right unit cell at `A`: an invertible 2-cell from `1 ⊗ ι, χ, F r` to `r′`, for the
unitors `r : A ⊗ 1 ⟶ A`. -/
abbrev RightUnitCell (A : M) :=
  S'.tensorHom (𝟙 (F.obj A)) ι ≫ χ.app (A, U.unit) ≫ F.map (U.rApp A) ≅ U'.rApp (F.obj A)

/-- A family of right unit cells is a modification if it is natural in the object. -/
abbrev RightUnitCellNatural (δ : ∀ A, RightUnitCell χ ι A) : Prop :=
  ∀ {A A' : M} (f : A ⟶ A'),
    S'.tensorHom (F.map f) (𝟙 U'.unit) ◁ (δ A').hom ≫ (U'.rNat (F.map f)).hom =
      (pasteNat (S'.tensorNat (idNat (F.map f)) (λ_ ι ≪≫ (ρ_ ι).symm ≪≫
            whiskerLeftIso ι (F.mapId U.unit).symm))
          (pasteNat (tensorComparisonNat χ f (𝟙 U.unit))
            (F.mapSquare (U.rNat f)))).hom ≫ (δ A).hom ▷ F.map f

/-- The right unit cell read for the unitors `X ⟶ X ⊗ 1`: the mate of the inverse of `δ` under
the adjoint equivalences of the two right unitors, from `F r•` to `r′•, 1 ⊗ ι, χ`. -/
def δFig (δ : ∀ A, RightUnitCell χ ι A) (A : M) :
    F.map (U.rInvApp A) ≅
      U'.rInvApp (F.obj A) ≫ S'.tensorHom (𝟙 (F.obj A)) ι ≫ χApp χ A U.unit :=
  (λ_ _).symm ≪≫ whiskerRightIso (U'.rCounitIso (F.obj A)).symm _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (whiskerRightIso (δ A).symm _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (α_ _ _ _ ≪≫ whiskerLeftIso _ ((F.mapComp _ _).symm ≪≫
        F.map₂Iso (U.rUnitIso A) ≪≫ F.mapId _) ≪≫ ρ_ _))

/-- The associativity cell in the direction from `a′, 1 ⊗ χ, χ` to `χ ⊗ 1, χ, F a`, typed
through `χApp`. -/
def ωFig (ω : ∀ A B C, AssocCell χ A B C) (A B C : M) :
    S'.assocApp (F.obj A) (F.obj B) (F.obj C) ≫ S'.tensorHom (𝟙 (F.obj A)) (χApp χ B C) ≫
        χApp χ A (S.tensorObj B C) ≅
      S'.tensorHom (χApp χ A B) (𝟙 (F.obj C)) ≫ χApp χ (S.tensorObj A B) C ≫
        F.map (S.assocApp A B C) :=
  (ω A B C).symm

/-- The left unit cell in the direction from `ι ⊗ 1, χ, F l` to `l′`, typed through `χApp`. -/
def γFig (γ : ∀ A, LeftUnitCell χ ι A) (A : M) :
    S'.tensorHom ι (𝟙 (F.obj A)) ≫ χApp χ U.unit A ≫ F.map (U.lApp A) ≅ U'.lApp (F.obj A) :=
  (γ A).symm

/-- The path `(χ⊗1)⊗1, χ⊗1, χ, F(a⊗1), F a, F(1⊗a)` at which both sides of (HTA1) start. -/
abbrev hta1Source (A B C D : M) :
    S'.tensorObj (S'.tensorObj (S'.tensorObj (F.obj A) (F.obj B)) (F.obj C)) (F.obj D) ⟶
      F.obj (S.tensorObj A (S.tensorObj B (S.tensorObj C D))) :=
  S'.tensorHom (S'.tensorHom (χApp χ A B) (𝟙 (F.obj C))) (𝟙 (F.obj D)) ≫
    S'.tensorHom (χApp χ (S.tensorObj A B) C) (𝟙 (F.obj D)) ≫
    χApp χ (S.tensorObj (S.tensorObj A B) C) D ≫
    F.map (S.tensorHom (S.assocApp A B C) (𝟙 D)) ≫ F.map (S.assocApp A (S.tensorObj B C) D) ≫
    F.map (S.tensorHom (𝟙 A) (S.assocApp B C D))

/-- The path `a′, a′, 1⊗(1⊗χ), 1⊗χ, χ` at which both sides of (HTA1) end. -/
abbrev hta1Target (A B C D : M) :
    S'.tensorObj (S'.tensorObj (S'.tensorObj (F.obj A) (F.obj B)) (F.obj C)) (F.obj D) ⟶
      F.obj (S.tensorObj A (S.tensorObj B (S.tensorObj C D))) :=
  S'.assocApp (S'.tensorObj (F.obj A) (F.obj B)) (F.obj C) (F.obj D) ≫
    S'.assocApp (F.obj A) (F.obj B) (S'.tensorObj (F.obj C) (F.obj D)) ≫
    S'.tensorHom (𝟙 (F.obj A)) (S'.tensorHom (𝟙 (F.obj B)) (χApp χ C D)) ≫
    S'.tensorHom (𝟙 (F.obj A)) (χApp χ B (S.tensorObj C D)) ≫
    χApp χ A (S.tensorObj B (S.tensorObj C D))

/-- The path `χ, F(r•⊗1), F a, F(1⊗l)` at which both sides of (HTA2) start; both end at `χ`. -/
abbrev hta2Source (U : TensorUnit S) (A B : M) : S'.tensorObj (F.obj A) (F.obj B) ⟶ F.obj (S.tensorObj A B) :=
  χApp χ A B ≫ F.map (S.tensorHom (U.rInvApp A) (𝟙 B)) ≫ F.map (S.assocApp A U.unit B) ≫
    F.map (S.tensorHom (𝟙 A) (U.lApp B))

/-- The side of (HTA1) through the pentagonator of the target and three cells `ω`, with the
naturality squares of `χ` and of the associator written out. -/
def hta1Left (ω : ∀ A B C, AssocCell χ A B C) (π' : Pentagonator S') (A B C D : M) :
    hta1Source χ A B C D ⟶ hta1Target χ A B C D :=
  𝟙 _ ⊗≫
    (S'.tensorHom (S'.tensorHom (χApp χ A B) (𝟙 (F.obj C))) (𝟙 (F.obj D)) ≫
      S'.tensorHom (χApp χ (S.tensorObj A B) C) (𝟙 (F.obj D))) ◁
      ((χNat χ (S.assocApp A B C) (𝟙 D)).inv ≫
        (S'.tensorHomIso (Iso.refl _) (F.mapId D)).hom ▷
          χApp χ (S.tensorObj A (S.tensorObj B C)) D) ▷
      (F.map (S.assocApp A (S.tensorObj B C) D) ≫
        F.map (S.tensorHom (𝟙 A) (S.assocApp B C D))) ⊗≫
    (S'.tensorIso33 (ωFig χ ω A B C).symm
        (Iso.refl (𝟙 (F.obj D) ≫ 𝟙 (F.obj D) ≫ 𝟙 (F.obj D)))).hom ▷
      (χApp χ (S.tensorObj A (S.tensorObj B C)) D ≫
        F.map (S.assocApp A (S.tensorObj B C) D) ≫
        F.map (S.tensorHom (𝟙 A) (S.assocApp B C D))) ⊗≫
    (S'.tensorHom (S'.assocApp (F.obj A) (F.obj B) (F.obj C)) (𝟙 (F.obj D)) ≫
        S'.tensorHom (S'.tensorHom (𝟙 (F.obj A)) (χApp χ B C)) (𝟙 (F.obj D))) ◁
      (ωFig χ ω A (S.tensorObj B C) D).inv ▷ F.map (S.tensorHom (𝟙 A) (S.assocApp B C D)) ⊗≫
    S'.tensorHom (S'.assocApp (F.obj A) (F.obj B) (F.obj C)) (𝟙 (F.obj D)) ◁
      (S'.assocNat (𝟙 (F.obj A)) (χApp χ B C) (𝟙 (F.obj D))).hom ▷
      (S'.tensorHom (𝟙 (F.obj A)) (χApp χ (S.tensorObj B C) D) ≫
        χApp χ A (S.tensorObj (S.tensorObj B C) D) ≫
        F.map (S.tensorHom (𝟙 A) (S.assocApp B C D))) ⊗≫
    (S'.tensorHom (S'.assocApp (F.obj A) (F.obj B) (F.obj C)) (𝟙 (F.obj D)) ≫
        S'.assocApp (F.obj A) (S'.tensorObj (F.obj B) (F.obj C)) (F.obj D) ≫
        S'.tensorHom (𝟙 (F.obj A)) (S'.tensorHom (χApp χ B C) (𝟙 (F.obj D))) ≫
        S'.tensorHom (𝟙 (F.obj A)) (χApp χ (S.tensorObj B C) D)) ◁
      ((χNat χ (𝟙 A) (S.assocApp B C D)).inv ≫
        (S'.tensorHomIso (F.mapId A) (Iso.refl _)).hom ▷
          χApp χ A (S.tensorObj B (S.tensorObj C D))) ⊗≫
    (S'.tensorHom (S'.assocApp (F.obj A) (F.obj B) (F.obj C)) (𝟙 (F.obj D)) ≫
        S'.assocApp (F.obj A) (S'.tensorObj (F.obj B) (F.obj C)) (F.obj D)) ◁
      (S'.tensorIso33 (Iso.refl (𝟙 (F.obj A) ≫ 𝟙 (F.obj A) ≫ 𝟙 (F.obj A)))
        (ωFig χ ω B C D).symm).hom ▷ χApp χ A (S.tensorObj B (S.tensorObj C D)) ⊗≫
    (π'.app (F.obj A) (F.obj B) (F.obj C) (F.obj D)).hom ▷
      (S'.tensorHom (𝟙 (F.obj A)) (S'.tensorHom (𝟙 (F.obj B)) (χApp χ C D)) ≫
        S'.tensorHom (𝟙 (F.obj A)) (χApp χ B (S.tensorObj C D)) ≫
        χApp χ A (S.tensorObj B (S.tensorObj C D))) ⊗≫ 𝟙 _

/-- The side of (HTA1) through `F` of the pentagonator of the source and two cells `ω`. -/
def hta1Right (ω : ∀ A B C, AssocCell χ A B C) (π : Pentagonator S) (A B C D : M) :
    hta1Source χ A B C D ⟶ hta1Target χ A B C D :=
  𝟙 _ ⊗≫
    (S'.tensorHom (S'.tensorHom (χApp χ A B) (𝟙 (F.obj C))) (𝟙 (F.obj D)) ≫
        S'.tensorHom (χApp χ (S.tensorObj A B) C) (𝟙 (F.obj D)) ≫
        χApp χ (S.tensorObj (S.tensorObj A B) C) D) ◁
      ((F.mapComp₃ _ _ _).inv ≫ F.map₂ (π.app A B C D).hom ≫ (F.mapComp _ _).hom) ⊗≫
    S'.tensorHom (S'.tensorHom (χApp χ A B) (𝟙 (F.obj C))) (𝟙 (F.obj D)) ◁
      (ωFig χ ω (S.tensorObj A B) C D).inv ▷ F.map (S.assocApp A B (S.tensorObj C D)) ⊗≫
    ((S'.assocNat (χApp χ A B) (𝟙 (F.obj C)) (𝟙 (F.obj D))).hom ≫
        S'.assocApp (S'.tensorObj (F.obj A) (F.obj B)) (F.obj C) (F.obj D) ◁
          (S'.tensorHomIso (Iso.refl (χApp χ A B)) (S'.tensorIdIso (F.obj C) (F.obj D))).hom) ▷
      (S'.tensorHom (𝟙 (F.obj (S.tensorObj A B))) (χApp χ C D) ≫
        χApp χ (S.tensorObj A B) (S.tensorObj C D) ≫
        F.map (S.assocApp A B (S.tensorObj C D))) ⊗≫
    S'.assocApp (S'.tensorObj (F.obj A) (F.obj B)) (F.obj C) (F.obj D) ◁
      (S'.tensorNat (idNat (χApp χ A B)) (idNat (χApp χ C D)).symm).hom ▷
      (χApp χ (S.tensorObj A B) (S.tensorObj C D) ≫
        F.map (S.assocApp A B (S.tensorObj C D))) ⊗≫
    (S'.assocApp (S'.tensorObj (F.obj A) (F.obj B)) (F.obj C) (F.obj D) ≫
        S'.tensorHom (𝟙 (S'.tensorObj (F.obj A) (F.obj B))) (χApp χ C D)) ◁
      (ωFig χ ω A B (S.tensorObj C D)).inv ⊗≫
    S'.assocApp (S'.tensorObj (F.obj A) (F.obj B)) (F.obj C) (F.obj D) ◁
      ((S'.tensorHomIso (S'.tensorIdIso (F.obj A) (F.obj B)).symm
            (Iso.refl (χApp χ C D))).hom ▷
          S'.assocApp (F.obj A) (F.obj B) (F.obj (S.tensorObj C D)) ≫
        (S'.assocNat (𝟙 (F.obj A)) (𝟙 (F.obj B)) (χApp χ C D)).hom) ▷
      (S'.tensorHom (𝟙 (F.obj A)) (χApp χ B (S.tensorObj C D)) ≫
        χApp χ A (S.tensorObj B (S.tensorObj C D))) ⊗≫ 𝟙 _

/-- The side of (HTA2) through `δ`, `ω`, `γ` and the middle 2-unitor of the target. -/
def hta2Left (ω : ∀ A B C, AssocCell χ A B C) (γ : ∀ A, LeftUnitCell χ ι A)
    (δ : ∀ A, RightUnitCell χ ι A) (ν' : TwoUnitors U') (A B : M) : hta2Source χ U A B ⟶ χApp χ A B :=
  𝟙 _ ⊗≫
    ((χNat χ (U.rInvApp A) (𝟙 B)).inv ≫
        (S'.tensorHomIso (Iso.refl _) (F.mapId B)).hom ▷ χApp χ (S.tensorObj A U.unit) B) ▷
      (F.map (S.assocApp A U.unit B) ≫ F.map (S.tensorHom (𝟙 A) (U.lApp B))) ⊗≫
    (S'.tensorIso13 (δFig χ ι δ A)
        (λ_ (𝟙 (F.obj B) ≫ 𝟙 (F.obj B)) ≪≫ λ_ (𝟙 (F.obj B))).symm).hom ▷
      (χApp χ (S.tensorObj A U.unit) B ≫ F.map (S.assocApp A U.unit B) ≫
        F.map (S.tensorHom (𝟙 A) (U.lApp B))) ⊗≫
    (S'.tensorHom (U'.rInvApp (F.obj A)) (𝟙 (F.obj B)) ≫
        S'.tensorHom (S'.tensorHom (𝟙 (F.obj A)) ι) (𝟙 (F.obj B))) ◁
      (ωFig χ ω A U.unit B).inv ▷ F.map (S.tensorHom (𝟙 A) (U.lApp B)) ⊗≫
    S'.tensorHom (U'.rInvApp (F.obj A)) (𝟙 (F.obj B)) ◁
      (S'.assocNat (𝟙 (F.obj A)) ι (𝟙 (F.obj B))).hom ▷
      (S'.tensorHom (𝟙 (F.obj A)) (χApp χ U.unit B) ≫ χApp χ A (S.tensorObj U.unit B) ≫
        F.map (S.tensorHom (𝟙 A) (U.lApp B))) ⊗≫
    (S'.tensorHom (U'.rInvApp (F.obj A)) (𝟙 (F.obj B)) ≫
        S'.assocApp (F.obj A) U'.unit (F.obj B) ≫
        S'.tensorHom (𝟙 (F.obj A)) (S'.tensorHom ι (𝟙 (F.obj B))) ≫
        S'.tensorHom (𝟙 (F.obj A)) (χApp χ U.unit B)) ◁
      ((χNat χ (𝟙 A) (U.lApp B)).inv ≫
        (S'.tensorHomIso (F.mapId A) (Iso.refl _)).hom ▷ χApp χ A B) ⊗≫
    (S'.tensorHom (U'.rInvApp (F.obj A)) (𝟙 (F.obj B)) ≫
        S'.assocApp (F.obj A) U'.unit (F.obj B)) ◁
      (S'.tensorIso13 (λ_ (𝟙 (F.obj A) ≫ 𝟙 (F.obj A)) ≪≫ λ_ (𝟙 (F.obj A))).symm
        (γFig χ ι γ B).symm).inv ▷ χApp χ A B ⊗≫
    (ν'.μFig (F.obj A) (F.obj B)).hom ▷ χApp χ A B ⊗≫ 𝟙 _

/-- The side of (HTA2) through `F` of the middle 2-unitor of the source. -/
def hta2Right (ν : TwoUnitors U) (A B : M) : hta2Source χ U A B ⟶ χApp χ A B :=
  𝟙 _ ⊗≫
    χApp χ A B ◁ ((F.mapComp₃ _ _ _).inv ≫ F.map₂ (ν.μFig A B).hom ≫
      (F.mapId (S.tensorObj A B)).hom) ⊗≫ 𝟙 _

/-- The axiom (HTA1) of a monoidal homomorphism, for a comparison `χ` and associativity cells
`ω`: at all objects `A`, `B`, `C`, `D` the pasting of three cells `ω` with the pentagonator `π′`
of the target is equal to the pasting of two cells `ω` with the image under `F` of the
pentagonator `π` of the source.

See more: schommer-pries-thesis-2d-extended-tqft p.118
See more: schommer-pries-thesis-2d-extended-tqft p.118
See more: schommer-pries-thesis-2d-extended-tqft p.119
Convention: this is one of the two axioms of the definition, stated for the constraint cells by themselves; `ω` is stored as the inverse of the source's cell, and the axiom is taken in the form of Hansen and Shulman. -/
def HTA1 (ω : ∀ A B C, AssocCell χ A B C) (π : Pentagonator S) (π' : Pentagonator S') : Prop :=
  ∀ A B C D : M, hta1Left χ ω π' A B C D = hta1Right χ ω π A B C D

/-- The axiom (HTA2) of a monoidal homomorphism, for comparisons `χ`, `ι` and cells `ω`, `γ`,
`δ`: at all objects `A`, `B` the pasting of `δ`, `ω` and `γ` with the middle 2-unitor of the
target is equal to the image under `F` of the middle 2-unitor of the source.

See more: schommer-pries-thesis-2d-extended-tqft p.118
See more: schommer-pries-thesis-2d-extended-tqft p.118
See more: schommer-pries-thesis-2d-extended-tqft p.119
Convention: this is one of the two axioms of the definition, stated for the constraint cells by themselves; `ω` and `γ` are stored as the inverses of the source's cells and `δ` as the inverse of the mate of the source's cell, and the axiom is taken in the form of Hansen and Shulman. -/
def HTA2 (ω : ∀ A B C, AssocCell χ A B C) (γ : ∀ A, LeftUnitCell χ ι A)
    (δ : ∀ A, RightUnitCell χ ι A) (ν : TwoUnitors U) (ν' : TwoUnitors U') : Prop :=
  ∀ A B : M, hta2Left χ ι ω γ δ ν' A B = hta2Right χ ν A B

end CategoryTheory.Bicategory.TensorComparison

namespace CategoryTheory.Bicategory

open TensorComparison

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']

/-- A *monoidal homomorphism* `H : M → M′` of monoidal bicategories. It consists of a
homomorphism of bicategories `H`; a transformation `χ` with components `Ha ⊗′ Hb → H(a ⊗ b)`
and a 1-cell `ι : 1′ → H 1`, each with a chosen adjoint equivalence; and invertible
modifications `ω` (associativity), `γ` and `δ` (left and right unit), given by their components
together with their naturality. The axiom (HTA1) equates the pasting of three cells `ω` with the
pentagonator of `M′` to that of two cells `ω` with the image of the pentagonator of `M`; the
axiom (HTA2) equates the pasting of `δ`, `ω`, `γ` with the middle 2-unitor of `M′` to the image
of the middle 2-unitor of `M`.

See more: schommer-pries-thesis-2d-extended-tqft p.118
See more: schommer-pries-thesis-2d-extended-tqft p.119
See more: schommer-pries-thesis-2d-extended-tqft p.118
Convention: composition is written in diagrammatic order; `ω` and `γ` are stored as the inverses of the cells of the source, and `δ` as the inverse of the mate of the source's cell for the right unitors `a ⊗ 1 → a`; the two axioms are taken in the form of Hansen and Shulman for a one-object tricategory. -/
structure MonoidalHomomorphism (MB : MonoidalBicategory M) (MB' : MonoidalBicategory M') extends
    Pseudofunctor M M' where
  /-- The tensor comparison `χ`, an adjoint equivalence of transformations. -/
  χ : Bicategory.Equivalence ((toPseudofunctor.prod toPseudofunctor).comp MB'.tensor)
    (MB.tensor.comp toPseudofunctor)
  /-- The unit comparison `ι`, an adjoint equivalence. -/
  ι : Bicategory.Equivalence MB'.tensorUnit.unit (obj MB.tensorUnit.unit)
  /-- The associativity cell `ω_{A,B,C}`, from `χ ⊗ 1, χ, H a` to `a′, 1 ⊗ χ, χ`. -/
  ω (A B C : M) : AssocCell χ.hom A B C
  /-- `ω` is a modification. -/
  ω_naturality : AssocCellNatural χ.hom ω
  /-- The left unit cell `γ_A`, from `l′` to `ι ⊗ 1, χ, H l`. -/
  γ (A : M) : LeftUnitCell χ.hom ι.hom A
  /-- `γ` is a modification. -/
  γ_naturality : LeftUnitCellNatural χ.hom ι.hom γ
  /-- The right unit cell `δ_A`, from `1 ⊗ ι, χ, H r` to `r′`. -/
  δ (A : M) : RightUnitCell χ.hom ι.hom A
  /-- `δ` is a modification. -/
  δ_naturality : RightUnitCellNatural χ.hom ι.hom δ
  /-- The axiom (HTA1). -/
  hta1 : HTA1 χ.hom ω MB.pentagonator MB'.pentagonator
  /-- The axiom (HTA2). -/
  hta2 : HTA2 χ.hom ι.hom ω γ δ MB.twoUnitors MB'.twoUnitors

/-- The component `χ_{A,B} : HA ⊗′ HB ⟶ H(A ⊗ B)` of a monoidal homomorphism. -/
abbrev MonoidalHomomorphism.χApp {MB : MonoidalBicategory M} {MB' : MonoidalBicategory M'}
    (H : MonoidalHomomorphism MB MB') (A B : M) :
    MB'.tensorObj (H.obj A) (H.obj B) ⟶ H.obj (MB.tensorObj A B) :=
  TensorComparison.χApp H.χ.hom A B

end CategoryTheory.Bicategory
