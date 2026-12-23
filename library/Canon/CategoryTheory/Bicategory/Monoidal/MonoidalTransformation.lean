/-
Monoidal and braided monoidal transformations.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.BraidedHomomorphism

/-!
# Monoidal transformations

A monoidal transformation between monoidal homomorphisms `H₁`, `H₂` is a transformation `θ` of
the underlying homomorphisms with an invertible modification `Π` for the tensor products and an
invertible 2-cell `M` for the units, subject to three axioms (MBTA1)–(MBTA3). Between braided
monoidal homomorphisms it is braided if it satisfies also (BTA1).

## Main definitions

* `CategoryTheory.Bicategory.MonoidalTransformation H₁ H₂`: a monoidal transformation.
* `CategoryTheory.Bicategory.BraidedMonoidalTransformation H₁ H₂`: a braided monoidal
  transformation.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory.TensorComparison

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {S : TensorAssociator M} {S' : TensorAssociator M'} {U : TensorUnit S} {U' : TensorUnit S'}
  {F₁ F₂ : M ⥤ᵖ M'}

/-- A tensor modification cell of a transformation `θ` at two objects: an invertible 2-cell
from `θ ⊗ θ, χ₂` to `χ₁, θ`. -/
abbrev TensorModCell (χ₁ : (F₁.prod F₁).comp S'.tensor ⟶ S.tensor.comp F₁)
    (χ₂ : (F₂.prod F₂).comp S'.tensor ⟶ S.tensor.comp F₂)
    (θ : Pseudofunctor.StrongTrans F₁ F₂) (A B : M) :=
  S'.tensorHom (θ.app A) (θ.app B) ≫ χ₂.app (A, B) ≅
    χ₁.app (A, B) ≫ θ.app (S.tensorObj A B)

/-- A unit modification cell of a transformation `θ`: an invertible 2-cell from `ι₁, θ` to
`ι₂`. -/
abbrev UnitModCell (ι₁ : U'.unit ⟶ F₁.obj U.unit) (ι₂ : U'.unit ⟶ F₂.obj U.unit)
    (θ : Pseudofunctor.StrongTrans F₁ F₂) :=
  ι₁ ≫ θ.app U.unit ≅ ι₂

variable {χ₁ : (F₁.prod F₁).comp S'.tensor ⟶ S.tensor.comp F₁}
  {χ₂ : (F₂.prod F₂).comp S'.tensor ⟶ S.tensor.comp F₂}
  {ι₁ : U'.unit ⟶ F₁.obj U.unit} {ι₂ : U'.unit ⟶ F₂.obj U.unit}
  (θ : Pseudofunctor.StrongTrans F₁ F₂)

/-- A family of tensor modification cells is a modification if it is natural in the two
objects. -/
abbrev TensorModNatural (q : ∀ A B, TensorModCell χ₁ χ₂ θ A B) : Prop :=
  ∀ {A B A' B' : M} (f : A ⟶ A') (g : B ⟶ B'),
    S'.tensorHom (F₁.map f) (F₁.map g) ◁ (q A' B').hom ≫
        (pasteNat (tensorComparisonNat χ₁ f g) (θ.naturality (S.tensorHom f g))).hom =
      (pasteNat (S'.tensorNat (θ.naturality f) (θ.naturality g))
          (tensorComparisonNat χ₂ f g)).hom ≫
        (q A B).hom ▷ F₂.map (S.tensorHom f g)

/-- The tensor modification with the tensor of `θ` split into `(θ_A ⊗ 1), (1 ⊗ θ_B)` by the
tensorator and the unitors. -/
def splitTensorMod (q : ∀ A B, TensorModCell χ₁ χ₂ θ A B) (A B : M) :
    S'.tensorHom (θ.app A) (𝟙 (F₁.obj B)) ≫ S'.tensorHom (𝟙 (F₂.obj A)) (θ.app B) ≫
        χ₂.app (A, B) ≅
      χ₁.app (A, B) ≫ θ.app (S.tensorObj A B) :=
  (α_ _ _ _).symm ≪≫
    whiskerRightIso (tensorator S'.tensor (θ.app A) (𝟙 (F₂.obj A)) (𝟙 (F₁.obj B)) (θ.app B) ≪≫
      S'.tensorHomIso (ρ_ (θ.app A)) (λ_ (θ.app B))) (χ₂.app (A, B)) ≪≫
    q A B

/-- The side of (MBTA1) through the associativity cell of the source homomorphism. -/
def mbta1a (q : ∀ A B, TensorModCell χ₁ χ₂ θ A B)
    (ω₁ : ∀ A B C, AssocCell χ₁ A B C) (A B C : M) :
    S'.tensorHom (S'.tensorHom (θ.app A) (𝟙 (F₁.obj B))) (𝟙 (F₁.obj C)) ≫
        S'.tensorHom (S'.tensorHom (𝟙 (F₂.obj A)) (θ.app B)) (𝟙 (F₁.obj C)) ≫
        S'.assocApp (F₂.obj A) (F₂.obj B) (F₁.obj C) ≫
        S'.tensorHom (𝟙 (F₂.obj A)) (S'.tensorHom (𝟙 (F₂.obj B)) (θ.app C)) ≫
        S'.assocInvApp (F₂.obj A) (F₂.obj B) (F₂.obj C) ≫
        S'.tensorHom (χ₂.app (A, B)) (𝟙 (F₂.obj C)) ≫
        χ₂.app (S.tensorObj A B, C) ≫ F₂.map (S.assocApp A B C) ≅
      S'.assocApp (F₁.obj A) (F₁.obj B) (F₁.obj C) ≫
        S'.tensorHom (𝟙 (F₁.obj A)) (χ₁.app (B, C)) ≫
        χ₁.app (A, S.tensorObj B C) ≫ θ.app (S.tensorObj A (S.tensorObj B C)) :=
  whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm)) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (whiskerRightIso ((S'.assocNat (𝟙 (F₂.obj A)) (𝟙 (F₂.obj B))
      (θ.app C)).symm) _)) ≪≫ whiskerLeftIso _ (whiskerLeftIso _ (α_ _ _ _)) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm))) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerRightIso ((S'.assocUnitIso (F₂.obj
      A) (F₂.obj B) (F₂.obj C)).symm) _))) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (λ_ _))) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm)) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (whiskerRightIso (S'.tensorNat (whiskerRightIso
      (S'.tensorIdIso (F₂.obj A) (F₂.obj B)) (χ₂.app (A, B)) ≪≫ λ_ (χ₂.app (A, B)) ≪≫
      (ρ_ (χ₂.app (A, B))).symm) (idNat (θ.app C))) _)) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (α_ _ _ _)) ≪≫ whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫
    (α_ _ _ _).symm ≪≫
    whiskerRightIso (S'.tensorIso3 (splitTensorMod θ q A B) (whiskerLeftIso (𝟙 (F₁.obj C)) (λ_ (𝟙
      (F₁.obj C))))) _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm)) ≪≫
    whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫
    whiskerLeftIso _ (whiskerRightIso (splitTensorMod θ q (S.tensorObj A B) C) _) ≪≫
    whiskerLeftIso _ (α_ _ _ _) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ ((θ.naturality (S.assocApp A B C)).symm)) ≪≫
    whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (ω₁ A B C) _ ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _)

/-- The side of (MBTA1) through the associativity cell of the target homomorphism. -/
def mbta1b (q : ∀ A B, TensorModCell χ₁ χ₂ θ A B)
    (ω₂ : ∀ A B C, AssocCell χ₂ A B C) (A B C : M) :
    S'.tensorHom (S'.tensorHom (θ.app A) (𝟙 (F₁.obj B))) (𝟙 (F₁.obj C)) ≫
        S'.tensorHom (S'.tensorHom (𝟙 (F₂.obj A)) (θ.app B)) (𝟙 (F₁.obj C)) ≫
        S'.assocApp (F₂.obj A) (F₂.obj B) (F₁.obj C) ≫
        S'.tensorHom (𝟙 (F₂.obj A)) (S'.tensorHom (𝟙 (F₂.obj B)) (θ.app C)) ≫
        S'.assocInvApp (F₂.obj A) (F₂.obj B) (F₂.obj C) ≫
        S'.tensorHom (χ₂.app (A, B)) (𝟙 (F₂.obj C)) ≫
        χ₂.app (S.tensorObj A B, C) ≫ F₂.map (S.assocApp A B C) ≅
      S'.assocApp (F₁.obj A) (F₁.obj B) (F₁.obj C) ≫
        S'.tensorHom (𝟙 (F₁.obj A)) (χ₁.app (B, C)) ≫
        χ₁.app (A, S.tensorObj B C) ≫ θ.app (S.tensorObj A (S.tensorObj B C)) :=
  whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (ω₂ A
      B C))))) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm)))) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerRightIso
      (S'.assocCounitIso (F₂.obj A) (F₂.obj B) (F₂.obj C)) _)))) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (λ_ _)))) ≪≫
    whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫
    whiskerLeftIso _ (whiskerRightIso (S'.assocNat (𝟙 (F₂.obj A)) (θ.app B) (𝟙 (F₁.obj C))) _) ≪≫
    whiskerLeftIso _ (α_ _ _ _) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm))) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm)) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (whiskerRightIso (S'.tensorIso3 (whiskerLeftIso (𝟙 (F₂.obj
      A)) (λ_ (𝟙 (F₂.obj A)))) (splitTensorMod θ q B C)) _)) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (α_ _ _ _)) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (S'.assocNat (θ.app A) (𝟙 (F₁.obj B)) (𝟙 (F₁.obj C))) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫
    whiskerLeftIso _ (whiskerRightIso (S'.tensorNat (idNat (θ.app A)) (whiskerRightIso
      (S'.tensorIdIso (F₁.obj B) (F₁.obj C)) (χ₁.app (B, C)) ≪≫ λ_ (χ₁.app (B, C)) ≪≫
      (ρ_ (χ₁.app (B, C))).symm)) _) ≪≫ whiskerLeftIso _ (α_ _ _ _) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (splitTensorMod θ q A (S.tensorObj B C)))

/-- The axiom (MBTA1) of a monoidal transformation, for a transformation `θ` with cells `Π`
between comparisons with associativity cells `ω₁`, `ω₂`: at all objects `A`, `B`, `C` the
pasting of `Π` and `ω₁` is equal to the pasting of `Π` and `ω₂`.

See more: schommer-pries-thesis-2d-extended-tqft p.121
See more: schommer-pries-thesis-2d-extended-tqft p.120
See more: schommer-pries-thesis-2d-extended-tqft p.121
Convention: this is one of the three axioms of the definition, stated for the constraint cells by themselves; composition is written in diagrammatic order. -/
def MBTA1 (q : ∀ A B, TensorModCell χ₁ χ₂ θ A B) (ω₁ : ∀ A B C, AssocCell χ₁ A B C)
    (ω₂ : ∀ A B C, AssocCell χ₂ A B C) : Prop :=
  ∀ A B C : M, (mbta1a θ q ω₁ A B C).hom = (mbta1b θ q ω₂ A B C).hom

/-- The side of (MBTA2) through the left unit cell of the source homomorphism. -/
def mbta2a (q : ∀ A B, TensorModCell χ₁ χ₂ θ A B)
    (γ₁ : ∀ A, LeftUnitCell χ₁ ι₁ A) (A : M) :
    S'.tensorHom ι₁ (𝟙 (F₁.obj A)) ≫ S'.tensorHom (θ.app U.unit) (𝟙 (F₁.obj A)) ≫
        S'.tensorHom (𝟙 (F₂.obj U.unit)) (θ.app A) ≫ χ₂.app (U.unit, A) ≫
        F₂.map (U.lApp A) ≅
      S'.tensorHom (𝟙 U'.unit) (θ.app A) ≫ U'.lApp (F₂.obj A) :=
  whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm)) ≪≫ whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫
    whiskerLeftIso _ (whiskerRightIso (splitTensorMod θ q U.unit A) _) ≪≫
    whiskerLeftIso _ (α_ _ _ _) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ ((θ.naturality (U.lApp A)).symm)) ≪≫
    whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso ((γ₁ A).symm) _ ≪≫
    (U'.lNat (θ.app A)).symm

/-- The side of (MBTA2) through the unit modification and the left unit cell of the target
homomorphism. -/
def mbta2b (e : UnitModCell ι₁ ι₂ θ)
    (γ₂ : ∀ A, LeftUnitCell χ₂ ι₂ A) (A : M) :
    S'.tensorHom ι₁ (𝟙 (F₁.obj A)) ≫ S'.tensorHom (θ.app U.unit) (𝟙 (F₁.obj A)) ≫
        S'.tensorHom (𝟙 (F₂.obj U.unit)) (θ.app A) ≫ χ₂.app (U.unit, A) ≫
        F₂.map (U.lApp A) ≅
      S'.tensorHom (𝟙 U'.unit) (θ.app A) ≫ U'.lApp (F₂.obj A) :=
  (α_ _ _ _).symm ≪≫
    whiskerRightIso (tensorator S'.tensor ι₁ (θ.app U.unit) (𝟙 (F₁.obj A)) (𝟙 (F₁.obj A)) ≪≫
      S'.tensorHomIso e (λ_ (𝟙 (F₁.obj A)))) _ ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (S'.tensorNat (idNat ι₂) (idNat (θ.app A)).symm) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ ((γ₂ A).symm)

/-- The axiom (MBTA2) of a monoidal transformation, for a transformation `θ` with cells `Π` and
`M` between comparisons with left unit cells `γ₁`, `γ₂`: at every object `A` the pasting of `Π`
and `γ₁` is equal to the pasting of `M` and `γ₂`.

See more: schommer-pries-thesis-2d-extended-tqft p.121
See more: schommer-pries-thesis-2d-extended-tqft p.120
See more: schommer-pries-thesis-2d-extended-tqft p.121
Convention: the cell `e` is the inverse of the source's `M : ῑ ⇒ θ_I ∘ ι`, as `γ₁`, `γ₂` are of the source's cells (as in the homomorphisms here), so each enters inverted; composition is diagrammatic; this is one of the three axioms, stated for the constraint cells by themselves. -/
def MBTA2 (q : ∀ A B, TensorModCell χ₁ χ₂ θ A B) (e : UnitModCell ι₁ ι₂ θ)
    (γ₁ : ∀ A, LeftUnitCell χ₁ ι₁ A) (γ₂ : ∀ A, LeftUnitCell χ₂ ι₂ A) : Prop :=
  ∀ A : M, (mbta2a θ q γ₁ A).hom = (mbta2b θ e γ₂ A).hom

/-- The side of (MBTA3) through the right unit cell of the source homomorphism, for the unitors
`A ⊗ 1 ⟶ A`. -/
def mbta3a (q : ∀ A B, TensorModCell χ₁ χ₂ θ A B)
    (δ₁ : ∀ A, RightUnitCell χ₁ ι₁ A) (A : M) :
    S'.tensorHom (θ.app A) (𝟙 U'.unit) ≫ S'.tensorHom (𝟙 (F₂.obj A)) ι₁ ≫
        S'.tensorHom (𝟙 (F₂.obj A)) (θ.app U.unit) ≫ χ₂.app (A, U.unit) ≫
        F₂.map (U.rApp A) ≅
      S'.tensorHom (θ.app A) (𝟙 U'.unit) ≫ U'.rApp (F₂.obj A) :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (S'.tensorNat (idNat (θ.app A)) (idNat ι₁).symm) _ ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm)) ≪≫
    whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫
    whiskerLeftIso _ (whiskerRightIso (splitTensorMod θ q A U.unit) _) ≪≫
    whiskerLeftIso _ (α_ _ _ _) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ ((θ.naturality (U.rApp A)).symm)) ≪≫
    whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (δ₁ A) _ ≪≫
    (U'.rNat (θ.app A)).symm

/-- The side of (MBTA3) through the unit modification and the right unit cell of the target
homomorphism, for the unitors `A ⊗ 1 ⟶ A`. -/
def mbta3b (e : UnitModCell ι₁ ι₂ θ)
    (δ₂ : ∀ A, RightUnitCell χ₂ ι₂ A) (A : M) :
    S'.tensorHom (θ.app A) (𝟙 U'.unit) ≫ S'.tensorHom (𝟙 (F₂.obj A)) ι₁ ≫
        S'.tensorHom (𝟙 (F₂.obj A)) (θ.app U.unit) ≫ χ₂.app (A, U.unit) ≫
        F₂.map (U.rApp A) ≅
      S'.tensorHom (θ.app A) (𝟙 U'.unit) ≫ U'.rApp (F₂.obj A) :=
  whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫
    whiskerLeftIso _ (whiskerRightIso (tensorator S'.tensor (𝟙 (F₂.obj A)) (𝟙 (F₂.obj A)) ι₁
      (θ.app U.unit) ≪≫ S'.tensorHomIso (λ_ (𝟙 (F₂.obj A))) e) _) ≪≫
    whiskerLeftIso _ (δ₂ A)

/-- The axiom (MBTA3) of a monoidal transformation, for a transformation `θ` with cells `Π` and
`M` between comparisons with right unit cells `δ₁`, `δ₂`: at every object `A` the pasting of `Π`
and `δ₁` is equal to the pasting of `M` and `δ₂`.

See more: schommer-pries-thesis-2d-extended-tqft p.122
See more: schommer-pries-thesis-2d-extended-tqft p.120
See more: schommer-pries-thesis-2d-extended-tqft p.121
Convention: the cell `e` is the inverse of the source's `M : ῑ ⇒ θ_I ∘ ι`; this is one of the three axioms of the definition, stated for the constraint cells by themselves, in the transposed form for right unitors `a ⊗ 1 → a`. -/
def MBTA3 (q : ∀ A B, TensorModCell χ₁ χ₂ θ A B) (e : UnitModCell ι₁ ι₂ θ)
    (δ₁ : ∀ A, RightUnitCell χ₁ ι₁ A) (δ₂ : ∀ A, RightUnitCell χ₂ ι₂ A) : Prop :=
  ∀ A : M, (mbta3a θ q δ₁ A).hom = (mbta3b θ e δ₂ A).hom

variable {π : Pentagonator S} {π' : Pentagonator S'}
  {hπ : π.Associahedron} {hπ' : π'.Associahedron} {ν : TwoUnitors U} {ν' : TwoUnitors U'}
  {Br : BraidedMonoidalBicategory S π hπ U ν}
  {Br' : BraidedMonoidalBicategory S' π' hπ' U' ν'}

/-- The axiom (BTA1): the pasting of `u₂`, `Π` and the naturality of `θ` at the braiding equals
that of the naturality of the braiding of the target at `(θ, θ)`, `Π` and `u₁`. -/
abbrev BraidingCompatible (q : ∀ A B, TensorModCell χ₁ χ₂ θ A B)
    (u₁ : ∀ A B, BraidingCell χ₁ Br Br' A B) (u₂ : ∀ A B, BraidingCell χ₂ Br Br' A B) : Prop :=
  ∀ A B : M, S'.tensorHom (θ.app A) (θ.app B) ◁ (u₂ A B).hom ≫ (α_ _ _ _).inv ≫
      (q A B).hom ▷ F₂.map (Br.braiding.bApp A B) ≫ (α_ _ _ _).hom ≫
      χ₁.app (A, B) ◁ (θ.naturality (Br.braiding.bApp A B)).inv =
    (α_ _ _ _).inv ≫ (Br'.braiding.bNat (θ.app A) (θ.app B)).hom ▷ χ₂.app (B, A) ≫
      (α_ _ _ _).hom ≫ Br'.braiding.bApp (F₁.obj A) (F₁.obj B) ◁ (q B A).hom ≫
      (α_ _ _ _).inv ≫ (u₁ A B).hom ▷ θ.app (S.tensorObj B A) ≫ (α_ _ _ _).hom

end CategoryTheory.Bicategory.TensorComparison

namespace CategoryTheory.Bicategory

open TensorComparison

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {MB : MonoidalBicategory M} {MB' : MonoidalBicategory M'}

/-- A *monoidal transformation* `θ : H₁ → H₂` between monoidal homomorphisms: a transformation
`θ` of the underlying homomorphisms, an invertible modification `Π` with components comparing
`θ_a ⊗′ θ_b` followed by `χ₂` with `χ₁` followed by `θ_{a ⊗ b}`, and an invertible 2-cell `M`
comparing `ι₁` followed by `θ_1` with `ι₂`. They satisfy (MBTA1), compatibility with the
associativity cells `ω` of `H₁`, `H₂`, and (MBTA2), (MBTA3), compatibility with their left and
right unit cells.

See more: schommer-pries-thesis-2d-extended-tqft p.120
See more: schommer-pries-thesis-2d-extended-tqft p.121
See more: schommer-pries-thesis-2d-extended-tqft p.120
Convention: `M` runs from `ι₁, θ_1` to `ι₂`, the inverse of the source's invertible `M : ῑ ⇒ θ_I ∘ ι`; composition is written in diagrammatic order; (MBTA3) is stated in the transposed form for right unitors `a ⊗ 1 → a`, which is equivalent to the printed one. -/
structure MonoidalTransformation (H₁ H₂ : MonoidalHomomorphism MB MB') extends
    Pseudofunctor.StrongTrans H₁.toPseudofunctor H₂.toPseudofunctor where
  /-- The component `Π_{A,B}`. -/
  tensorMod (A B : M) : TensorModCell H₁.χ.hom H₂.χ.hom toStrongTrans A B
  /-- `Π` is a modification. -/
  tensorMod_naturality : TensorModNatural toStrongTrans tensorMod
  /-- The unit cell `M`. -/
  unitMod : UnitModCell H₁.ι.hom H₂.ι.hom toStrongTrans
  /-- The axiom (MBTA1). -/
  mbta1 : TensorComparison.MBTA1 toStrongTrans tensorMod H₁.ω H₂.ω
  /-- The axiom (MBTA2). -/
  mbta2 : TensorComparison.MBTA2 toStrongTrans tensorMod unitMod H₁.γ H₂.γ
  /-- The axiom (MBTA3). -/
  mbta3 : TensorComparison.MBTA3 toStrongTrans tensorMod unitMod H₁.δ H₂.δ

/-- A *braided monoidal transformation* between braided monoidal homomorphisms: a monoidal
transformation `(θ, Π, M)`, with its axioms (MBTA1)–(MBTA3), satisfying also the axiom (BTA1),
compatibility with the braiding cells `u` of the two homomorphisms.

See more: schommer-pries-thesis-2d-extended-tqft p.120
See more: schommer-pries-thesis-2d-extended-tqft p.120
See more: schommer-pries-thesis-2d-extended-tqft p.121
See more: schommer-pries-thesis-2d-extended-tqft p.122
Convention: the same definition serves for sylleptic and symmetric monoidal homomorphisms, as no axiom involves a syllepsis. -/
structure BraidedMonoidalTransformation
    {Br : BraidedMonoidalBicategory MB.toTensorAssociator MB.pentagonator MB.associahedron
      MB.tensorUnit MB.twoUnitors}
    {Br' : BraidedMonoidalBicategory MB'.toTensorAssociator MB'.pentagonator MB'.associahedron
      MB'.tensorUnit MB'.twoUnitors}
    (H₁ H₂ : BraidedMonoidalHomomorphism Br Br') extends
    MonoidalTransformation H₁.toMonoidalHomomorphism H₂.toMonoidalHomomorphism where
  /-- The axiom (BTA1). -/
  bta1 : BraidingCompatible toStrongTrans tensorMod H₁.u H₂.u

end CategoryTheory.Bicategory
