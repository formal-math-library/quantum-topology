/-
Braided and sylleptic monoidal homomorphisms.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.MonoidalHomomorphism

/-!
# Braided and sylleptic monoidal homomorphisms

A braided monoidal homomorphism is a monoidal homomorphism with an invertible modification `u`
comparing the braidings, subject to McCrudden's axioms (BHA1) and (BHA2). A sylleptic monoidal
homomorphism satisfies in addition the axiom (SHA1), which compares the syllepses.

## Main definitions

* `CategoryTheory.Bicategory.BraidedMonoidalHomomorphism Br Br'`: a braided monoidal
  homomorphism.
* `CategoryTheory.Bicategory.SyllepticMonoidalBicategory.Homomorphism Sy Sy'`: a sylleptic
  monoidal homomorphism.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory.TensorComparison

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {S : TensorAssociator M} {S' : TensorAssociator M'} {F : M ⥤ᵖ M'}
  (χ : (F.prod F).comp S'.tensor ⟶ S.tensor.comp F)

/-- The mate of an associativity cell under the adjoint equivalences `a′ ⊣ a′•` and
`F a ⊣ F a•`: an invertible 2-cell from `1 ⊗ χ, χ, F a•` to `a′•, χ ⊗ 1, χ`. -/
def ωStar (ω : ∀ A B C, AssocCell χ A B C) (A B C : M) :
    S'.tensorHom (𝟙 (F.obj A)) (χ.app (B, C)) ≫ χ.app (A, S.tensorObj B C) ≫
        F.map (S.assocInvApp A B C) ≅
      S'.assocInvApp (F.obj A) (F.obj B) (F.obj C) ≫
        S'.tensorHom (χ.app (A, B)) (𝟙 (F.obj C)) ≫ χ.app (S.tensorObj A B, C) :=
  (λ_ _).symm ≪≫ whiskerRightIso (S'.assocCounitIso (F.obj A) (F.obj B) (F.obj C)).symm _ ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm)) ≪≫
    whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫
    whiskerLeftIso _ (whiskerRightIso ((ω A B C).symm) _) ≪≫ whiskerLeftIso _ (α_ _ _ _) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (α_ _ _ _)) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((F.mapComp _ _).symm ≪≫ F.map₂Iso
      (S.assocUnitIso A B C).symm ≪≫ F.mapId _))) ≪≫ whiskerLeftIso _ (whiskerLeftIso _ (ρ_ _))

variable {π : Pentagonator S} {π' : Pentagonator S'}
  {hπ : π.Associahedron} {hπ' : π'.Associahedron} {U : TensorUnit S} {U' : TensorUnit S'}
  {ν : TwoUnitors U} {ν' : TwoUnitors U'}

/-- A braiding cell at two objects: an invertible 2-cell from `b′, χ` to `χ, F b`. -/
abbrev BraidingCell (Br : BraidedMonoidalBicategory S π hπ U ν)
    (Br' : BraidedMonoidalBicategory S' π' hπ' U' ν') (A B : M) :=
  Br'.braiding.bApp (F.obj A) (F.obj B) ≫ χ.app (B, A) ≅
    χ.app (A, B) ≫ F.map (Br.braiding.bApp A B)

variable {Br : BraidedMonoidalBicategory S π hπ U ν}
  {Br' : BraidedMonoidalBicategory S' π' hπ' U' ν'}

/-- A family of braiding cells is a modification if it is natural in the two objects. -/
abbrev BraidingCellNatural (u : ∀ A B, BraidingCell χ Br Br' A B) : Prop :=
  ∀ {A B A' B' : M} (f : A ⟶ A') (g : B ⟶ B'),
    S'.tensorHom (F.map f) (F.map g) ◁ (u A' B').hom ≫ (pasteNat (tensorComparisonNat χ f g)
        (F.mapSquare (Br.braiding.bNat f g))).hom =
      (pasteNat (Br'.braiding.bNat (F.map f) (F.map g)) (tensorComparisonNat χ g f)).hom ≫
        (u A B).hom ▷ F.map (S.tensorHom g f)

/-- The side of (BHA1) through `F` of the hexagonator `R` of the source, two cells `ω` and the
cell `u` at `(A, B ⊗ C)`. -/
def bha1a (ω : ∀ A B C, AssocCell χ A B C)
    (u : ∀ A B, BraidingCell χ Br Br' A B) (A B C : M) :
    S'.tensorHom (χ.app (A, B)) (𝟙 (F.obj C)) ≫ χ.app (S.tensorObj A B, C) ≫
        F.map (S.tensorHom (Br.braiding.bApp A B) (𝟙 C)) ≫ F.map (S.assocApp B A C) ≫
        F.map (S.tensorHom (𝟙 B) (Br.braiding.bApp A C)) ≅
      S'.assocApp (F.obj A) (F.obj B) (F.obj C) ≫
        Br'.braiding.bApp (F.obj A) (S'.tensorObj (F.obj B) (F.obj C)) ≫
        S'.assocApp (F.obj B) (F.obj C) (F.obj A) ≫
        S'.tensorHom (𝟙 (F.obj B)) (χ.app (C, A)) ≫ χ.app (B, S.tensorObj C A) :=
  whiskerLeftIso _ (whiskerLeftIso _ ((F.mapComp₃ _ _ _).symm ≪≫ F.map₂Iso (Br.hexagonators.hexR A
      B C).symm ≪≫ F.mapComp₃ _ _ _)) ≪≫ whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (ω A B C) _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm)) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (whiskerRightIso ((u A (S.tensorObj B C)).symm) _)) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (α_ _ _ _)) ≪≫ whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫
    whiskerLeftIso _ (whiskerRightIso (Br'.braiding.bNat (𝟙 (F.obj A)) (χ.app (B, C))) _) ≪≫
    whiskerLeftIso _ (α_ _ _ _) ≪≫ whiskerLeftIso _ (whiskerLeftIso _ (ω B C A))

/-- The side of (BHA1) through the hexagonator `R` of the target, the cells `u` at `(A, B)` and
`(A, C)` tensored with identities, and one cell `ω`. -/
def bha1b (ω : ∀ A B C, AssocCell χ A B C)
    (u : ∀ A B, BraidingCell χ Br Br' A B) (A B C : M) :
    S'.tensorHom (χ.app (A, B)) (𝟙 (F.obj C)) ≫ χ.app (S.tensorObj A B, C) ≫
        F.map (S.tensorHom (Br.braiding.bApp A B) (𝟙 C)) ≫ F.map (S.assocApp B A C) ≫
        F.map (S.tensorHom (𝟙 B) (Br.braiding.bApp A C)) ≅
      S'.assocApp (F.obj A) (F.obj B) (F.obj C) ≫
        Br'.braiding.bApp (F.obj A) (S'.tensorObj (F.obj B) (F.obj C)) ≫
        S'.assocApp (F.obj B) (F.obj C) (F.obj A) ≫
        S'.tensorHom (𝟙 (F.obj B)) (χ.app (C, A)) ≫ χ.app (B, S.tensorObj C A) :=
  whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫
    whiskerLeftIso _ (whiskerRightIso ((whiskerRightIso (S'.tensorHomIso (Iso.refl (F.map
      (Br.braiding.bApp A B))) (F.mapId C).symm) (χ.app (S.tensorObj B A, C)) ≪≫
      tensorComparisonNat χ (Br.braiding.bApp A B) (𝟙 C)).symm) _) ≪≫
    whiskerLeftIso _ (α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (S'.tensorNat (u A B).symm (Iso.refl (𝟙 (F.obj C) ≫ 𝟙 (F.obj C)))) _ ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm)) ≪≫
    whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫ whiskerLeftIso _ (whiskerRightIso (ω B A C) _) ≪≫
    whiskerLeftIso _ (α_ _ _ _) ≪≫ whiskerLeftIso _ (whiskerLeftIso _ (α_ _ _ _)) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (S'.tensorHomIso
      (F.mapId B).symm (Iso.refl (F.map (Br.braiding.bApp A C)))) (χ.app (B, S.tensorObj C
      A)) ≪≫ tensorComparisonNat χ (𝟙 B) (Br.braiding.bApp A C)).symm))) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm)) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (whiskerRightIso (S'.tensorNat (Iso.refl (𝟙 (F.obj B) ≫ 𝟙
      (F.obj B))) (u A C).symm) _)) ≪≫ whiskerLeftIso _ (whiskerLeftIso _ (α_ _ _ _)) ≪≫
    whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso ((Br'.hexagonators.hexR (F.obj A) (F.obj B) (F.obj C)).symm) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (α_ _ _ _)

/-- The side of (BHA2) through `F` of the hexagonator `S` of the source, two mates of `ω` and
the cell `u` at `(A ⊗ B, C)`. -/
def bha2a (ω : ∀ A B C, AssocCell χ A B C)
    (u : ∀ A B, BraidingCell χ Br Br' A B) (A B C : M) :
    S'.tensorHom (𝟙 (F.obj A)) (χ.app (B, C)) ≫ χ.app (A, S.tensorObj B C) ≫
        F.map (S.tensorHom (𝟙 A) (Br.braiding.bApp B C)) ≫ F.map (S.assocInvApp A C B) ≫
        F.map (S.tensorHom (Br.braiding.bApp A C) (𝟙 B)) ≅
      S'.assocInvApp (F.obj A) (F.obj B) (F.obj C) ≫
        Br'.braiding.bApp (S'.tensorObj (F.obj A) (F.obj B)) (F.obj C) ≫
        S'.assocInvApp (F.obj C) (F.obj A) (F.obj B) ≫
        S'.tensorHom (χ.app (C, A)) (𝟙 (F.obj B)) ≫ χ.app (S.tensorObj C A, B) :=
  whiskerLeftIso _ (whiskerLeftIso _ ((F.mapComp₃ _ _ _).symm ≪≫ F.map₂Iso (Br.hexagonators.hexS A
      B C).symm ≪≫ F.mapComp₃ _ _ _)) ≪≫ whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (ωStar χ ω A B C) _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm)) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (whiskerRightIso ((u (S.tensorObj A B) C).symm) _)) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (α_ _ _ _)) ≪≫ whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫
    whiskerLeftIso _ (whiskerRightIso (Br'.braiding.bNat (χ.app (A, B)) (𝟙 (F.obj C))) _) ≪≫
    whiskerLeftIso _ (α_ _ _ _) ≪≫ whiskerLeftIso _ (whiskerLeftIso _ (ωStar χ ω C A B))

/-- The side of (BHA2) through the hexagonator `S` of the target, the cells `u` at `(B, C)` and
`(A, C)` tensored with identities, and one mate of `ω`. -/
def bha2b (ω : ∀ A B C, AssocCell χ A B C)
    (u : ∀ A B, BraidingCell χ Br Br' A B) (A B C : M) :
    S'.tensorHom (𝟙 (F.obj A)) (χ.app (B, C)) ≫ χ.app (A, S.tensorObj B C) ≫
        F.map (S.tensorHom (𝟙 A) (Br.braiding.bApp B C)) ≫ F.map (S.assocInvApp A C B) ≫
        F.map (S.tensorHom (Br.braiding.bApp A C) (𝟙 B)) ≅
      S'.assocInvApp (F.obj A) (F.obj B) (F.obj C) ≫
        Br'.braiding.bApp (S'.tensorObj (F.obj A) (F.obj B)) (F.obj C) ≫
        S'.assocInvApp (F.obj C) (F.obj A) (F.obj B) ≫
        S'.tensorHom (χ.app (C, A)) (𝟙 (F.obj B)) ≫ χ.app (S.tensorObj C A, B) :=
  whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫
    whiskerLeftIso _ (whiskerRightIso ((whiskerRightIso (S'.tensorHomIso (F.mapId A).symm (Iso.refl
      (F.map (Br.braiding.bApp B C)))) (χ.app (A, S.tensorObj C B)) ≪≫ tensorComparisonNat
      χ (𝟙 A) (Br.braiding.bApp B C)).symm) _) ≪≫ whiskerLeftIso _ (α_ _ _ _) ≪≫
    (α_ _ _ _).symm ≪≫
    whiskerRightIso (S'.tensorNat (Iso.refl (𝟙 (F.obj A) ≫ 𝟙 (F.obj A))) (u B C).symm) _ ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm)) ≪≫
    whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫ whiskerLeftIso _ (whiskerRightIso (ωStar χ ω A C B) _) ≪≫
    whiskerLeftIso _ (α_ _ _ _) ≪≫ whiskerLeftIso _ (whiskerLeftIso _ (α_ _ _ _)) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ ((whiskerRightIso (S'.tensorHomIso
      (Iso.refl (F.map (Br.braiding.bApp A C))) (F.mapId B).symm) (χ.app (S.tensorObj C A,
      B)) ≪≫ tensorComparisonNat χ (Br.braiding.bApp A C) (𝟙 B)).symm))) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _).symm)) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (whiskerRightIso (S'.tensorNat (u A C).symm (Iso.refl (𝟙
      (F.obj B) ≫ 𝟙 (F.obj B)))) _)) ≪≫ whiskerLeftIso _ (whiskerLeftIso _ (α_ _ _ _)) ≪≫
    whiskerLeftIso _ ((α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso ((Br'.hexagonators.hexS (F.obj A) (F.obj B) (F.obj C)).symm) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (α_ _ _ _)

/-- The axiom (SHA1), with the full twists `b, b ≅ 1` of the two syllepses: the pasting of
`u_{B,A}`, `u_{A,B}` and `F` of the full twist of the source is the full twist of the target,
whiskered by `χ`. -/
abbrev SyllepsisCompatible {Sy : SyllepticMonoidalBicategory S π hπ U ν}
    {Sy' : SyllepticMonoidalBicategory S' π' hπ' U' ν'}
    (u : ∀ A B, BraidingCell χ Sy.toBraidedMonoidalBicategory Sy'.toBraidedMonoidalBicategory A B) :
    Prop :=
  ∀ A B : M, (Sy'.syllepsis.fullTwistIso (F.obj A) (F.obj B)).hom ▷ χ.app (A, B) ≫
      (λ_ _).hom = (α_ _ _ _).hom ≫ _ ◁ (u B A).hom ≫ (α_ _ _ _).inv ≫
      (u A B).hom ▷ _ ≫ (α_ _ _ _).hom ≫ χ.app (A, B) ◁ ((F.mapComp _ _).inv ≫
        F.map₂ (Sy.syllepsis.fullTwistIso A B).hom ≫ (F.mapId _).hom) ≫ (ρ_ _).hom

end CategoryTheory.Bicategory.TensorComparison

namespace CategoryTheory.Bicategory

open TensorComparison

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']

/-- A *braided monoidal homomorphism* `H : M → M′` between braided monoidal bicategories: a
monoidal homomorphism `(H, χ, ι, ω, γ, δ)` together with an invertible modification `u` between
the two composites `Ha ⊗′ Hb → H(b ⊗ a)` through the braidings, satisfying the two axioms
(BHA1), (BHA2), which say that `u` and `ω` are compatible with the hexagonators of the two
sides.

See more: schommer-pries-thesis-2d-extended-tqft p.118
See more: schommer-pries-thesis-2d-extended-tqft p.119
See more: schommer-pries-thesis-2d-extended-tqft p.119
Convention: composition is written in diagrammatic order; `u` runs from `b′, χ` to `χ, H b`, and the axioms are taken from McCrudden with each unlabelled cell read off from its boundary. -/
structure BraidedMonoidalHomomorphism {MB : MonoidalBicategory M} {MB' : MonoidalBicategory M'}
    (Br : BraidedMonoidalBicategory MB.toTensorAssociator MB.pentagonator MB.associahedron
      MB.tensorUnit MB.twoUnitors)
    (Br' : BraidedMonoidalBicategory MB'.toTensorAssociator MB'.pentagonator MB'.associahedron
      MB'.tensorUnit MB'.twoUnitors) extends MonoidalHomomorphism MB MB' where
  /-- The braiding cell `u_{A,B}`, from `b′, χ` to `χ, H b`. -/
  u (A B : M) : BraidingCell χ.hom Br Br' A B
  /-- `u` is a modification. -/
  u_naturality : BraidingCellNatural χ.hom u
  /-- The axiom (BHA1). -/
  bha1 : ∀ A B C : M, (TensorComparison.bha1a χ.hom ω u A B C).hom =
    (TensorComparison.bha1b χ.hom ω u A B C).hom
  /-- The axiom (BHA2). -/
  bha2 : ∀ A B C : M, (TensorComparison.bha2a χ.hom ω u A B C).hom =
    (TensorComparison.bha2b χ.hom ω u A B C).hom

/-- A *sylleptic monoidal homomorphism* `H : M → M′` between sylleptic monoidal bicategories:
a braided monoidal homomorphism, with its data `(H, χ, ι, ω, γ, δ, u)` and its axioms (HTA1),
(HTA2), (BHA1), (BHA2), which satisfies also the axiom (SHA1) relating `u` to the two
syllepses. It is what a symmetric monoidal homomorphism is, for bicategories that are only
sylleptic.

See more: schommer-pries-thesis-2d-extended-tqft p.118
See more: schommer-pries-thesis-2d-extended-tqft p.119
Convention: composition is written in diagrammatic order; (SHA1) is stated with the full twists made from the syllepses. -/
structure SyllepticMonoidalBicategory.Homomorphism {MB : MonoidalBicategory M}
    {MB' : MonoidalBicategory M'}
    (Sy : SyllepticMonoidalBicategory MB.toTensorAssociator MB.pentagonator MB.associahedron
      MB.tensorUnit MB.twoUnitors)
    (Sy' : SyllepticMonoidalBicategory MB'.toTensorAssociator MB'.pentagonator
      MB'.associahedron MB'.tensorUnit MB'.twoUnitors) extends
    BraidedMonoidalHomomorphism Sy.toBraidedMonoidalBicategory
      Sy'.toBraidedMonoidalBicategory where
  /-- The axiom (SHA1). -/
  sha1 : SyllepsisCompatible χ.hom u

end CategoryTheory.Bicategory
