import Canon.CategoryTheory.Bicategory.Monoidal.Basic

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

open TensorAssociator TensorUnit in
/-- Axiom (SM2.i) (Fig. C.3), objects `A, I, C, D`: `1 ⊗ λ_{C,D}`, then `π_{A,I,C,D}`, then
`μ⁻¹_{A,CD}` equals the square `a_{1,l,1}`⁻¹, then `μ⁻¹_{A,C} ⊗ 1`, then the square `a_{r,1,1}`;
`leftApp` and `middleApp` are the inverse components `λ⁻¹`, `μ⁻¹`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Definition C.1.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, §Notation and terminology.
Catalogue: qt-def-monoidal-bicategory. -/
def TwoUnitors.UnitPrism₂ {S : TensorAssociator B} {U : TensorUnit S} (ν : TwoUnitors U)
    (π : Pentagonator S) : Prop :=
  ∀ A C D : B,
    (S.tensorHom (S.assocApp A U.unit C) (𝟙 D) ≫ S.assocApp A (S.tensorObj U.unit C) D) ◁
        (tensorator S.tensor (𝟙 A) (𝟙 A) (S.assocApp U.unit C D) (U.lApp (S.tensorObj C D)) ≪≫
          S.tensorHomIso (λ_ (𝟙 A)) (ν.leftApp C D)).inv ⊗≫
      (π.app A U.unit C D).hom ▷ S.tensorHom (𝟙 A) (U.lApp (S.tensorObj C D)) ⊗≫
      S.assocApp (S.tensorObj A U.unit) C D ◁ (ν.middleApp A (S.tensorObj C D)).hom =
    𝟙 _ ⊗≫ S.tensorHom (S.assocApp A U.unit C) (𝟙 D) ◁ (S.assocNat (𝟙 A) (U.lApp C) (𝟙 D)).inv ⊗≫
      (tensorator S.tensor (S.assocApp A U.unit C) (S.tensorHom (𝟙 A) (U.lApp C)) (𝟙 D) (𝟙 D) ≪≫
          S.tensorHomIso (ν.middleApp A C) (λ_ (𝟙 D))).hom ▷ S.assocApp A C D ⊗≫
      (S.assocNat (U.rApp A) (𝟙 C) (𝟙 D)).hom ⊗≫
      S.assocApp (S.tensorObj A U.unit) C D ◁
        (S.tensorHomIso (Iso.refl (U.rApp A)) (S.tensorIdIso C D)).hom ⊗≫ 𝟙 _

open TensorAssociator TensorUnit in
/-- Axiom (SM2.ii) (Fig. C.4), objects `A, B, I, D`: `1 ⊗ μ_{B,D}`, then `π_{A,B,I,D}` equals the
square `a_{1,r,1}`⁻¹, then `ρ⁻¹_{A,B} ⊗ 1`, then `μ_{AB,D}`, then the square `a_{1,1,l}`;
`middleApp` and `rightApp` are the inverse components `μ⁻¹`, `ρ⁻¹`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Definition C.1.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, §Notation and terminology.
Catalogue: qt-def-monoidal-bicategory. -/
def TwoUnitors.UnitPrism₃ {S : TensorAssociator B} {U : TensorUnit S} (ν : TwoUnitors U)
    (π : Pentagonator S) : Prop :=
  ∀ A A' D : B,
    (S.tensorHom (S.assocApp A A' U.unit) (𝟙 D) ≫ S.assocApp A (S.tensorObj A' U.unit) D) ◁
        (tensorator S.tensor (𝟙 A) (𝟙 A) (S.assocApp A' U.unit D)
            (S.tensorHom (𝟙 A') (U.lApp D)) ≪≫
          S.tensorHomIso (λ_ (𝟙 A)) (ν.middleApp A' D)).inv ⊗≫
      (π.app A A' U.unit D).hom ▷ S.tensorHom (𝟙 A) (S.tensorHom (𝟙 A') (U.lApp D)) =
    𝟙 _ ⊗≫ S.tensorHom (S.assocApp A A' U.unit) (𝟙 D) ◁ (S.assocNat (𝟙 A) (U.rApp A') (𝟙 D)).inv ⊗≫
      (tensorator S.tensor (S.assocApp A A' U.unit) (S.tensorHom (𝟙 A) (U.rApp A')) (𝟙 D) (𝟙 D) ≪≫
          S.tensorHomIso (ν.rightApp A A') (λ_ (𝟙 D))).hom ▷ S.assocApp A A' D ⊗≫
      (ν.middleApp (S.tensorObj A A') D).inv ▷ S.assocApp A A' D ⊗≫
      S.assocApp (S.tensorObj A A') U.unit D ◁
        ((S.tensorHomIso (S.tensorIdIso A A').symm (Iso.refl (U.lApp D))).hom ▷ S.assocApp A A' D ≫
          (S.assocNat (𝟙 A) (𝟙 A') (U.lApp D)).hom) ⊗≫ 𝟙 _

variable (B) in
/-- A *monoidal bicategory* structure on `B` (Def. C.1): tensor homomorphism and associator, a
pentagonator satisfying the associahedron axiom (SM1), a unit with unitors, 2-unitors `λ, μ, ρ`,
and the unit axioms (SM2.i), (SM2.ii). Notation (Schommer-Pries, Def. C.1): `⊗` is
`tensorObj`/`tensorHom`, `I` is `tensorUnit.unit`, `a` is `assocApp`.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, §Notation and terminology.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Definition C.1.
Convention: the laws on units are Gurski's two tricategory axioms, which are (SM2.i) and (SM2.ii); the prisms (SM2.iii) and (SM2.iv) follow from these and (SM1), as Schommer-Pries notes below his Definition C.1, so they are no fields.
Catalogue: qt-def-monoidal-bicategory. -/
structure MonoidalBicategory extends TensorAssociator B where
  /-- The pentagonator `π`. -/
  pentagonator : Pentagonator toTensorAssociator
  associahedron : pentagonator.Associahedron
  /-- The unit `I` with the unitors `l`, `r`. -/
  tensorUnit : TensorUnit toTensorAssociator
  /-- The 2-unitors `λ`, `μ`, `ρ`: with the directions of the cells drawn on printed p. 275. -/
  twoUnitors : TwoUnitors tensorUnit
  unitPrism₂ : twoUnitors.UnitPrism₂ pentagonator
  unitPrism₃ : twoUnitors.UnitPrism₃ pentagonator

end CategoryTheory.Bicategory
