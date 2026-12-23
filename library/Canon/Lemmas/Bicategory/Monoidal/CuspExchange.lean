/-
The two cusp composites of an evaluation and a coevaluation, exchanged through the evaluation.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.CuspPath
import Canon.CategoryTheory.Bicategory.Monoidal.Defs.MonoidalBicategory

/-!
# Exchange of the cusps

For `e : L ⊗ R ⟶ I` and `c : I ⟶ R ⊗ L` in a monoidal bicategory in which the two unitors at `I`
are isomorphic, tensoring the right cusp with `L` and then evaluating is isomorphic to tensoring
the left cusp with `R` and then evaluating. So when `e` detects the identity among the endomorphisms
of `R`, a left cusp isomorphism gives a right one.

* `CategoryTheory.Bicategory.MonoidalBicategory.mixedExchange`: the exchange for the composites
  through a coevaluation and two evaluations on different objects.
* `CategoryTheory.Bicategory.MonoidalBicategory.cuspExchange`: the exchange.
* `CategoryTheory.Bicategory.MonoidalBicategory.nonempty_rightCusp_iso`,
  `CategoryTheory.Bicategory.MonoidalBicategory.nonempty_leftCusp_iso`: the consequences.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace CategoryTheory.Bicategory.MonoidalBicategory

open TensorAssociator TensorUnit TwoUnitors

variable {B : Type u} [Bicategory.{w, v} B] (M : MonoidalBicategory B)

/-- The components of an invertible modification. -/
def modIso {C : Type*} [Bicategory C] {F G : C ⥤ᵖ B} {η θ : F ⟶ G} (e : η ≅ θ) (a : C) :
    η.app a ≅ θ.app a where
  hom := e.hom.as.app a
  inv := e.inv.as.app a
  hom_inv_id := congrArg (fun m => m.as.app a) e.hom_inv_id
  inv_hom_id := congrArg (fun m => m.as.app a) e.inv_hom_id

/-- The inverse associator followed by the associator is the identity. -/
def assocInvHomId (X Y Z : B) :
    M.assocInvApp X Y Z ≫ M.assocApp X Y Z ≅ 𝟙 _ :=
  modIso M.associator.counit ((X, Y), Z)

/-- The associator followed by its inverse is the identity. -/
def assocHomInvId (X Y Z : B) :
    M.assocApp X Y Z ≫ M.assocInvApp X Y Z ≅ 𝟙 _ :=
  (modIso M.associator.unit ((X, Y), Z)).symm

/-- The inverse right unitor. -/
abbrev rInv (X : B) : X ⟶ M.tensorObj X M.tensorUnit.unit :=
  M.tensorUnit.rightUnitor.inv.app X

/-- The inverse left unitor. -/
abbrev lInv (X : B) : X ⟶ M.tensorObj M.tensorUnit.unit X :=
  M.tensorUnit.leftUnitor.inv.app X

/-- The inverse right unitor followed by the right unitor is the identity. -/
def rInvHomId (X : B) : M.rInv X ≫ M.tensorUnit.rApp X ≅ 𝟙 X :=
  modIso M.tensorUnit.rightUnitor.counit X

/-- The inverse left unitor followed by the left unitor is the identity. -/
def lInvHomId (X : B) : M.lInv X ≫ M.tensorUnit.lApp X ≅ 𝟙 X :=
  modIso M.tensorUnit.leftUnitor.counit X

/-- The right unitor followed by its inverse is the identity. -/
def rHomInvId (X : B) : M.tensorUnit.rApp X ≫ M.rInv X ≅ 𝟙 _ :=
  (modIso M.tensorUnit.rightUnitor.unit X).symm

variable {X X' X'' Y Y' : B}

/-- Composites of tensors with an identity on the right. -/
def compRightId (f : X ⟶ X') (g : X' ⟶ X'') (Z : B) :
    M.tensorHom f (𝟙 Z) ≫ M.tensorHom g (𝟙 Z) ≅ M.tensorHom (f ≫ g) (𝟙 Z) :=
  tensorator M.tensor f g (𝟙 Z) (𝟙 Z) ≪≫ M.tensorHomIso (Iso.refl _) (λ_ _)

/-- Composites of tensors with an identity on the left. -/
def compLeftId (Z : B) (f : X ⟶ X') (g : X' ⟶ X'') :
    M.tensorHom (𝟙 Z) f ≫ M.tensorHom (𝟙 Z) g ≅ M.tensorHom (𝟙 Z) (f ≫ g) :=
  tensorator M.tensor (𝟙 Z) (𝟙 Z) f g ≪≫ M.tensorHomIso (λ_ _) (Iso.refl _)

/-- `(f ⊗ 1) ≫ (1 ⊗ g) ≅ (1 ⊗ g) ≫ (f ⊗ 1)`. -/
def interchange (f : X ⟶ X') (g : Y ⟶ Y') :
    M.tensorHom f (𝟙 Y) ≫ M.tensorHom (𝟙 X') g ≅ M.tensorHom f g :=
  tensorator M.tensor f (𝟙 X') (𝟙 Y) g ≪≫ M.tensorHomIso (ρ_ _) (λ_ _)

/-- The other order. -/
def interchange' (f : X ⟶ X') (g : Y ⟶ Y') :
    M.tensorHom (𝟙 X) g ≫ M.tensorHom f (𝟙 Y') ≅ M.tensorHom f g :=
  tensorator M.tensor (𝟙 X) f g (𝟙 Y') ≪≫ M.tensorHomIso (λ_ _) (ρ_ _)

section Mixed

variable {L R L' R' : B} (e : M.tensorObj L R ⟶ M.tensorUnit.unit)
  (e' : M.tensorObj L' R' ⟶ M.tensorUnit.unit) (c : M.tensorUnit.unit ⟶ M.tensorObj R' L)

/-- The composite `R ⟶ R'` through `c` and `e`. -/
abbrev rightPath : R ⟶ R' :=
  M.lInv R ≫ M.tensorHom c (𝟙 R) ≫ M.assocApp R' L R ≫ M.tensorHom (𝟙 R') e ≫
    M.tensorUnit.rApp R'

/-- The composite `L' ⟶ L` through `c` and `e'`. -/
abbrev leftPath : L' ⟶ L :=
  M.rInv L' ≫ M.tensorHom (𝟙 L') c ≫ M.assocInvApp L' R' L ≫ M.tensorHom e' (𝟙 L) ≫
    M.tensorUnit.lApp L

/-- The end of the right composite tensored with `L'` and evaluated. -/
def mixedRightTail :
    M.assocApp L' (M.tensorObj R' L) R ≫ M.tensorHom (𝟙 L') (M.assocApp R' L R) ≫
        M.tensorHom (𝟙 L') (M.tensorHom (𝟙 R') e) ≫ M.tensorHom (𝟙 L') (M.tensorUnit.rApp R') ≫
        e' ≅
      M.tensorHom (M.assocInvApp L' R' L) (𝟙 R) ≫ M.assocApp (M.tensorObj L' R') L R ≫
        M.tensorHom e' e ≫ M.tensorUnit.rApp M.tensorUnit.unit :=
  (λ_ _).symm ≪≫
  whiskerRightIso ((M.tensorIdIso _ _).symm ≪≫ M.tensorHomIso (M.assocInvHomId L' R' L).symm
    (Iso.refl _) ≪≫ (M.compRightId _ _ R).symm) _ ≪≫ α_ _ _ _ ≪≫
  whiskerLeftIso _ (
    whiskerLeftIso _ (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (whiskerLeftIso _ (Iso.refl _) ≪≫ M.pentagonator.app L' R' L R) _ ≪≫
      α_ _ _ _ ≪≫ whiskerLeftIso _ (
        -- naturality of the associator and of the right unitor
        (α_ _ _ _).symm ≪≫ whiskerRightIso ((M.assocNat (𝟙 L') (𝟙 R') e).symm ≪≫
          whiskerRightIso (M.tensorHomIso (M.tensorIdIso L' R') (Iso.refl e)) _) _ ≪≫
        α_ _ _ _ ≪≫ whiskerLeftIso _ ((α_ _ _ _).symm ≪≫
          whiskerRightIso (M.twoUnitors.rightApp L' R') e' ≪≫ (M.tensorUnit.rNat e').symm) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso (M.interchange' e' e) _))

/-- The end of the left composite tensored with `R` and evaluated. -/
def mixedLeftTail :
    M.tensorHom (M.tensorHom e' (𝟙 L)) (𝟙 R) ≫ M.tensorHom (M.tensorUnit.lApp L) (𝟙 R) ≫ e ≅
      M.assocApp (M.tensorObj L' R') L R ≫ M.tensorHom e' e ≫
        M.tensorUnit.lApp M.tensorUnit.unit :=
  whiskerLeftIso _ (whiskerRightIso (M.twoUnitors.leftApp L R).symm e ≪≫ α_ _ _ _) ≪≫
  (α_ _ _ _).symm ≪≫
  whiskerRightIso (M.assocNat e' (𝟙 L) (𝟙 R) ≪≫ whiskerLeftIso _
    (M.tensorHomIso (Iso.refl e') (M.tensorIdIso L R))) _ ≪≫ α_ _ _ _ ≪≫
  whiskerLeftIso _ (whiskerLeftIso _ (M.tensorUnit.lNat e).symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (M.interchange e' e) _)

/-- Both sides of the exchange begin with the same 1-morphism. -/
def mixedHead :
    M.tensorHom (𝟙 L') (M.lInv R) ≫ M.tensorHom (𝟙 L') (M.tensorHom c (𝟙 R)) ≅
      (M.tensorHom (M.rInv L') (𝟙 R) ≫ M.tensorHom (M.tensorHom (𝟙 L') c) (𝟙 R)) ≫
        M.assocApp L' (M.tensorObj R' L) R :=
  whiskerRightIso
    ((λ_ _).symm ≪≫
      whiskerRightIso ((M.tensorIdIso _ _).symm ≪≫ M.tensorHomIso (M.rInvHomId L').symm
        (Iso.refl _) ≪≫ (M.compRightId _ _ R).symm ≪≫
        whiskerLeftIso _ (M.twoUnitors.middleApp L' R).symm) _ ≪≫
      α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _ ≪≫ whiskerLeftIso _
        (M.compLeftId L' _ _ ≪≫ M.tensorHomIso (Iso.refl _)
          (modIso M.tensorUnit.leftUnitor.unit R).symm ≪≫ M.tensorIdIso _ _) ≪≫ ρ_ _)) _ ≪≫
  α_ _ _ _ ≪≫ whiskerLeftIso _ (M.assocNat (𝟙 L') c (𝟙 R)).symm ≪≫ (α_ _ _ _).symm

/-- **The exchange of mixed cusps.** -/
def mixedExchange
    (h : M.tensorUnit.lApp M.tensorUnit.unit ≅ M.tensorUnit.rApp M.tensorUnit.unit) :
    M.tensorHom (𝟙 L') (M.rightPath e c) ≫ e' ≅ M.tensorHom (M.leftPath e' c) (𝟙 R) ≫ e :=
  whiskerRightIso ((M.compLeftId L' _ _).symm ≪≫ whiskerLeftIso _ ((M.compLeftId L' _ _).symm ≪≫
    whiskerLeftIso _ ((M.compLeftId L' _ _).symm ≪≫ whiskerLeftIso _
      (M.compLeftId L' _ _).symm))) e' ≪≫
  α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _ ≪≫
    whiskerLeftIso _ (α_ _ _ _))) ≪≫
  (α_ _ _ _).symm ≪≫ whiskerRightIso (M.mixedHead c) _ ≪≫ α_ _ _ _ ≪≫
  whiskerLeftIso _ (M.mixedRightTail e e' ≪≫ whiskerLeftIso _
    ((whiskerLeftIso _ (whiskerLeftIso _ h.symm)) ≪≫ (M.mixedLeftTail e e').symm)) ≪≫
  α_ _ _ _ ≪≫ whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (α_ _ _ _).symm ≪≫
    (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫
  whiskerRightIso (whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (M.compRightId _ _ R) ≪≫
    M.compRightId _ _ R) ≪≫ M.compRightId _ _ R) ≪≫ M.compRightId _ _ R) e

end Mixed

variable {L R : B} (e : M.tensorObj L R ⟶ M.tensorUnit.unit)
  (c : M.tensorUnit.unit ⟶ M.tensorObj R L)

/-- **The exchange of the cusps.** -/
def cuspExchange (h : M.tensorUnit.lApp M.tensorUnit.unit ≅ M.tensorUnit.rApp M.tensorUnit.unit) :
    M.tensorHom (𝟙 L) (M.rightCuspPath e c) ≫ e ≅ M.tensorHom (M.leftCuspPath e c) (𝟙 R) ≫ e :=
  M.mixedExchange e e c h

/-- If evaluation detects the identity, a left cusp isomorphism gives a right one. -/
theorem nonempty_rightCusp_iso
    (h : M.tensorUnit.lApp M.tensorUnit.unit ≅ M.tensorUnit.rApp M.tensorUnit.unit)
    (α : M.leftCuspPath e c ≅ 𝟙 L)
    (he : ∀ G : R ⟶ R, Nonempty (M.tensorHom (𝟙 L) G ≫ e ≅ e) → Nonempty (G ≅ 𝟙 R)) :
    Nonempty (M.rightCuspPath e c ≅ 𝟙 R) :=
  he _ ⟨M.cuspExchange e c h ≪≫ whiskerRightIso (M.tensorHomIso α (Iso.refl _) ≪≫
    M.tensorIdIso L R) e ≪≫ λ_ e⟩

/-- The mirror image of `nonempty_rightCusp_iso`. -/
theorem nonempty_leftCusp_iso
    (h : M.tensorUnit.lApp M.tensorUnit.unit ≅ M.tensorUnit.rApp M.tensorUnit.unit)
    (β : M.rightCuspPath e c ≅ 𝟙 R)
    (he : ∀ G : L ⟶ L, Nonempty (M.tensorHom G (𝟙 R) ≫ e ≅ e) → Nonempty (G ≅ 𝟙 L)) :
    Nonempty (M.leftCuspPath e c ≅ 𝟙 L) :=
  he _ ⟨(M.cuspExchange e c h).symm ≪≫ whiskerRightIso (M.tensorHomIso (Iso.refl _) β ≪≫
    M.tensorIdIso L R) e ≪≫ λ_ e⟩

end CategoryTheory.Bicategory.MonoidalBicategory

end
