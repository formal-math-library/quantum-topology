import Canon.HigherFusion.FusionTwo.HalfBraiding
import Canon.Lemmas.Bicategory.MateSquare
import Canon.Lemmas.Bicategory.Monoidal.CuspExchange

/-!
# The unit of the Drinfeld centre

The unit of the Drinfeld centre of a monoidal bicategory `C` is the unit object of `C`. It passes an
object through the left unitor and the inverse right unitor. The unitors of `C` are the unitors of
the centre, with cells that are pasted from their naturality and from the 2-unitors of `C`.

## Main definitions

* `HigherFusion.unitBraid C`, `HigherFusion.unitMonoidality C`: the half-braiding of the unit.
* `HigherFusion.leftUnitorCell C g`, `HigherFusion.rightUnitorCell C g`: the cells of the unitors.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion

section Paste

variable {Q : Type u} [Bicategory.{w, v} Q] {b c d p p₁ p₂ p₃ p₄ p₅ : Q}

/-- The comparison of two threefold composites from cancelling pairs between their factors. -/
def unitPaste {l₁ : b ⟶ c} {a₁ : b ⟶ p₁} {l : p₁ ⟶ c} {i : c ⟶ p₂} {r : p₂ ⟶ c}
    {a₂ : p₂ ⟶ p₃} {r₂ : p₃ ⟶ c} {i₂ : c ⟶ p₃} {i₁ : c ⟶ p₄} {r₁ : p₄ ⟶ c} {a₃ : p₄ ⟶ p₅}
    {l₂ : p₅ ⟶ c} {h₁ : b ⟶ p₄} {h₂ : p₅ ⟶ p₃}
    (eL : l₁ ≅ a₁ ≫ l) (eR : r ≅ a₂ ≫ r₂) (eM : r₁ ≅ a₃ ≫ l₂) (ε : i ≫ r ≅ 𝟙 c)
    (u₂ : 𝟙 p₃ ≅ r₂ ≫ i₂) (u₁ : 𝟙 c ≅ i₁ ≫ r₁) (s₁ : h₁ ≅ l₁ ≫ i₁) (s₂ : h₂ ≅ l₂ ≫ i₂) :
    a₁ ≫ (l ≫ i) ≫ a₂ ≅ h₁ ≫ a₃ ≫ h₂ :=
  Iso.refl _ ≪⊗≫ whiskerRightIso eL.symm (i ≫ a₂) ≪⊗≫
    whiskerLeftIso (l₁ ≫ i ≫ a₂) u₂ ≪⊗≫
    whiskerLeftIso (l₁ ≫ i) (whiskerRightIso eR.symm i₂) ≪⊗≫
    whiskerLeftIso l₁ (whiskerRightIso (ε ≪≫ u₁) i₂) ≪⊗≫
    whiskerLeftIso (l₁ ≫ i₁) (whiskerRightIso eM i₂) ≪⊗≫
    whiskerLeftIso (l₁ ≫ i₁ ≫ a₃) s₂.symm ≪⊗≫ whiskerRightIso s₁.symm (a₃ ≫ h₂) ≪⊗≫ Iso.refl _

/-- The second factor of a composite, through an inverse of the first. -/
def afterInverse {A : b ⟶ p} {B : p ⟶ b} {R : b ⟶ c} {L : p ⟶ c} (c₀ : B ≫ A ≅ 𝟙 p)
    (e : R ≅ A ≫ L) : L ≅ B ≫ R :=
  (λ_ L).symm ≪≫ whiskerRightIso c₀.symm L ≪≫ α_ B A L ≪≫ whiskerLeftIso B e.symm

/-- A unitor in terms of another one, through the braid `H` of the unit. -/
def changeUnitor {R : b ⟶ c} {A₁ : b ⟶ p₁} {L₁ : p₁ ⟶ c} {J : c ⟶ p₂} {R₁ : p₂ ⟶ c} {H : p₁ ⟶ p₂}
    {A₂ : p₂ ⟶ p₃} {r : p₃ ⟶ c} (eL : R ≅ A₁ ≫ L₁) (s : H ≅ L₁ ≫ J) (u : 𝟙 c ≅ J ≫ R₁)
    (eR : R₁ ≅ A₂ ≫ r) : R ≅ (A₁ ≫ H ≫ A₂) ≫ r :=
  eL ≪⊗≫ whiskerLeftIso (A₁ ≫ L₁) u ≪⊗≫ whiskerLeftIso A₁ (whiskerRightIso s.symm R₁) ≪⊗≫
    whiskerLeftIso (A₁ ≫ H) eR ≪⊗≫ Iso.refl _

/-- A 1-morphism `g` passes a unitor. -/
def unitorPass {R : b ⟶ c} {P : b ⟶ p₁} {r : p₁ ⟶ c} {g : c ⟶ d} {G : p₁ ⟶ p₂} {q : p₂ ⟶ d}
    {O : p₂ ⟶ p₃} {L : p₃ ⟶ d} {F : b ⟶ p₃} (τ : R ≅ P ≫ r) (n : G ≫ q ≅ r ≫ g) (e : q ≅ O ≫ L)
    (κ : F ≅ P ≫ G ≫ O) : R ≫ g ≅ F ≫ L :=
  whiskerRightIso τ g ≪⊗≫ whiskerLeftIso P n.symm ≪⊗≫ whiskerLeftIso (P ≫ G) e ≪⊗≫
    whiskerRightIso κ.symm L

end Paste

variable {M : Type u} [Bicategory.{w, v} M] (C : MonoidalBicategory M)

/-- The half-braiding of the unit of the Drinfeld centre: the unit passes an object through the left
unitor and the inverse right unitor. -/
def unitBraid : tensorLeftBy C.toTensorAssociator C.tensorUnit.unit ⟶
    tensorRightBy C.toTensorAssociator C.tensorUnit.unit :=
  C.tensorUnit.leftUnitor.hom ≫ C.tensorUnit.rightUnitor.inv

/-- The monoidality cell of the half-braiding of the unit, pasted from the three 2-unitors. -/
def unitMonoidality (x y : M) : MonoidalityCell C.toTensorAssociator (unitBraid C).app x y :=
  unitPaste (C.twoUnitors.lambda x y) (C.twoUnitors.rho x y) (C.twoUnitors.mu x y)
    (C.rInvHomId (C.tensorObj x y))
    ((tensorLeftBy C.toTensorAssociator x).mapUnitIso (C.rHomInvId y).symm)
    ((tensorRightBy C.toTensorAssociator y).mapUnitIso (C.rInvHomId x).symm)
    (rightComp _ _ y) (leftComp x _ _)

variable (a x : M)

/-- The right unitor of `a` tensored with `x`, in terms of that of `a ⊗ x` and of the half-braiding
of the unit. -/
def rightUnitorChange :
    C.tensorHom (C.tensorUnit.rApp a) (𝟙 x) ≅
      (C.assocApp a C.tensorUnit.unit x ≫ C.tensorHom (𝟙 a) ((unitBraid C).app x) ≫
        C.assocInvApp a x C.tensorUnit.unit) ≫ C.tensorUnit.rApp (C.tensorObj a x) :=
  changeUnitor (C.twoUnitors.mu a x) (leftComp a _ _)
    ((tensorLeftBy C.toTensorAssociator a).mapUnitIso (C.rInvHomId x).symm)
    (afterInverse (C.assocCounitIso a x C.tensorUnit.unit) (C.twoUnitors.rho a x))

/-- The left unitor of `x ⊗ a`, in terms of that of `a` tensored with `x` and of the half-braiding
of the unit. -/
def leftUnitorChange :
    C.tensorUnit.lApp (C.tensorObj x a) ≅
      (C.assocInvApp C.tensorUnit.unit x a ≫ C.tensorHom ((unitBraid C).app x) (𝟙 a) ≫
        C.assocApp x C.tensorUnit.unit a) ≫ C.tensorHom (𝟙 x) (C.tensorUnit.lApp a) :=
  changeUnitor
    (afterInverse (C.assocCounitIso C.tensorUnit.unit x a) (C.twoUnitors.lambda x a))
    (rightComp _ _ a) ((tensorRightBy C.toTensorAssociator a).mapUnitIso (C.rInvHomId x).symm)
    (C.twoUnitors.mu x a)

variable {a}

/-- The cells that make the right unitor `a ⊗ 1 ⟶ a` a 1-morphism of the Drinfeld centre, for a
half-braiding `g` of `a`. -/
def rightUnitorCell (g : BraidFamily C.toTensorAssociator a) :
    CellOver C.toTensorAssociator (tensorFamily g (unitBraid C).app) g (C.tensorUnit.rApp a) :=
  fun x => unitorPass (rightUnitorChange C a x) (C.tensorUnit.rNat (g x)) (C.twoUnitors.rho x a)
    (whiskerLeftIso _ (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm)

/-- The cells that make the left unitor `1 ⊗ a ⟶ a` a 1-morphism of the Drinfeld centre, for a
half-braiding `g` of `a`. -/
def leftUnitorCell (g : BraidFamily C.toTensorAssociator a) :
    CellOver C.toTensorAssociator (tensorFamily (unitBraid C).app g) g (C.tensorUnit.lApp a) :=
  fun x => unitorPass (C.twoUnitors.lambda a x) (C.tensorUnit.lNat (g x))
    (leftUnitorChange C a x) (Iso.refl _)

end HigherFusion

end
