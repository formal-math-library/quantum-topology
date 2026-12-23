import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.CategoryTheory.Shift.CommShiftTwo

universe v₁ v₂ v₃ u₁ u₂ u₃ v u

open CategoryTheory MonoidalCategory

noncomputable section

namespace ModuleSpectrum

structure HomotopyData (RMod : Type u₁) (LMod : Type u₂) (Sp : Type u₃) [Category.{v₁} RMod]
    [Category.{v₂} LMod] [Category.{v₃} Sp] [Preadditive RMod] [Preadditive LMod]
    [Preadditive Sp] [HasShift RMod ℤ] [HasShift LMod ℤ] [HasShift Sp ℤ]
    [∀ n : ℤ, (shiftFunctor Sp n).Additive] where
  tensor : RMod ⥤ LMod ⥤ Sp
  [commShift : tensor.CommShift₂Int]
  additive_left (N : LMod) : (tensor.flip.obj N).Additive
  additive_right (M : RMod) : (tensor.obj M).Additive
  sphere : Sp
  unitRight : RMod
  unitLeft : LMod
  one : sphere ⟶ (tensor.obj unitRight).obj unitLeft
  forgetRight : RMod ⥤ Sp
  forgetLeft : LMod ⥤ Sp
  [commShiftForgetRight : forgetRight.CommShift ℤ]
  [commShiftForgetLeft : forgetLeft.CommShift ℤ]
  rightUnitor : tensor.flip.obj unitLeft ≅ forgetRight
  leftUnitor : tensor.obj unitRight ≅ forgetLeft
  [commShift_rightUnitor : NatTrans.CommShift rightUnitor.hom ℤ]
  [commShift_leftUnitor : NatTrans.CommShift leftUnitor.hom ℤ]
  underlyingIso : forgetRight.obj unitRight ≅ forgetLeft.obj unitLeft
  rightUnitor_underlying :
    rightUnitor.hom.app unitRight ≫ underlyingIso.hom = leftUnitor.hom.app unitLeft
  unit : sphere ⟶ forgetRight.obj unitRight
  unit_free (M : RMod) (m : ℤ) : Function.Bijective (fun x : unitRight⟦m⟧ ⟶ M =>
    unit⟦m⟧' ≫ (forgetRight.commShiftIso m).inv.app unitRight ≫ forgetRight.map x)
  unit_free_left (N : LMod) (n : ℤ) : Function.Bijective (fun y : unitLeft⟦n⟧ ⟶ N =>
    (unit ≫ underlyingIso.hom)⟦n⟧' ≫ (forgetLeft.commShiftIso n).inv.app unitLeft ≫
      forgetLeft.map y)
  one_rightUnitor : one ≫ rightUnitor.hom.app unitRight = unit
  balance (k : ℤ) : (unitRight⟦k⟧ ⟶ unitRight) ≃+ (unitLeft⟦k⟧ ⟶ unitLeft)
  balance_tensor (k : ℤ) (a : unitRight⟦k⟧ ⟶ unitRight) :
    one⟦k⟧' ≫ ((tensor.flip.obj unitLeft).commShiftIso k).inv.app unitRight ≫
        (tensor.map a).app unitLeft =
      one⟦k⟧' ≫ ((tensor.obj unitRight).commShiftIso k).inv.app unitLeft ≫
        (tensor.obj unitRight).map (balance k a)

attribute [instance] HomotopyData.commShift HomotopyData.commShiftForgetRight
  HomotopyData.commShiftForgetLeft HomotopyData.commShift_rightUnitor
  HomotopyData.commShift_leftUnitor

variable {RMod : Type u₁} {LMod : Type u₂} {Sp : Type u₃} [Category.{v₁} RMod]
  [Category.{v₂} LMod] [Category.{v₃} Sp] [Preadditive RMod] [Preadditive LMod] [Preadditive Sp]
  [HasShift RMod ℤ] [HasShift LMod ℤ] [HasShift Sp ℤ] [∀ n : ℤ, (shiftFunctor Sp n).Additive]
  (D : HomotopyData RMod LMod Sp)

namespace HomotopyData

def homotopyPairing {M : RMod} {N : LMod} {m n : ℤ} (x : D.unitRight⟦m⟧ ⟶ M)
    (y : D.unitLeft⟦n⟧ ⟶ N) : D.sphere⟦m + n⟧ ⟶ (D.tensor.obj M).obj N :=
  D.one⟦m + n⟧' ≫ (shiftFunctorAdd' Sp m n (m + n) rfl).hom.app _ ≫
    (((D.tensor.flip.obj D.unitLeft).commShiftIso m).inv.app D.unitRight)⟦n⟧' ≫
    ((D.tensor.obj (D.unitRight⟦m⟧)).commShiftIso n).inv.app D.unitLeft ≫
    (D.tensor.map x).app _ ≫ (D.tensor.obj M).map y

end HomotopyData

end ModuleSpectrum

namespace CategoryTheory.MonoidalCategory

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- An object `(X, Y, µ)` of the category that Lurie's duality pairing of a monoidal category maps
to `C × C`: two objects with any map `µ : X ⊗ Y ⟶ 1`.  Nothing makes `µ` perfect, and the zero map
is allowed: only the universal objects make `Y` a weak dual of `X`.
See more: Lurie, Higher Algebra, Definition 5.2.5.5 and Remark 5.2.5.6 (p. 860). -/
structure DualityPairing where
  /-- The object `X`. -/
  left : C
  /-- The object `Y`. -/
  right : C
  /-- The map `µ : X ⊗ Y ⟶ 1`. -/
  pairing : left ⊗ right ⟶ 𝟙_ C

variable {C}

/-- The product `(X, Y, µ) ⊗ (X', Y', µ') = (X ⊗ X', Y' ⊗ Y, µ ∘ (1 ⊗ µ' ⊗ 1))`.
See more: Lurie, Higher Algebra, Remark 5.2.5.11 (p. 861). -/
def DualityPairing.tensor (X Y : DualityPairing C) : DualityPairing C where
  left := X.left ⊗ Y.left
  right := Y.right ⊗ X.right
  pairing := (α_ X.left Y.left (Y.right ⊗ X.right)).hom ≫
    X.left ◁ ((α_ Y.left Y.right X.right).inv ≫ Y.pairing ▷ X.right ≫ (λ_ X.right).hom) ≫
    X.pairing

end CategoryTheory.MonoidalCategory
