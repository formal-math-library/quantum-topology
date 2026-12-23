/-
A torus pushed past a row of tori.
-/
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.HandleSwap
import Canon.Lemmas.BordismPresentation.Presentation.Planar.Comodule
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.RibbonLaws

/-!
# A torus pushed past a row

The slides of a torus through the pants and the copants iterate to rows of tori; together they
push one torus, cut in the middle, past a row.  Step by step this is a product of swaps of
neighbours.

## Main definitions

* `BordismPresentation.MappingClass.iotaPow`, `comulPow`: the iterated slides.
* `BordismPresentation.MappingClass.pushPast`: a torus past a row.
* `BordismPresentation.MappingClass.pushTower`: a row past a row.

## Main results

* `BordismPresentation.MappingClass.comulPow_inv`: the two iterated slides are mates.
* `BordismPresentation.MappingClass.pushPast_succ`: pushing past a row is swapping neighbours.
-/

universe w v u₁

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.MappingClass

open Planar

section Past

variable {B : Type u₁} [Bicategory.{w, v} B] {A X : B} (d : A ⟶ X) (m : X ⟶ A)
  {K : X ⟶ X} {R : A ⟶ A} {K' K'' : X ⟶ X}

/-- The composite pushing past nothing. -/
private theorem past_none (i : K ≅ 𝟙 X) :
    (α_ d m (𝟙 A) ≪≫ whiskerLeftIso d (ρ_ _ ≪≫ (λ_ _).symm ≪≫ whiskerRightIso i.symm m) ≪≫
        (α_ _ _ _).symm ≪≫
          whiskerRightIso (λ_ _ ≪≫ (ρ_ _).symm ≪≫ whiskerLeftIso d i.symm).symm m ≪≫ α_ _ _ _).hom =
      (ρ_ (d ≫ m)).hom ≫ (λ_ (d ≫ m)).inv := by
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc _ = 𝟙 _ ⊗≫ d ◁ (i.inv ≫ i.hom) ▷ m ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [i.inv_hom_id]; bicategory

/-- The composite pushing past one more. -/
private theorem past_succ (ι : m ≫ d ≫ m ≅ K ≫ m) (ιn : m ≫ R ≅ K' ≫ m)
    (c : (d ≫ m) ≫ d ≅ d ≫ K) (cn : R ≫ d ≅ d ≫ K') (C : K'' ≅ K ≫ K') :
    (α_ d m ((d ≫ m) ≫ R) ≪≫ whiskerLeftIso d ((α_ _ _ _).symm ≪≫ whiskerRightIso ι R ≪≫
        α_ _ _ _ ≪≫ whiskerLeftIso K ιn ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso C.symm m) ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso (α_ _ _ _ ≪≫ whiskerLeftIso (d ≫ m) cn ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso c K' ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso d C.symm).symm m ≪≫ α_ _ _ _).hom =
      (α_ (d ≫ m) (d ≫ m) R).inv ≫ ((α_ (d ≫ m) d m).symm ≪≫ whiskerRightIso c m ≪≫
          α_ _ _ _ ≪≫ whiskerLeftIso d ι.symm ≪≫ (α_ _ _ _).symm).inv ▷ R ≫ (α_ _ _ _).hom ≫
        (d ≫ m) ◁ (α_ d m R ≪≫ whiskerLeftIso d ιn ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso cn.symm m ≪≫ α_ _ _ _).hom ≫ (α_ _ _ _).inv := by
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ d ◁ ι.hom ▷ R ⊗≫ (d ≫ K) ◁ ιn.hom ⊗≫ d ◁ (C.inv ≫ C.hom) ▷ m ⊗≫
          c.inv ▷ K' ▷ m ⊗≫ (d ≫ m) ◁ cn.inv ▷ m ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ d ◁ ι.hom ▷ R ⊗≫ ((d ≫ K) ◁ ιn.hom ≫ c.inv ▷ (K' ≫ m)) ⊗≫
          (d ≫ m) ◁ cn.inv ▷ m ⊗≫ 𝟙 _ := by rw [C.inv_hom_id]; bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

end Past

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N} (h : D.IsRibbon)

/-- A row slid through the pants to the first input. -/
def iotaPow : ∀ n : ℕ, D.mul ≫ tower D n ≅
    N.monoidal.tensorHom (tower D n) (𝟙 D.obj) ≫ D.mul
  | 0 => ρ_ _ ≪≫ (λ_ _).symm ≪≫ whiskerRightIso (N.monoidal.tensorIdIso _ _).symm D.mul
  | n + 1 => (α_ _ _ _).symm ≪≫ whiskerRightIso (iotaL h) (tower D n) ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (iotaPow n) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (N.monoidal.tensorCompRight (torus D) (tower D n) D.obj).symm D.mul

/-- A row slid through the copants to the first output. -/
def comulPow : ∀ n : ℕ, tower D n ≫ D.comul ≅
    D.comul ≫ N.monoidal.tensorHom (tower D n) (𝟙 D.obj)
  | 0 => λ_ _ ≪≫ (ρ_ _).symm ≪≫ whiskerLeftIso D.comul (N.monoidal.tensorIdIso _ _).symm
  | n + 1 => α_ _ _ _ ≪≫ whiskerLeftIso (torus D) (comulPow n) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (torusComul D h) _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso D.comul (N.monoidal.tensorCompRight (torus D) (tower D n) D.obj).symm

/-- The inverse of the slide through the copants is the mate of that through the pants. -/
theorem comulPow_inv : ∀ n : ℕ, (comulPow h n).inv =
    mateEquiv (mulAdjunction D (biadjointLaw_of_isRibbon h))
        (mulAdjunction D (biadjointLaw_of_isRibbon h))
      (iotaPow h n).inv
  | 0 => by
    have e := mate_natural (mulAdjunction D (biadjointLaw_of_isRibbon h)) (iotaPow h 0).inv
      ((λ_ D.mul).hom ≫ (ρ_ D.mul).inv) (N.monoidal.tensorIdIso D.obj D.obj).hom (𝟙 (𝟙 D.obj))
      (by simp [iotaPow, tower])
    rw [mateEquiv_leftUnitor_hom_rightUnitor_inv] at e
    erw [id_whiskerRight, Category.comp_id] at e
    rw [← e]
    dsimp only [comulPow, Iso.trans, Iso.symm, whiskerLeftIso, whiskerRightIso]
    simp
    rfl
  | n + 1 => by
    have e := mate_natural (mulAdjunction D (biadjointLaw_of_isRibbon h)) (iotaPow h (n + 1)).inv
      (leftAdjointSquare.vcomp (iotaL h).inv (iotaPow h n).inv)
      (N.monoidal.tensorCompRight (torus D) (tower D n) D.obj).hom (𝟙 (tower D (n + 1)))
      (by
        erw [whiskerLeft_id, Category.comp_id]
        dsimp only [iotaPow, leftAdjointSquare.vcomp, Iso.trans, Iso.symm, whiskerLeftIso,
          whiskerRightIso]
        repeat erw [Category.assoc]
        rfl)
    erw [id_whiskerRight, Category.comp_id] at e
    rw [← e, mateEquiv_vcomp _ (mulAdjunction D (biadjointLaw_of_isRibbon h)), ← torusComul_inv D h,
      ← comulPow_inv n]
    dsimp only [comulPow, rightAdjointSquare.vcomp, Iso.trans, Iso.symm, whiskerLeftIso,
      whiskerRightIso]
    simp only [Category.assoc]
    rfl

/-- A torus past a row. -/
def pushPast (n : ℕ) : torus D ≫ tower D n ≅ tower D n ≫ torus D :=
  α_ _ _ _ ≪≫ whiskerLeftIso D.comul (iotaPow h n) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (comulPow h n).symm D.mul ≪≫ α_ _ _ _

/-- A torus past no row. -/
theorem pushPast_zero : (pushPast h 0).hom = (ρ_ (torus D)).hom ≫ (λ_ (torus D)).inv :=
  past_none D.comul D.mul _

/-- A torus past a longer row: swapped with the first, then past the rest. -/
theorem pushPast_succ (n : ℕ) :
    (pushPast h (n + 1)).hom = (α_ (torus D) (torus D) (tower D n)).inv ≫
      (handleSwap h).inv ▷ tower D n ≫ (α_ _ _ _).hom ≫
        torus D ◁ (pushPast h n).hom ≫ (α_ _ _ _).inv :=
  past_succ D.comul D.mul (iotaL h) (iotaPow h n) (torusComul D h) (comulPow h n) _

/-- A row past a row. -/
def pushTower : ∀ a n : ℕ, tower D a ≫ tower D n ≅ tower D n ≫ tower D a
  | 0, _ => λ_ _ ≪≫ (ρ_ _).symm
  | a + 1, n => α_ _ _ _ ≪≫ whiskerLeftIso (torus D) (pushTower a n) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (pushPast h n) (tower D a) ≪≫ α_ _ _ _

end BordismPresentation.MappingClass
