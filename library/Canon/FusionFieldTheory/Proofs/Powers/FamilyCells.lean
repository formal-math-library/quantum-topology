/-
The loops of a family of 1-morphisms.
-/
import Canon.FusionFieldTheory.Proofs.Powers.MonodromyRestrictions

/-!
# The loops of a family of 1-morphisms

Every family `w` over `S` of 1-morphisms between two objects is a 1-morphism between constant
families. Its restrictions along loops of parameters are loops composing like the loops.

## Main results

* `FusionFieldTheory.Extension.objMap_familyArrowValue_ihomVertex`: its value at a parameter.
* `FusionFieldTheory.Extension.exists_familyLoops`: **the loops.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.DimensionOne (evalPower)
open FusionFieldTheory.Dualizable (zeroArrow zeroFunctor levelsMap arrow_zeroFunctor_map_homMk)
open MonoidalClosed (pre)

noncomputable section

namespace FusionFieldTheory.Extension

section Families

variable {n : ℕ} {Y : NUpleSimplicialSpace.{0} (n + 2 + 1)} {x y : Y.Obj} {S : SSet.{0}}

/-- The value at a parameter of a family, as a 1-morphism between constant families. -/
theorem objMap_familyArrowValue_ihomVertex (w : S ⟶ (Y.homSpace x y).core) (s : S _⦋0⦌) :
    objMap (familyArrowValue s) (objMap (powerHomSpace S Y x y) (Canon.ihomVertex w)) =
      w.app (op ⦋0⦌) s :=
  (NatTrans.comp_app_apply _ _ _ _).symm.trans ((congrArg (fun φ ↦ objMap φ (Canon.ihomVertex w))
    (powerHomSpace_evalPower S Y s x y _ _)).trans (Canon.evalVertex_ihomVertex w s))

/-- Families restricted along a loop, as families over the circle. -/
theorem objMap_inv_powerHomSpace_restrictFamily (w : S ⟶ (Y.homSpace x y).core)
    (f : circle ⟶ S) :
    objMap (inv (powerHomSpace circle Y x y))
      (objMap (restrictFamily f) (objMap (powerHomSpace S Y x y) (Canon.ihomVertex w))) =
        Canon.ihomVertex (f ≫ w) := by
  have e := powerHomSpace_pre f Y x y
    (congrArg (fun F ↦ objMap F x) (constPower_whiskerLeft_pre Y f))
    (congrArg (fun F ↦ objMap F y) (constPower_whiskerLeft_pre Y f))
  have h : objMap (restrictFamily (x := x) (y := y) f)
      (objMap (powerHomSpace S Y x y) (Canon.ihomVertex w)) =
      objMap (powerHomSpace circle Y x y) (Canon.ihomVertex (f ≫ w)) := by
    have e' : objMap (restrictFamily (x := x) (y := y) f)
        (objMap (powerHomSpace S Y x y) (Canon.ihomVertex w)) =
        objMap (powerHomSpace circle Y x y)
          (objMap (Functor.whiskerLeft (Y.homSpace x y) (pre f)) (Canon.ihomVertex w)) :=
      (congrArg (fun φ ↦ objMap φ (Canon.ihomVertex w)) e).symm
    exact e'.trans
      (congrArg (objMap (powerHomSpace circle Y x y)) (Canon.pre_app_ihomVertex f w))
  refine (congrArg (objMap (inv (powerHomSpace circle Y x y))) h).trans ?_
  have e₁ : objMap (powerHomSpace circle Y x y ≫ inv (powerHomSpace circle Y x y))
      (Canon.ihomVertex (f ≫ w)) = Canon.ihomVertex (f ≫ w) :=
    congrArg (fun φ : powerSpace circle (Y.homSpace x y) ⟶ powerSpace circle (Y.homSpace x y) ↦
      objMap φ (Canon.ihomVertex (f ≫ w))) (IsIso.hom_inv_id (powerHomSpace circle Y x y))
  exact e₁

variable [SSet.KanComplex ((Y.homSpace x y).zeroSlice _⦋0⦌)]

/-- **The loops.** Loops of parameters with composite classes give loops of the family at their
base point, whose arrows are those of the paths of values, with composite classes. -/
theorem exists_familyLoops (hH : IsCompleteNFoldSegal (Y.homSpace x y))
    (w : S ⟶ (Y.homSpace x y).core) {s : S _⦋0⦌} {G : Type*} [Mul G] (f : G → (circle ⟶ S))
    (hl : ∀ g i, intervalVertex i ≫ circleProj ≫ f g = SSet.const s)
    (hmul : ∀ g h, HoArrow.IsComposite (pathArrow (circleProj ≫ f g)) (pathArrow (circleProj ≫ f h))
      (pathArrow (circleProj ≫ f (g * h)))) :
    ∃ a : G → ((Y.homSpace x y).homSpace
        (objMap (familyArrowValue s) (objMap (powerHomSpace S Y x y) (Canon.ihomVertex w)))
        (objMap (familyArrowValue s) (objMap (powerHomSpace S Y x y) (Canon.ihomVertex w)))).Obj,
      (∀ g, zeroArrow (a g) = (pathSpaceArrow (L := (Y.homSpace x y).zeroSlice _⦋0⦌)
        ((pathUple (Y.homSpace x y)).objZero (objMap (restrictArrows x y)
          (objMap (restrictFamily (f g)) (objMap (powerHomSpace S Y x y)
            (Canon.ihomVertex w)))))).map (constMap (Y.homSpace x y).zeroSlice)) ∧
      (∀ g, zeroArrow (a g) = (pathArrow (circleProj ≫ f g ≫ w ≫ (Y.homSpace x y).map
        (toZero ((consFunctor (n + 1)).obj (⦋0⦌, zeroIndex (n + 1)))).op)).map
          (constMap (Y.homSpace x y).zeroSlice)) ∧
      ∀ g h, hoCat.homMk (a g) ≫ hoCat.homMk (a h) = hoCat.homMk (a (g * h)) := by
  obtain ⟨c, ν, hc, -, hν, hνmul⟩ :=
    exists_monodromy_family_action hH (fun g ↦ circleProj ≫ f g) hl hmul (Canon.ihomVertex w)
  have hcf : c = f := funext fun g ↦ circle_hom_ext (hc g)
  subst hcf
  have e : hoCat.mk (objMap (evalPower (Y.homSpace x y) s) (Canon.ihomVertex w)) = hoCat.mk
      (objMap (familyArrowValue s) (objMap (powerHomSpace S Y x y) (Canon.ihomVertex w))) :=
    congrArg hoCat.mk ((Canon.evalVertex_ihomVertex w s).trans
      (objMap_familyArrowValue_ihomVertex w s).symm)
  choose a ha using fun g ↦ hoCat.exists_homMk_eq (isCompleteSegalSpace_zeroSlice hH).1
      (eqToHom e.symm ≫ ν g ≫ eqToHom e)
  have hzero : ∀ g, zeroArrow (a g) = (pathSpaceArrow (circleLoop (W := (Y.homSpace x y).zeroSlice)
      ((powerSpace circle (Y.homSpace x y)).objZero (Canon.ihomVertex (c g ≫ w))))).map
        (constMap (Y.homSpace x y).zeroSlice) := fun g ↦ by
    refine ((arrow_zeroFunctor_map_homMk hH (a g)).symm.trans
      ((congrArg (fun t ↦ HoPoint.arrow ((zeroFunctor hH).map t)) (ha g)).trans ?_)).trans
        (congrArg (fun t ↦ (pathSpaceArrow (circleLoop (W := (Y.homSpace x y).zeroSlice)
          ((powerSpace circle (Y.homSpace x y)).objZero t))).map
            (constMap (Y.homSpace x y).zeroSlice)) (Canon.pre_app_ihomVertex (c g) w))
    simp only [Functor.map_comp, eqToHom_map, HoPoint.arrow_eqToHom_comp_comp_eqToHom]
    exact hν g
  refine ⟨a, fun g ↦ (hzero g).trans ?_, fun g ↦ (hzero g).trans ?_, fun g h ↦ ?_⟩
  · refine congrArg (fun t ↦ (pathSpaceArrow (L := (Y.homSpace x y).zeroSlice _⦋0⦌) t).map
      (constMap (Y.homSpace x y).zeroSlice)) ?_
    refine Eq.trans ?_ (congrArg (pathUple (Y.homSpace x y)).objZero
      (rfl : objMap (circleRestrict (Y.homSpace x y)) (objMap (inv (powerHomSpace circle Y x y))
          (objMap (restrictFamily (c g))
            (objMap (powerHomSpace S Y x y) (Canon.ihomVertex w)))) = objMap (restrictArrows x y)
        (objMap (restrictFamily (c g)) (objMap (powerHomSpace S Y x y) (Canon.ihomVertex w)))))
    exact ((congrArg (fun t ↦ (pathUple (Y.homSpace x y)).objZero
      (objMap (circleRestrict (Y.homSpace x y)) t))
        (objMap_inv_powerHomSpace_restrictFamily w (c g))).trans
        (objZero_objMap (circleRestrict (Y.homSpace x y)) _)).symm
  · exact congrArg (HoArrow.map _) ((arrow_circleLoop_objZero (c g ≫ w)).trans
      (congrArg pathArrow (congrArg (circleProj ≫ ·) (Category.assoc _ _ _))))
  · rw [ha, ha, ha, ← hνmul g h]
    simp

end Families

end FusionFieldTheory.Extension
