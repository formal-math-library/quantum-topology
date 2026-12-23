/-
Pairs of paths of diagrams.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.PinnedMaps

/-!
# Paths in products

A pair of paths is a path in the product.

## Main definitions and results

* `FusionFieldTheory.pairedPaths`: the pairing.
* `FusionFieldTheory.pairedPaths_eval`, `pairedPaths_fst`, `pairedPaths_snd`: its parts.
* `FusionFieldTheory.constPaths_whiskerRight`: constant paths are natural.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open CartesianMonoidalCategory (lift fst snd)

noncomputable section

namespace FusionFieldTheory

variable {J : Type} [SmallCategory J] {A B X Y H : J ⥤ SSet.{0}}

/-- Constant paths followed by a map are constant. -/
theorem constPaths_whiskerRight {H' : J ⥤ SSet.{0}} (b : H ⟶ H') :
    constPaths H ≫ Functor.whiskerRight b (ihom Δ[1]) = b ≫ constPaths H' :=
  NatTrans.ext (funext fun _ ↦
    (MonoidalClosed.curry_natural_right _ _).symm.trans ((congrArg MonoidalClosed.curry
      (CartesianMonoidalCategory.whiskerLeft_snd _ _).symm).trans
        (MonoidalClosed.curry_natural_left _ _)))

/-- A pair of paths as a path in the product. -/
def pairedPaths (π : A ⟶ Canon.pathDiagram X) (π' : A ⟶ Canon.pathDiagram Y) :
    A ⟶ Canon.pathDiagram (X ⊗ Y) where
  app j := MonoidalClosed.curry
    (lift (MonoidalClosed.uncurry (π.app j)) (MonoidalClosed.uncurry (π'.app j)))
  naturality j j' f := by
    refine (MonoidalClosed.curry_natural_left _ _).symm.trans ?_
    refine Eq.trans (congrArg MonoidalClosed.curry ?_) (MonoidalClosed.curry_natural_right _ _)
    refine (CartesianMonoidalCategory.comp_lift _ _ _).trans
      (Eq.trans ?_ (CartesianMonoidalCategory.lift_map _ _ _ _).symm)
    exact congrArg₂ lift
      ((MonoidalClosed.uncurry_natural_left _ _).symm.trans
        ((congrArg MonoidalClosed.uncurry (π.naturality f)).trans
          (MonoidalClosed.uncurry_natural_right _ _)))
      ((MonoidalClosed.uncurry_natural_left _ _).symm.trans
        ((congrArg MonoidalClosed.uncurry (π'.naturality f)).trans
          (MonoidalClosed.uncurry_natural_right _ _)))

/-- The first path of a pair. -/
theorem pairedPaths_fst (π : A ⟶ Canon.pathDiagram X) (π' : A ⟶ Canon.pathDiagram Y) :
    pairedPaths π π' ≫ Functor.whiskerRight (fst X Y) (ihom Δ[1]) = π :=
  NatTrans.ext (funext fun _ ↦ (MonoidalClosed.curry_natural_right _ _).symm.trans
    ((congrArg MonoidalClosed.curry (CartesianMonoidalCategory.lift_fst _ _)).trans
      (MonoidalClosed.curry_uncurry _)))

/-- The second path of a pair. -/
theorem pairedPaths_snd (π : A ⟶ Canon.pathDiagram X) (π' : A ⟶ Canon.pathDiagram Y) :
    pairedPaths π π' ≫ Functor.whiskerRight (snd X Y) (ihom Δ[1]) = π' :=
  NatTrans.ext (funext fun _ ↦ (MonoidalClosed.curry_natural_right _ _).symm.trans
    ((congrArg MonoidalClosed.curry (CartesianMonoidalCategory.lift_snd _ _)).trans
      (MonoidalClosed.curry_uncurry _)))

/-- The ends of a pair of paths. -/
theorem pairedPaths_eval (π : A ⟶ Canon.pathDiagram X) (π' : A ⟶ Canon.pathDiagram Y) (e : Fin 2) :
    pairedPaths π π' ≫ Canon.pathDiagram.eval _ e =
      lift (π ≫ Canon.pathDiagram.eval X e) (π' ≫ Canon.pathDiagram.eval Y e) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [CartesianMonoidalCategory.lift_fst, Category.assoc, ← CosliceTwo.whiskerRight_eval,
      ← Category.assoc, pairedPaths_fst]
  · rw [CartesianMonoidalCategory.lift_snd, Category.assoc, ← CosliceTwo.whiskerRight_eval,
      ← Category.assoc, pairedPaths_snd]

/-- Moved images of equal maps along equal paths are equal. -/
theorem movedImage_congr {R H : J ⥤ SSet.{0}} {p : R ⟶ H} (τ : resolved p ⟶ R) {a a' : A ⟶ R}
    {π π' : A ⟶ Canon.pathDiagram H} (ha : a = a') (hπ : π = π')
    (h : π ≫ Canon.pathDiagram.eval H 0 = a ≫ p) (h' : π' ≫ Canon.pathDiagram.eval H 0 = a' ≫ p) :
    movedImage τ a π h = movedImage τ a' π' h' := by
  subst ha hπ
  rfl

end FusionFieldTheory
