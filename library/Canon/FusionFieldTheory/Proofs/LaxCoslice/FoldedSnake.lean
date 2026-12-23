/-
Cups beside caps over the units: the form in which snakes are read into homotopy categories.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.TensorAssociator
import Canon.FusionFieldTheory.Proofs.LaxCoslice.UnderUnits

/-!
# Folded snakes under a compatible family of units

A snake is folded when its cup and its cap are the inner components of two arrows over two labels,
between the bracketings of one object over three labels, whose outer components are isomorphisms
and whose folds compose to an isomorphism.  Only the first zigzag is asked for: the second one is
that of the pairing with its components exchanged.

## Main definitions and results

* `FusionFieldTheory.UnderUnits.HasFoldedSnake`: a pairing has a folded snake on its first
  component.
-/

universe u

open CategoryTheory HigherCat
open CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace FusionFieldTheory.UnderUnits

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} {hC : IsSymmetricMonoidalComplete C}
  {U : ∀ m : SegalGamma, LabelBicat hC m}
  (hU : ∀ {m m' : SegalGamma} (g : m ⟶ m'), (labelMap hC g).obj (U m) = U m')

/-- The folds of the two bracketings of an object over three labels agree. -/
theorem push_foldLast_gammaFold (T : BicatCoslice (U threeLabel)) :
    (push hU gammaFold).obj ((push hU foldLast).obj T) =
      (push hU gammaFold).obj ((push hU foldHead).obj T) :=
  (push_obj_push hU (h := foldThree) (SegalGamma.hom_ext (by decide +revert)) T).trans
    (push_obj_push hU (SegalGamma.hom_ext (by decide +revert)) T).symm

/-- The fold of the first two components is the first component of the bracketing to the left. -/
theorem push_foldHead_fst (T : BicatCoslice (U threeLabel)) :
    (push hU fstLabel).obj ((push hU foldHead).obj T) =
      (push hU gammaFold).obj ((push hU headPair).obj T) :=
  (push_obj_push hU (h := SegalGamma.ofFun ![1, 1, 0]) (SegalGamma.hom_ext (by decide +revert))
    T).trans (push_obj_push hU (SegalGamma.hom_ext (by decide +revert)) T).symm

/-- The pairing `ε` has a snake on the first component of `P`: a cup `f` and a cap `g` beside
identities up to isomorphism, the cap being `ε`, with invertible composite of folds. -/
def HasFoldedSnake (P : BicatCoslice (U twoLabel))
    (ε : (push hU gammaFold).obj P ⟶ base oneLabel) : Prop :=
  ∃ (T : BicatCoslice (U threeLabel)) (S S' : BicatCoslice (U twoLabel))
    (f : S ⟶ (push hU foldLast).obj T) (g : (push hU foldHead).obj T ⟶ S')
    (r : (push hU headPair).obj T ≅ P) (i : base oneLabel ≅ (push hU fstLabel).obj S'),
    Nonempty ((push hU lastLabel).obj T ≅ (push hU fstLabel).obj P) ∧
    Nonempty ((push hU sndLabel).obj S ≅ base oneLabel) ∧
    IsIso ((push hU fstLabel).map f) ∧ IsIso ((push hU sndLabel).map g) ∧
    IsIso ((push hU gammaFold).map f ≫ eqToHom (push_foldLast_gammaFold hU T) ≫
      (push hU gammaFold).map g) ∧
    (push hU fstLabel).map g =
      eqToHom (push_foldHead_fst hU T) ≫ (push hU gammaFold).map r.hom ≫ ε ≫ i.hom

/-- The pairing with its components exchanged has the same fold. -/
theorem push_swap_gammaFold (P : BicatCoslice (U twoLabel)) :
    (push hU gammaFold).obj ((push hU TensorObj.swapLabel).obj P) =
      (push hU gammaFold).obj P :=
  push_obj_push hU (SegalGamma.hom_ext (by decide +revert)) P

variable {hU} in
/-- Folded snakes are carried along equalities of objects. -/
theorem HasFoldedSnake.congr {P P' : BicatCoslice (U twoLabel)} (e : P = P')
    {ε : (push hU gammaFold).obj P ⟶ base oneLabel} (h : HasFoldedSnake hU P ε) :
    HasFoldedSnake hU P' (eqToHom (by rw [e]) ≫ ε) := by
  subst e
  simpa using h

end FusionFieldTheory.UnderUnits
