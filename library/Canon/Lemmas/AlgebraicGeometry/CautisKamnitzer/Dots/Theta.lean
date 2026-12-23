/-
The dot of a direction on the derived category of the chains.
-/
import Canon.Lemmas.Algebra.Homology.DerivedCategory.SquareZero.Obstruction
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Dots.DeformedThickening

/-!
# The dot of a direction

The obstruction to lifting along the deformation in a direction `c` is a natural transformation
from the identity of the derived category of `Y_n` to the twist by `-d` shifted by two.

## Main definitions

* `CautisKamnitzer.deformedTheta`, `CautisKamnitzer.deformedTheta_app`
-/

noncomputable section

open AlgebraicGeometry GradedRingDiagram CategoryTheory

namespace CautisKamnitzer

variable {N n : ℕ} (hn : n < N) (c : Fin n → ℂ) (d : ℤ) (w : Fin 2 → ℤ)

/-- The twist of complexes induces the twist of the derived category. -/
def deformedTwistFactors :
    DerivedCategory.Q ⋙ (chartDiagram hn.le d w).derivedTwist (-d) ≅
      ((deformedThickening hn c d w).mapComplexes (ComplexShape.up ℤ)).T ⋙ DerivedCategory.Q :=
  ((chartDiagram hn.le d w).twist (-d)).mapDerivedCategoryFactors

/-- **The dot of the direction `c`**: the obstruction along the deformation. -/
def deformedTheta :
    𝟭 (DerivedCategory (chartDiagram hn.le d w).Modules) ⟶
      (chartDiagram hn.le d w).derivedTwist (-d) ⋙
        shiftFunctor (DerivedCategory (chartDiagram hn.le d w).Modules) (2 : ℤ) :=
  ((deformedFreeCover hn c d w).mapComplexes (ComplexShape.up ℤ)).obstruction
    ((chartDiagram hn.le d w).derivedTwist (-d)) (deformedTwistFactors hn c d w)

/-- On a complex every flat presentation computes the dot. -/
theorem deformedTheta_app {K : CochainComplex (chartDiagram hn.le d w).Modules ℤ}
    (P : ((deformedThickening hn c d w).mapComplexes (ComplexShape.up ℤ)).Presentation K) :
    (deformedTheta hn c d w).app (DerivedCategory.Q.obj K) =
      P.cls ≫ (shiftFunctor (DerivedCategory (chartDiagram hn.le d w).Modules) (2 : ℤ)).map
        ((deformedTwistFactors hn c d w).inv.app K) :=
  SquareZeroThickening.Cover.obstruction_app _ _ _ P

end CautisKamnitzer

end
