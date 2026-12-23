/-
The dots commute with the twisted shift and with one another.
-/
import Canon.Lemmas.Algebra.Homology.DerivedCategory.SquareZero.ObstructionShift
import Canon.Lemmas.Algebra.Homology.DerivedCategory.SquareZero.ObstructionTwist
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Dots.Theta

/-!
# The dots and the twisted shift

Multiplication by the parameter commutes with twists, so the dot of a direction commutes with the
twist by `-d` and with shifts.  It therefore keeps their composite `S` by two, and dots of two
directions commute as maps into `S` twice.

## Main results

* `CautisKamnitzer.deformedTheta_app_shiftTwist`, `CautisKamnitzer.deformedTheta_comm`
-/

noncomputable section

open AlgebraicGeometry GradedRingDiagram CategoryTheory

namespace CautisKamnitzer

variable {N n : ℕ} (hn : n < N) (c c' : Fin n → ℂ) (d : ℤ) (w : Fin 2 → ℤ)

/-- **The dot keeps the twisted shift by two.** -/
theorem deformedTheta_app_shiftTwist (X : DerivedCategory (chartDiagram hn.le d w).Modules) :
    (deformedTheta hn c d w).app (((chartDiagram hn.le d w).derivedTwist (-d) ⋙
        shiftFunctor (DerivedCategory (chartDiagram hn.le d w).Modules) (2 : ℤ)).obj X) =
      ((chartDiagram hn.le d w).derivedTwist (-d) ⋙
        shiftFunctor (DerivedCategory (chartDiagram hn.le d w).Modules) (2 : ℤ)).map
          ((deformedTheta hn c d w).app X) := by
  let T := (deformedThickening hn c d w).T
  let Td := T.mapDerivedCategory
  let θ := ((deformedFreeCover hn c d w).mapComplexes (ComplexShape.up ℤ)).obstruction Td
    T.mapDerivedCategoryFactors
  have ht : θ.app (Td.obj X) =
      Td.map (θ.app X) ≫ (Td.commShiftIso (2 : ℤ)).hom.app (Td.obj X) :=
    SquareZeroThickening.Cover.obstruction_twist (deformedThickening hn c d w)
      (mulTwist_twist _ _ (isPrincipalThickening_chartDeformation hn c d w).res_eta) _
      T.mapDerivedCategoryFactors X
  have hs : θ.app ((Td.obj X)⟦(2 : ℤ)⟧) = (shiftFunctor _ (2 : ℤ)).map (θ.app (Td.obj X)) ≫
      (shiftFunctorComm _ (2 : ℤ) 2).hom.app (Td.obj (Td.obj X)) ≫
        (shiftFunctor _ (2 : ℤ)).map ((Td.commShiftIso (2 : ℤ)).inv.app (Td.obj X)) :=
    SquareZeroThickening.Cover.obstruction_shift (deformedThickening hn c d w) _
      T.mapDerivedCategoryFactors 2 (Td.obj X)
  show θ.app ((Td.obj X)⟦(2 : ℤ)⟧) = (shiftFunctor _ (2 : ℤ)).map (Td.map (θ.app X))
  rw [hs, ht, shiftFunctorComm_eq_refl, Iso.refl_hom, NatTrans.id_app]
  erw [Category.id_comp]
  rw [← Functor.map_comp, Category.assoc, Iso.hom_inv_id_app]
  erw [Category.comp_id]

/-- **The dots of two directions commute.** -/
theorem deformedTheta_comm (X : DerivedCategory (chartDiagram hn.le d w).Modules) :
    (deformedTheta hn c d w).app X ≫ ((chartDiagram hn.le d w).derivedTwist (-d) ⋙
        shiftFunctor (DerivedCategory (chartDiagram hn.le d w).Modules) (2 : ℤ)).map
          ((deformedTheta hn c' d w).app X) =
      (deformedTheta hn c' d w).app X ≫ ((chartDiagram hn.le d w).derivedTwist (-d) ⋙
        shiftFunctor (DerivedCategory (chartDiagram hn.le d w).Modules) (2 : ℤ)).map
          ((deformedTheta hn c d w).app X) :=
  (congrArg _ (deformedTheta_app_shiftTwist hn c' d w X).symm).trans
    ((deformedTheta hn c' d w).naturality ((deformedTheta hn c d w).app X))

end CautisKamnitzer

end
