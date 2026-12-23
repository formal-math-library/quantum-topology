import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Reindex
import Canon.Lemmas.CobordismLow.DimensionOne.FullyDualizable

/-!
# Targets with their noninvertible 2-morphisms discarded

The slices of regular surfaces take values in the truncation of the target.  Its bar construction
has the 1-morphisms and 2-morphisms of that of the target, so when the target has duals every
object of the truncation is dualizable.

## Main results

* `CobordismLow.Slices.isDualizable_truncation`
-/

open CategoryTheory Simplicial Opposite HigherCat NUpleSimplicialSpace

namespace CobordismLow.Slices

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- The bar construction of the truncation has the same 1-morphisms and 2-morphisms. -/
theorem cells_one_truncation (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) :
    (deloopingSpace (C ⋙ truncation 1 1)).cells 1 = (deloopingSpace C).cells 1 := by
  show Functor.curry.obj ((prodOpEquiv SimplexCategory).inverse ⋙
      ((cellIndexFunctor 1 2 ⋙ unconsFunctor 1) ⋙ (𝟭 _).prod (appendZeroFunctor 1 1)).op ⋙
        (prodOpEquiv SimplexCategory).functor ⋙
          Functor.uncurry.obj (SegalGamma.ofSimplex ⋙ C)) = _
  rw [show (cellIndexFunctor 1 2 ⋙ unconsFunctor 1) ⋙ (𝟭 _).prod (appendZeroFunctor 1 1) =
      cellIndexFunctor 1 3 ⋙ unconsFunctor 2 from
    congrArg (Functor.prod' (cellIndexFunctor 1 2 ⋙ Pi.eval _ 0))
      (Functor.pi_ext
        (cellIndexFunctor 1 2 ⋙ unconsFunctor 1 ⋙
          CategoryTheory.Prod.snd _ _ ⋙ appendZeroFunctor 1 1)
        (cellIndexFunctor 1 3 ⋙ unconsFunctor 2 ⋙ CategoryTheory.Prod.snd _ _)
        (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))]
  rfl

/-- In the truncation of a target with duals every object is dualizable. -/
theorem isDualizable_truncation (hC : IsSymmetricMonoidalComplete C) (hd : HasDuals C)
    (x : ((C ⋙ truncation 1 1).obj (1 : ℕ)).Obj) :
    IsDualizable (isSymmetricMonoidalComplete_truncation hC).1 x := by
  refine (DualLink.hasDuals_iff_forall_isDualizable _).1
    ⟨?_, fun j hj hj' ↦ absurd hj' (by omega)⟩ x
  have h := hd.1
  unfold AdmitsAdjoints at h ⊢
  rw [cells_one_truncation]
  exact h

end CobordismLow.Slices
