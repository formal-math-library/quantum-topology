import Canon.Bridge.Proofs.HigherCat.PointedMorita.Joint.MoritaReversals
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.AlgRowsSegal
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Transfer.Cubes
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Transfer.Reduction
import Canon.HigherCat.PointedMorita.Statements

/-!
# The pointed Morita category is dualizable

Proof of the statement of `Canon.HigherCat.PointedMorita.Statements`.
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat

namespace HigherCat

attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver in
/-- The pointed Morita category of algebras with `n` compatible multiplications exists and is
`n`-dualizable.

Route: the source quotes the theorem from Gwilliam and Scheimbauer (Duals and adjoints in the
factorization higher Morita category), who get it from the geometry of factorization algebras on
cubes, and Lurie (On the classification of topological field theories, Claim 4.1.14) for `n = 1`,
where the dual is the opposite algebra. The proof here departs from them, as the Morita category is
Haugseng's, of composite algebras over multisimplices. Existence is
`HigherCat.exists_isPointedMoritaGamma_of_algRows`, from the composite algebras in compatible rows
of pointed objects (`HigherCat.Bridge.exists_isAlgRows_isNUpleSegal`) and completion. The pointings
play no part in the adjoints:
`HigherCat.Bridge.isKDualizable_of_isPointedMoritaGamma_of_moritaGamma` reduces them to the diagrams
of composite algebras of symmetric monoidal quasicategories with good relative tensor products.
There algebras have their opposites as duals
(`HigherCat.Bridge.admitsAdjointCells_deloopingSpace_moritaGamma`, the snakes being composite by
`HigherCat.Bridge.hasCompositeZigzags`), and adjoints in higher degree are found in the homotopy
fibres over the boundaries of cubes
(`HigherCat.Bridge.admitsAdjointCells_underlyingSegal_moritaGamma_of_cubes`,
`HigherCat.Bridge.admitsAdjointCells_fibre_cube`), which by
`HigherCat.Bridge.hasDiagonalAdjoints_glueSndSpace` need only adjoints for two directions of
algebras of a shape: the evaluation and coevaluation squares of an algebra with two multiplications
are restrictions of its algebra on little discs (`Canon.EnAlgebra.exists_restrictsTo`, Dunn's
additivity), and the adjoint of a bimodule is composed from them
(`HigherCat.GammaFibred.hasLeftAdjointChains_gammaGround`). -/
theorem isKDualizable_of_isPointedMoritaGamma_proved (n : ℕ) (hn : 1 ≤ n) (m : ℕ)
    (S : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + m)) (hS : IsSymmetricMonoidalComplete S)
    (hK : IsCompatibleWithColimitsGamma (nerve (DeltaCat.{u} 1)ᵒᵖ) S) :
    (∃ Alg : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m), IsPointedMoritaGamma S n Alg) ∧
      ∀ Alg : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m), IsPointedMoritaGamma S n Alg →
        IsSymmetricMonoidalComplete Alg ∧ IsKDualizable n Alg ∧
          ∀ x : (Alg.obj (1 : ℕ)).Obj, IsKDualizableObject n Alg x :=
  Bridge.exists_and_forall_isPointedMoritaGamma_of_cubes hn S hK
    (fun _ _ _ _ _ h hU hc => Bridge.exists_isAlgRows_isNUpleSegal hn hS h hU hc)
    (fun T hT r k _ hk => Bridge.admitsAdjointCells_fibre_cube T (hT 1)
      (fun p ι _ e => Bridge.hasDiagonalAdjoints_glueSndSpace T p ι (hT 1) e) r k hk)

end HigherCat
