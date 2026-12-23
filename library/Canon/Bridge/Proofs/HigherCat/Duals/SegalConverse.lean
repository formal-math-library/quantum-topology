import Canon.Bridge.Proofs.HigherCat.NFoldConverse
import Canon.Bridge.Proofs.HigherCat.Duals.CellAdjoints
import Canon.Lemmas.HigherCat.DeloopingSegal
import Canon.Lemmas.HigherCat.SegalSpaceIso

/-!
# The Segal condition of deloopings

The delooping of a symmetric monoidal complete n-fold Segal space of the library
`Canon.GammaSpace` is a Segal space in its new direction, as its bar construction is one.

## Main results

* `HigherCat.Bridge.isSegalSpace_direction_deloop`
-/

open CategoryTheory Simplicial Opposite

namespace HigherCat.Bridge

/-- The delooping of a symmetric monoidal complete n-fold Segal space is a Segal space in the
new direction. -/
theorem isSegalSpace_direction_deloop {n : ℕ} {A : Canon.GammaSpace.{0} n}
    (hA : A.IsSymmetricMonoidalCompleteNFoldSegalSpace) (i : Fin (n + 1))
    (l : Canon.MultiSimplex (n + 1)) :
    (Canon.MultiSimplicialSpace.direction A.deloop i l).IsSegalSpace :=
  canon_isSegalSpace <|
    ((((isSymmetricMonoidalComplete_ofGammaSpace hA).1.isNFoldSegal_deloopingSpace
      fun m _ => (hA.isNFold m).isKan _).of_iso (deloopIso A).symm).1 i l)

end HigherCat.Bridge
