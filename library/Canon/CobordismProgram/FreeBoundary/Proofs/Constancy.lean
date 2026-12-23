import Canon.CobordismProgram.DomainWall.Proofs.Constancy
import Canon.CobordismProgram.FreeBoundary
import Canon.CobordismProgram.Powers.Proofs.Retracts
import Canon.CobordismProgram.Retract.Proofs.Double.Homotopy

/-!
# The theories with free boundary form an `∞`-groupoid

The framed bordisms with free boundary are a retract, up to a natural homotopy, of those with a
domain wall: doubling followed by the positive part is homotopic to the identity. So the
symmetric monoidal functors out of them are essentially constant as well.

## Main results

* `CobordismProgram.isEssentiallyConstant_symmMonoidalFun_freeBoundaryBord`
-/

open CategoryTheory HigherCat

noncomputable section

namespace CobordismProgram

/-- **The theories with free boundary form an `∞`-groupoid.** -/
theorem isEssentiallyConstant_symmMonoidalFun_freeBoundaryBord (n : ℕ)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)) (hC : IsSymmetricMonoidalComplete C) :
    IsEssentiallyConstant (symmMonoidalFun (freeBoundaryBord n) C) :=
  Powers.isEssentiallyConstant_symmMonoidalFun_of_retract
    (A := HigherBord.PBordFrBdryGamma n (n + 1)) (Retract.double n (n + 1))
    (PBordFrWallGamma.plusPart n (n + 1)) (Retract.doublePairing n (n + 1))
    Retract.doublePairing_map Retract.doublePairing_app Retract.doublePairing_zero
    Retract.doublePairing_one
    (Wall.isEssentiallyConstant_symmMonoidalFun_pBordFrWallGamma n C hC)

end CobordismProgram
