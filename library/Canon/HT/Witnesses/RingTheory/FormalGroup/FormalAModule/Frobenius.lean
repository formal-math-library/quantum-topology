import Canon.RingTheory.FormalGroup.FormalAModule.Frobenius
import Canon.RingTheory.FormalGroup.FormalAModule.Frobenius.Sanity

noncomputable section

open MvPowerSeries

namespace HT.Witnesses.RingTheory.FormalGroup.FormalAModule.Frobenius

/-- The additive formal `ℤ`-module `Ĝ_a²` over `ℚ`: `F(X, Y) = X + Y`, `ρ_F(a)(X) = aX`.
Catalogue: ht-def-formal-a-module. -/
def additiveIntRatTwo : MvFormalAModule ℤ ℚ 2 :=
  FormalAModule.FrobeniusSanity.additiveModule ℤ ℚ 2

/-- The law of `additiveIntRatTwo` is the additive law `X + Y`. -/
theorem additiveIntRatTwo_law : additiveIntRatTwo.law = MvFormalGroup.additive ℚ 2 := rfl

/-- `ρ_F(a)(X)_i = a X_i` in `additiveIntRatTwo`. -/
theorem additiveIntRatTwo_smul (a : ℤ) (i : Fin 2) :
    additiveIntRatTwo.smul a i = (a : ℚ) • X i := by
  simp [additiveIntRatTwo, FormalAModule.FrobeniusSanity.additiveModule]

end HT.Witnesses.RingTheory.FormalGroup.FormalAModule.Frobenius

