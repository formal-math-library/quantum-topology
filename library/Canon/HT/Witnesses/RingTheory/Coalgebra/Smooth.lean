import Canon.RingTheory.Coalgebra.Smooth
import Canon.RingTheory.Coalgebra.Smooth.Sanity

namespace HT.Witnesses.RingTheory.Coalgebra.Smooth

/-- `Γ*_ℤ(ℤ)` with its comultiplication and counit is a divided power coalgebra. -/
example : DividedPowerCoalgebra.IsComulCounit ℤ ℤ (dividedPowerComul ℤ) (dividedPowerCounit ℤ) :=
  DividedPowerCoalgebra.isComulCounit_int

end HT.Witnesses.RingTheory.Coalgebra.Smooth

