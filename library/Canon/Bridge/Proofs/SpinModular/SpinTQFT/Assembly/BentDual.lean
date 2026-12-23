/-
Every spin surface has a bent dual.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Assembly.ChannelData
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.Dual

/-!
# Bent duals of spin surfaces

Every spin surface is paired with the opposite one by bent product cylinders, so the hypothesis of
the channel of the spin theory on duals holds.

## Main results

* `BordismB.ExtendedSpinSurface.hasBentDual`
-/

open CategoryTheory

noncomputable section

namespace BordismB.ExtendedSpinSurface

/-- **Every spin surface has a bent dual.** -/
theorem hasBentDual (S : ExtendedSpinSurface) : S.HasBentDual :=
  exists_exactPairing_reverse S

end BordismB.ExtendedSpinSurface

end
