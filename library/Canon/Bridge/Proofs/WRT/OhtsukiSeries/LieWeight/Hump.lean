/-
The normalising element as the final integral of the hump.
-/
import Canon.LMO.Invariant
import Canon.Lemmas.Kontsevich.FramedHump
import Canon.Lemmas.Kontsevich.RationalReduction

/-!
# The element `ν` and the hump

The element joined to every component by the modified integral is the final framed integral of
the hump with framing zero, so its weights are those of the unknot.

## Main results

* `LMO.nu_eq_finalFramedIntegral_hump`
-/

open scoped Manifold

noncomputable section

namespace LMO

open Kontsevich

/-- The element `ν` is the final framed integral of the hump with framing zero. -/
theorem nu_eq_finalFramedIntegral_hump :
    modifiedIntegral.nu = finalFramedIntegral hump 0 := by
  rw [finalFramedIntegral, show List.finRange 1 = [0] from rfl, List.foldr_cons, List.foldr_nil,
    finalIntegral.numMaxima_hump, ← ChordDiagram.Space.Completed.mul_eq_connectedSum,
    modifiedIntegral.nu, pow_two, mul_assoc,
    Ring.inverse_mul_cancel _ isUnit_framedIntegral_hump, mul_one]

end LMO

end
