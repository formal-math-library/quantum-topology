import Canon.Braid.OrthoschemeComplex
import Canon.Lemmas.Braid.DualSummit

/-!
# The prefix order and division in the dual braid monoid

The monoid presented by the band generators embeds in the braid group.  On its elements the prefix
order of the dual structure is division on the left.

## Main results

* `Braid.dualPrefixLE_toBraidGroup_iff`
-/

namespace Braid

/-- **On the dual braid monoid the prefix order is left division.** -/
theorem dualPrefixLE_toBraidGroup_iff {n : ℕ} {x y : BandMonoid n} :
    dualPrefixLE (BandMonoid.toBraidGroup n x) (BandMonoid.toBraidGroup n y) ↔ x ∣ y := by
  rw [dualPrefixLE, ← BandMonoid.mrange_toBraidGroup]
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z, BandMonoid.toBraidGroup_injective n (by rw [map_mul, hz, mul_inv_cancel_left])⟩
  · rintro ⟨z, rfl⟩
    exact ⟨z, by rw [map_mul, inv_mul_cancel_left]⟩

end Braid
