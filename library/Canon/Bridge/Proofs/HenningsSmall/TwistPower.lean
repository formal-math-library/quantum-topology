import Canon.Bridge.Proofs.HenningsSmall.SmallValues
import Canon.Bridge.Proofs.HenningsSmall.State
import Canon.Bridge.Proofs.Hopf.Ribbon

/-!
# The beads of framings by `±ℓ` are unipotent

In `u_ζ(sl₂)` the beads `v^(∓ℓ)` of the changes `±ℓ` of a framing differ from `1` by elements that
square to zero, which makes the values of full twists polynomial in their multiple of `ℓ`.

## Main results

* `QuantumGroup.SmallSlTwo.frameBead_order_sub_one_sq`.
-/

noncomputable section

open HenningsSmall

namespace QuantumGroup.SmallSlTwo

variable {k : Type*} [Field k] {ζ : kˣ} {ℓ : ℕ} [NeZero ℓ]
  [Fact (Odd ℓ)] [Fact (IsPrimitiveRoot (ζ : k) ℓ)]

/-- `(v^(∓ℓ) - 1)² = 0` for the beads of the changes `±ℓ` of a framing. -/
theorem frameBead_order_sub_one_sq (hℓ : 3 ≤ ℓ) :
    (frameBead (isRibbonElement ζ ℓ).toOther (ℓ : ℤ) - 1) ^ 2 = 0 ∧
      (frameBead (isRibbonElement ζ ℓ).toOther (-(ℓ : ℤ)) - 1) ^ 2 = 0 := by
  have h := zpow_order_sub_one_mul_self (ζ := ζ) hℓ
  set w := (isRibbonElement ζ ℓ).toOther.isUnit.unit
  have hw : (w : SmallSlTwo ζ ℓ) = ribbonElement ζ ℓ := IsUnit.unit_spec _
  have hn : ((w⁻¹ : (SmallSlTwo ζ ℓ)ˣ) : SmallSlTwo ζ ℓ) = Ring.inverse (ribbonElement ζ ℓ) := by
    rw [← hw, Ring.inverse_unit]
  constructor
  · rw [frameBead, zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val, hn, sq]
    exact h.2
  · rw [frameBead, neg_neg, zpow_natCast, Units.val_pow_eq_pow_val, hw, sq]
    exact h.1

end QuantumGroup.SmallSlTwo

end
