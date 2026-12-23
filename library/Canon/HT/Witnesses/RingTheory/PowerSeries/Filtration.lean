import Canon.RingTheory.PowerSeries.Filtration
import Canon.RingTheory.PowerSeries.Filtration.Sanity

noncomputable section

open PowerSeries

namespace HT.Witnesses.RingTheory.PowerSeries.Filtration

/-- The `X`-adic order filtration `v f = order f` on `ℚ⟦X⟧` (Hazewinkel (A.2.4)); on the local
ring `ℚ⟦X⟧` it is the `m`-adic filtration of (A.2.8). -/
def ratOrder : RingFiltration ℚ⟦X⟧ where
  toFun := order
  map_zero' := order_zero
  exists_ne_top' := ⟨1, by simp⟩
  min_le_map_sub' a b := by simpa [sub_eq_add_neg] using min_order_le_order_add a (-b)
  add_le_map_mul' := le_order_mul

/-- The witness is the `m`-adic filtration: its ideal `I_n` is `mⁿ` for the maximal ideal `m`
of `ℚ⟦X⟧`. -/
theorem ratOrder_ideal_eq_maximalIdeal_pow (n : ℕ) :
    ratOrder.ideal n = IsLocalRing.maximalIdeal ℚ⟦X⟧ ^ n :=
  RingFiltration.orderFiltration_ideal_eq_maximalIdeal_pow ℚ n

/-- The witness is non-trivial: `v X = 1`. -/
theorem ratOrder_X : ratOrder (X : ℚ⟦X⟧) = 1 := order_X

end HT.Witnesses.RingTheory.PowerSeries.Filtration

