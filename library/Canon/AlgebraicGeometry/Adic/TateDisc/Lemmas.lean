import Canon.AlgebraicGeometry.Adic.TateDisc

noncomputable section

open scoped NNReal

namespace TateDisc

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]

/-- The pin of `𝒪_K⟨T⟩`: membership is `‖aₙ‖ ≤ 1` for every coefficient. -/
theorem mem_unitBall_iff (f : Disc K) :
    f ∈ unitBall K ↔ ∀ n, ‖PowerSeries.coeff n (toPowerSeries K f)‖ ≤ 1 :=
  Iff.rfl

/-- `T` is `T` as a power series. -/
theorem toPowerSeries_X : toPowerSeries K (X : Disc K) = PowerSeries.X := by
  change MvPowerSeries.rename (finOneEquiv : Fin 1 → Unit)
    (MvPowerSeries.X 0 : MvPowerSeries (Fin 1) K) = _
  rw [MvPowerSeries.rename_X]
  rfl

/-- `T(y) = y`. -/
theorem eval_X (y : K) : eval y (X : Disc K) = y := by
  rw [eval, tsum_eq_single 1 fun n hn => by
    rw [toPowerSeries_X, PowerSeries.coeff_X, if_neg hn, zero_mul]]
  rw [toPowerSeries_X, PowerSeries.coeff_X, if_pos rfl, one_mul, pow_one]

/-- `evalRingHom` is `eval`. -/
theorem evalRingHom_apply [CompleteSpace K] (y : K) (hy : ‖y‖ ≤ 1) (f : Disc K) :
    evalRingHom K y hy f = eval y f :=
  rfl

/-- `|f(x_r)| ≤ 1` on `𝒪_K⟨T⟩`. -/
theorem gp_le_one_of_mem {x : K} (hx : ‖x‖ ≤ 1) {r : ℝ≥0} (hr : r ≤ 1) {f : Disc K}
    (hf : f ∈ unitBall K) : gp K x r f ≤ 1 :=
  gp_le hx hr f fun n => by
    rw [← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one]
    exact hf n

end TateDisc
