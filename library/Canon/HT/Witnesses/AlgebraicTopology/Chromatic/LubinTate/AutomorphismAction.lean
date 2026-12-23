import Canon.AlgebraicTopology.Chromatic.LubinTate.AutomorphismAction

noncomputable section

open CategoryTheory IsLocalRing FormalGroup

namespace HT.Witnesses.AlgebraicTopology.Chromatic.LubinTate.AutomorphismAction

section Model

/-- `[m]_{𝔾ₘ}(x) = (1 + x)^m - 1`. -/
theorem nSeries_gm {R : Type*} [CommRing R] (m : ℕ) :
    (𝔾ₘ : FormalGroup R).nSeries m = (1 + PowerSeries.X) ^ m - 1 := by
  induction m with
  | zero => simp [nSeries]
  | succ m ih =>
    have h0 : PowerSeries.constantCoeff ((𝔾ₘ : FormalGroup R).nSeries m) = 0 := by
      rw [ih, map_sub, map_pow, map_add, map_one, PowerSeries.constantCoeff_X, _root_.add_zero,
        one_pow, sub_self]
    have ha : MvPowerSeries.HasSubst ![(𝔾ₘ : FormalGroup R).nSeries m, PowerSeries.X] :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by
        fin_cases i
        · exact h0
        · exact PowerSeries.constantCoeff_X
    show MvPowerSeries.subst ![(𝔾ₘ : FormalGroup R).nSeries m, PowerSeries.X]
      (𝔾ₘ : FormalGroup R).toPowerSeries = _
    rw [𝔾ₘ_toPowerSeries, MvPowerSeries.subst_add ha, MvPowerSeries.subst_add ha,
      MvPowerSeries.subst_mul ha, MvPowerSeries.subst_X ha, MvPowerSeries.subst_X ha]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ih]
    ring

/-- `𝔾̂ₘ` over `𝔽₂` has height `1`, since `[2](x) = x²`. -/
theorem gm_hasHeight_one_zmod_two : (𝔾ₘ : FormalGroup (ZMod 2)).HasHeight 2 1 := by
  have h : (𝔾ₘ : FormalGroup (ZMod 2)).nSeries 2 = PowerSeries.X ^ 2 := by
    rw [nSeries_gm]
    have h2 : (2 : PowerSeries (ZMod 2)) = 0 := by
      rw [← map_ofNat PowerSeries.C 2, show (2 : ZMod 2) = 0 from rfl, map_zero]
    linear_combination (PowerSeries.X : PowerSeries (ZMod 2)) * h2
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · rw [h, PowerSeries.coeff_X_pow, if_neg (by omega)]
  · rw [h, pow_one, PowerSeries.coeff_X_pow_self]
    exact isUnit_one

/-- The object `(𝔽₂, 𝔾̂ₘ)` of Rezk's `FG` (`p = 2`, height `1`): the multiplicative formal
group law `x + y + xy` over the perfect field `𝔽₂`. -/
def gmTwo : FG.{0} 2 1 where
  k := ZMod 2
  Γ := ⟨𝔾ₘ⟩
  hasHeight := gm_hasHeight_one_zmod_two

end Model

end HT.Witnesses.AlgebraicTopology.Chromatic.LubinTate.AutomorphismAction
