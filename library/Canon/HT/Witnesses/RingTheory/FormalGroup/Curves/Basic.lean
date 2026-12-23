import Canon.RingTheory.FormalGroup.Curves.Basic
import Mathlib.RingTheory.MvPowerSeries.Evaluation

noncomputable section

open MvPowerSeries MvPowerSeries.WithPiTopology

namespace HT.Witnesses.RingTheory.FormalGroup.Curves.Basic

variable (n : ℕ)

/-- The discrete uniform structure on `ℤ[t]/(t^{n+1})`. -/
local instance : UniformSpace (TruncatedPolynomial ℤ n) := ⊥

/-- The topology on `ℤ[t]/(t^{n+1})` is discrete. -/
local instance : DiscreteTopology (TruncatedPolynomial ℤ n) := ⟨rfl⟩

/-- The class of `t` in `ℤ[t]/(t^{n+1})`. -/
abbrev truncT : TruncatedPolynomial ℤ n := Ideal.Quotient.mk _ Polynomial.X

/-- `t` is nilpotent in `ℤ[t]/(t^{n+1})`, so `X ↦ t` can be evaluated on `ℤ⟦X⟧`. -/
theorem hasEval_truncT : HasEval (fun _ : Fin 1 ↦ truncT n) where
  hpow _ := IsNilpotent.isTopologicallyNilpotent
    ⟨n + 1, by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span rfl⟩
  tendsto_zero := by rw [Filter.cofinite_eq_bot]; exact Filter.tendsto_bot

/-- The standard curve of order `n` of a one-dimensional formal group law `F` over `ℤ`:
`φ : R(F) = ℤ⟦X⟧ → ℤ[t]/(t^{n+1})`, `X ↦ t`, i.e. `f(X) ↦ f(t) mod t^{n+1}`.
See more: Hazewinkel, Formal Groups and Applications, (38.1.5). -/
def standardCurveOfOrder :
    CurveOfOrder (MvPowerSeries (Fin 1) ℤ) MvFormalGroup.contraCounit n where
  toAlgHom := aeval (hasEval_truncT n)
  continuous_toAlgHom := continuous_aeval _
  counit_comp := by
    have h₁ : Continuous ((TruncatedPolynomial.counit ℤ n).comp (aeval (hasEval_truncT n))) := by
      rw [AlgHom.coe_comp]
      exact continuous_of_discreteTopology.comp (continuous_aeval _)
    have h₂ : Continuous (MvFormalGroup.contraCounit : MvPowerSeries (Fin 1) ℤ →ₐ[ℤ] ℤ) :=
      continuous_constantCoeff ℤ
    rw [← aeval_unique h₁, ← aeval_unique h₂]
    congr 1
    funext s
    simp [coe_aeval, eval₂_X, TruncatedPolynomial.counit, MvFormalGroup.contraCounit]

/-- The standard curve of order `n` sends `X` to `t`, which is nonzero in `ℤ[t]/(t^{n+1})` for
`n ≥ 1`. -/
theorem standardCurveOfOrder_X :
    (standardCurveOfOrder n).toAlgHom (X 0) = truncT n := by
  simp [standardCurveOfOrder, coe_aeval, eval₂_X]

/-- `t ≠ 0` in `ℤ[t]/(t^{n+1})` for `n ≥ 1`: the standard curve of order `n` is not the trivial
curve. -/
theorem truncT_ne_zero (hn : 1 ≤ n) : truncT n ≠ 0 := by
  rw [Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]
  intro h
  simpa using h 1 (by omega)

/-- The standard curve of order `2` of a one-dimensional formal group law over `ℤ`,
`ℤ⟦X⟧ → ℤ[t]/(t³)`, `X ↦ t`.
See more: Hazewinkel, Formal Groups and Applications, (38.1.5). -/
def curveOrd2 :
    CurveOfOrder (MvPowerSeries (Fin 1) ℤ) MvFormalGroup.contraCounit 2 :=
  standardCurveOfOrder 2

end HT.Witnesses.RingTheory.FormalGroup.Curves.Basic
