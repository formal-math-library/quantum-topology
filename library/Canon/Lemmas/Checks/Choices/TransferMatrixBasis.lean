/-
The transfer matrix written in two bases.
-/
import Canon.QuantumGroup.QuantumAffineTransferMatrix

/-!
# The basis in which a transfer matrix is written is harmless

The image of the twisted transfer matrix of a module over the Borel algebra is written as a matrix
of formal series in a basis of the type 1 module on which it acts. In another basis it is the
conjugate by the constant matrix of the change of basis, so its joint eigenvalues and the question
whether its coefficients commute do not depend on the basis.

* `Checks.map_coeff_transferSeriesMatrix`: the matrix series and the coefficients of the transfer
  matrix.
* `Checks.loweringSeries_eq_of_bases`: a series of operators in two bases.
* `Checks.transferSeriesMatrix_eq_of_bases`: the twisted transfer matrix in two bases.
-/

noncomputable section

namespace Checks

open QuantumGroup QuantumGroup.QuantumAffine
open scoped ModuleCat

variable {I : Type} [Fintype I]

/-- A series of operators written in a second basis is the conjugate, by the constant matrices of
the change of basis, of what it is in the first. -/
theorem loweringSeries_eq_of_bases (C : CartanDatum I) {M : Type*} [AddCommGroup M] [Module ℂ M]
    {D D' : ℕ} (b : Module.Basis (Fin D) ℂ M) (b' : Module.Basis (Fin D') ℂ M)
    (T : (I → ℤ) → Module.End ℂ M) :
    loweringSeries C b' T =
      (b'.toMatrix b).map (MvPowerSeries.C (σ := I)) * loweringSeries C b T *
        (b.toMatrix b').map (MvPowerSeries.C (σ := I)) := by
  refine Matrix.ext fun r c => MvPowerSeries.ext fun n => ?_
  have h := congrFun₂ (basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix b' b b' b
    (T fun j => -∑ i, C.cartan j i * (n i : ℤ))) r c
  rw [LinearMap.toMatrix_apply] at h
  refine h.symm.trans ?_
  simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [MvPowerSeries.coeff_mul_C, MvPowerSeries.coeff_C_mul, LinearMap.toMatrix_apply]
  rfl

/-- **The transfer matrix as a series in the `v_i`.**  If all weights of `V` are of the form
`s ∑ n_i α_i` with `n_i ≥ 0`, the twisted transfer matrix `t_V` has no coefficient of `z^m u^λ` for
any other `λ`, and `transferSeriesMatrix` is the series in `v_i = u^{s α_i}` whose coefficient of
`v^n` is the matrix of the action on `W` of the coefficient of `z^m u^λ`, `λ = s ∑ n_i α_i`. -/
theorem map_coeff_transferSeriesMatrix [DecidableEq I] (C : CartanDatum I) {q : ℂˣ}
    (hq : ¬ IsOfFinOrder q) {h : ℂ} (hh : Complex.exp h = q) (s : ℤˣ)
    (V : ModuleCat.{0} (borel C q))
    (hV : ∀ ω, Borel.weightSpace C q V ω ≠ ⊥ → ∃ n : I →₀ ℕ,
      ω = Borel.weightCharacter C q fun j => (s : ℤ) * ∑ i, C.cartan j i * (n i : ℤ))
    (W : TypeOneModule C q) {D : ℕ} (b : Module.Basis (Fin D) ℂ W) (m : ℕ) :
    (∀ n : I →₀ ℕ, (transferSeriesMatrix C q hh s V hV W b m).map (MvPowerSeries.coeff n) =
      LinearMap.toMatrix b b
        (((transferMatrix C q hh V).coeff m fun j => s * ∑ i, C.cartan j i * (n i : ℤ)).1 W)) ∧
    ∀ y : I → ℤ, (∀ n : I →₀ ℕ, y ≠ fun j => s * ∑ i, C.cartan j i * (n i : ℤ)) →
      ((transferMatrix C q hh V).coeff m y).1 W = 0 := by
  refine ⟨fun n => Matrix.ext fun r c => ?_, fun y hy => ?_⟩
  · rw [LinearMap.toMatrix_apply]
    refine congrArg (fun z => b.repr (transferCoefficient C q hh V W m z (b c)) r) ?_
    exact funext fun j => neg_mul_neg _ _
  · have h0 : weightTrace C q V y = 0 := LinearMap.ext fun x => by
      have : Subsingleton (Borel.weightSpace C q V (Borel.weightCharacter C q y)) := by
        refine Submodule.subsingleton_iff_eq_bot.2 (by_contra fun hne => ?_)
        obtain ⟨n, hn⟩ := hV _ hne
        refine hy n (funext fun i => injective_zpow_iff_not_isOfFinOrder.2 (fun h' => hq
          ((isOfFinOrder_pow.1 h').resolve_right (C.d_pos i).ne')) (congrFun hn i))
      exact (congrArg (LinearMap.trace ℂ _) (Subsingleton.elim _ 0)).trans (map_zero _)
    show twistedTrace C q _ h V W m y = 0
    rw [twistedTrace, h0, show TensorProduct.lift ((LinearMap.lsmul ℂ (Module.End ℂ W)).compl₁₂
      (0 : borel C q →ₗ[ℂ] ℂ) W.loopEnd.toLinearMap) = 0 from TensorProduct.ext' fun x z => by simp,
      LinearMap.zero_apply, zero_mul]

/-- **The twisted transfer matrix in two bases**: the conjugate by the constant matrix of the
change of basis. -/
theorem transferSeriesMatrix_eq_of_bases [DecidableEq I] (C : CartanDatum I) {q : ℂˣ} {h : ℂ}
    (hh : Complex.exp h = q) (s : ℤˣ)
    (V : ModuleCat.{0} (borel C q))
    (hV : ∀ ω, Borel.weightSpace C q V ω ≠ ⊥ → ∃ n : I →₀ ℕ,
      ω = Borel.weightCharacter C q fun j => (s : ℤ) * ∑ i, C.cartan j i * (n i : ℤ))
    (W : TypeOneModule C q) {D D' : ℕ} (b : Module.Basis (Fin D) ℂ W)
    (b' : Module.Basis (Fin D') ℂ W) (m : ℕ) :
    transferSeriesMatrix C q hh s V hV W b' m =
      (b'.toMatrix b).map (MvPowerSeries.C (σ := I)) * transferSeriesMatrix C q hh s V hV W b m *
        (b.toMatrix b').map (MvPowerSeries.C (σ := I)) :=
  loweringSeries_eq_of_bases C b b' _

end Checks

end
