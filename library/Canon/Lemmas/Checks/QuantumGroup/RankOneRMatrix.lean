/-
The universal R-matrix of quantum `sl₂` as a power series.
-/
import Canon.Lemmas.QuantumGroup.QuantumWeyl.MultiplicativeFormula
import Canon.Lemmas.RootSystem.RankOne
import Canon.Lemmas.RootSystem.RankOneWord
import Canon.QuantumGroup.UhMultiplicativeRMatrix

/-!
# The universal R-matrix of quantum `sl₂`

Jackson and Kerler write the universal R-matrix of quantum `sl₂` over the power series in `ħ` as
`e^{ħ (H ⊗ H) / 2}` times a series in the `E^n ⊗ F^n`. This file proves that this series converges
and that the product is a universal R-matrix for `QuantumGroup.UhB.drinfeldJimboComul`.

## Main results

* `Checks.RankOneRMatrix.hasSum_series`: the series converges.
* `Checks.RankOneRMatrix.isUniversalRMatrix`: the product is a universal R-matrix.
-/

open PowerSeries QuantumGroup QuantumGroup.UhB

noncomputable section

namespace Checks.RankOneRMatrix

variable (k : Type*) [CommRing k] [Algebra ℚ k]

/-- The term `q^(n(n-1)/2) (q - q⁻¹)^n / [n]! E^n ⊗ F^n` for `q = e^ħ`. -/
def term (n : ℕ) : Hadic.completedTensor k (UhB k (.typeA 1) 1) (UhB k (.typeA 1) 1) :=
  ((q k 1 : k⟦X⟧) ^ (n * (n - 1) / 2) * ((q k 1 : k⟦X⟧) - ((q k 1)⁻¹ : (k⟦X⟧)ˣ)) ^ n *
    Ring.inverse (qFactorial (q k 1) n)) •
      Hadic.tmul k (E k (.typeA 1) 1 0 ^ n) (F k (.typeA 1) 1 0 ^ n)

/-- The terms of the series are those of the library's quantum exponential of `(q - q⁻¹) E ⊗ F` with
the parameter `q ^ (-2)`. -/
theorem term_eq (n : ℕ) : term k n =
    Hadic.qExpTerm k (((q k 1 ^ (CartanDatum.typeA 1).d 0) ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧)
      ((((q k 1 ^ (CartanDatum.typeA 1).d 0 : k⟦X⟧ˣ) : k⟦X⟧) -
        (((q k 1 ^ (CartanDatum.typeA 1).d 0)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) •
        Hadic.tmul k (E k (.typeA 1) 1 0) (F k (.typeA 1) 1 0)) n := by
  have h : Hadic.tmul k (E k (.typeA 1) 1 0) (F k (.typeA 1) 1 0) ^ n =
      Hadic.tmul k (E k (.typeA 1) 1 0 ^ n) (F k (.typeA 1) 1 0 ^ n) := by
    induction n with
    | zero => rw [pow_zero, pow_zero, pow_zero, ← Hadic.inl_apply, map_one]
    | succ n ih => rw [pow_succ, ih, Hadic.tmul_mul_tmul, pow_succ, pow_succ]
  rw [qExpTerm_zpow_neg_two, show (CartanDatum.typeA 1).d 0 = 1 from rfl, pow_one, smul_pow,
    smul_smul, h, term, zpow_natCast, Units.val_pow_eq_pow_val, Nat.choose_two_right,
    mul_right_comm]

/-- The series of the terms `q^(n(n-1)/2) (q - q⁻¹)^n / [n]! E^n ⊗ F^n` converges. -/
theorem hasSum_series : Hadic.HasSum k (term k) (Hadic.tsum k (term k)) := by
  rw [funext (term_eq k), ← Hadic.qExp_eq_tsum]
  exact Hadic.hasSum_qExp k _ (exists_q_pow_sub_inv_smul_eq k 1 _ _)

/-- The product of `e^{ħ (H ⊗ H) / 2}` with the sum of this series is a universal R-matrix for the
coproduct with `Δ E = E ⊗ e^{ħ H} + 1 ⊗ E`. -/
theorem isUniversalRMatrix : Hadic.IsUniversalRMatrix k (drinfeldJimboComul k (.typeA 1) 1)
    (Hadic.exp k ((X * PowerSeries.C (algebraMap ℚ k 2⁻¹) : k⟦X⟧) •
      Hadic.tmul k (H k (.typeA 1) 1 0) (H k (.typeA 1) 1 0)) * Hadic.tsum k (term k)) := by
  have hC := CartanDatum.isFiniteType_fin_one (.typeA 1)
  obtain ⟨t, ht⟩ : ∃ t : k⟦X⟧, t = PowerSeries.C 1 := ⟨_, rfl⟩
  have h1 : t = 1 := ht.trans (map_one _)
  have h := isUniversalRMatrix_completedTensorComm_rMatrixOp k (.typeA 1) hC (c := 1) isUnit_one
    ((CartanDatum.typeA 1).isLongestWord_singleton 0)
  rw [← ht, h1, ← drinfeldJimboComul_eq, completedTensorComm_rMatrixOp] at h
  have hE : posRootVector k (.typeA 1) 1 [0] ⟨0, Nat.succ_pos _⟩ = E k (.typeA 1) 1 0 :=
    rootVectorE_cons_zero _ _ _ _ _ _ 0 []
  have hF : negRootVector k (.typeA 1) 1 [0] ⟨0, Nat.succ_pos _⟩ = F k (.typeA 1) 1 0 :=
    rootVectorF_cons_zero _ _ _ _ _ _ 0 []
  have hD : (diagonalPart k (.typeA 1) 1 hC).val =
      Hadic.exp k ((X * PowerSeries.C (algebraMap ℚ k 2⁻¹) : k⟦X⟧) •
        Hadic.tmul k (H k (.typeA 1) 1 0) (H k (.typeA 1) 1 0)) := by
    have hc : ((CartanDatum.typeA 1).d 0 : ℚ) * rMatrix.invPairing (.typeA 1) 0 0 *
        (CartanDatum.typeA 1).d 0 = 2⁻¹ := by
      rw [rMatrix.invPairing, Matrix.inv_subsingleton, Matrix.diagonal_apply_eq,
        Ring.inverse_eq_inv', Matrix.of_apply, CartanDatum.pairing, CartanDatum.cartan_diag,
        show (CartanDatum.typeA 1).d 0 = 1 from rfl]
      norm_num
    change Hadic.exp k _ = _
    rw [Fintype.sum_subsingleton _ 0, Fintype.sum_subsingleton _ 0, hc, mul_one, mul_smul]
  rw [funext (term_eq k), ← Hadic.qExp_eq_tsum, ← hD, ← hE, ← hF]
  simpa using h

end Checks.RankOneRMatrix
