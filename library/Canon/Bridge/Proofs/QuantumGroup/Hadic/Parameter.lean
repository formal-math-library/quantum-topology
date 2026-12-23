import Canon.Bridge.Proofs.QuantumGroup.QNumber
import Canon.Lemmas.QuantumGroup.HadicBraidingSeries
import Canon.Other.Proofs.Lemmas.QuantumGroup.QBinomial
import Canon.Other.Proofs.QuantumGroup.FormalParameter
import Canon.Other.Proofs.QuantumGroup.Serre
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# The parameters and quantum numbers of the two h-adic quantum groups

The series `q ^ c` of `QuantumGroup.hadicPow` is the formal exponential of the other part of the library, and
the two parts of the library have the same quantum Serre elements.
-/

noncomputable section

open PowerSeries

namespace Bridge.HadicWeight

/-- The series `q ^ c` is the formal exponential `exp (c ħ)`. -/
theorem hadicPow_eq (c : ℂ) : QuantumGroup.hadicPow c = Canon.QuantumGroup.formalExp c :=
  Units.ext rfl

/-- Natural powers of the formal exponential. -/
theorem formalExp_pow (c : ℂ) (n : ℕ) :
    Canon.QuantumGroup.formalExp c ^ n = QuantumGroup.hadicPow (c * n) := by
  rw [mul_comm, QuantumGroup.hadicPow_nat_mul, hadicPow_eq]

/-- Integral powers of the formal exponential. -/
theorem formalExp_pow_zpow (c : ℂ) (n : ℕ) (m : ℤ) :
    (Canon.QuantumGroup.formalExp c ^ n) ^ m = QuantumGroup.hadicPow (c * n * m) := by
  rw [formalExp_pow, mul_comm (c * n) (m : ℂ), QuantumGroup.hadicPow_int_mul]

/-- The linear coefficient of `exp (c ħ)` is `c`. -/
theorem coeff_one_hadicPow (c : ℂ) :
    coeff 1 (QuantumGroup.hadicPow c : ℂ⟦X⟧) = c := by
  change coeff 1 (rescale c (exp ℂ)) = c
  rw [coeff_rescale, coeff_exp]
  simp

/-- For `c ≠ 0` the difference `exp (c ħ) - exp (-c ħ)` is not zero. -/
theorem hadicPow_sub_neg_ne_zero {c : ℂ} (hc : c ≠ 0) :
    (QuantumGroup.hadicPow c : ℂ⟦X⟧) - (QuantumGroup.hadicPow (-c) : ℂ⟦X⟧) ≠ 0 := by
  intro h
  have h1 := congrArg (coeff 1) h
  rw [map_sub, coeff_one_hadicPow, coeff_one_hadicPow, map_zero] at h1
  exact hc (by linear_combination h1 / 2)

/-- For `c ≠ 0` the formal exponential is no root of unity. -/
theorem formalExp_pow_ne_one {c : ℂ} (hc : c ≠ 0) (n : ℕ) (hn : 0 < n) :
    Canon.QuantumGroup.formalExp c ^ n ≠ 1 := by
  intro h
  rw [formalExp_pow] at h
  have h1 := congrArg (fun u : ℂ⟦X⟧ˣ => coeff 1 (u : ℂ⟦X⟧)) h
  simp only [coeff_one_hadicPow, Units.val_one, coeff_one, if_neg one_ne_zero] at h1
  exact mul_ne_zero hc (Nat.cast_ne_zero.2 hn.ne') h1

/-- The formal exponential has constant term one. -/
theorem constantCoeff_formalExp (c : ℂ) :
    constantCoeff (Canon.QuantumGroup.formalExp c : ℂ⟦X⟧) = 1 := by
  rw [← hadicPow_eq]
  exact QuantumGroup.constantCoeff_coe_hadicPow c

/-- The formal exponential reduces to one in the residue field. -/
theorem residue_formalExp (c : ℂ) :
    IsLocalRing.residue ℂ⟦X⟧ (Canon.QuantumGroup.formalExp c : ℂ⟦X⟧) = 1 := by
  rw [← map_one (IsLocalRing.residue ℂ⟦X⟧), ← sub_eq_zero, ← map_sub,
    IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    PowerSeries.isUnit_iff_constantCoeff, map_sub, constantCoeff_formalExp, map_one, sub_self,
    isUnit_zero_iff]
  exact zero_ne_one

/-- The residue field of the formal power series has characteristic zero. -/
theorem charZero_residueField : CharZero (IsLocalRing.ResidueField ℂ⟦X⟧) :=
  charZero_of_injective_ringHom ((IsLocalRing.residue ℂ⟦X⟧).comp PowerSeries.C).injective

variable {R : Type*} [CommRing R] (v : Rˣ)

/-- The two parts of the library have the same quantum Serre elements. -/
theorem quantumSerre_eq {I : Type*} (D : Canon.CartanDatum I) {A : Type*} [Ring A] [Algebra R A]
    (x : I → A) (i j : I) :
    D.quantumSerre v x i j =
      QuantumGroup.qSerre R (v ^ D.d i) (1 - D.a i j).toNat (x i) (x j) := by
  simp only [Canon.CartanDatum.quantumSerre, QuantumGroup.qSerre, QuantumGroup.otherQBinom_eq]

/-- `(v - v⁻¹) [n] = v ^ n - v ^ (-n)` for every integer `n`. -/
theorem sub_inv_mul_qInt (n : ℤ) :
    ((v : R) - ((v⁻¹ : Rˣ) : R)) * Canon.qInt v n =
      ((v ^ n : Rˣ) : R) - ((v ^ (-n) : Rˣ) : R) := by
  rcases n.eq_nat_or_neg with ⟨m, rfl | rfl⟩
  · rw [Canon.qInt_natCast, Canon.sub_inv_mul_qNat]
  · rw [Canon.qInt_neg, Canon.qInt_natCast, mul_neg, Canon.sub_inv_mul_qNat, neg_sub, neg_neg]

end Bridge.HadicWeight
