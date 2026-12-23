import Canon.NumberTheory.LocalField.DivisionAlgebra
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

noncomputable section

open Module WithZero IsLocalRing

namespace HT.Witnesses.NumberTheory.LocalField.DivisionAlgebra

variable {p : ℕ} [hp : Fact p.Prime]

theorem mulValuation_of_ne_zero {x : ℚ_[p]} (hx : x ≠ 0) :
    Padic.mulValuation x = exp (-x.valuation) := by
  simp [hx]

theorem mulValuation_le_one_iff (x : ℚ_[p]) : Padic.mulValuation x ≤ 1 ↔ ‖x‖ ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [Padic.norm_le_one_iff_val_nonneg]
    rw [mulValuation_of_ne_zero hx, ← exp_zero, exp_le_exp]
    omega

theorem mulValuation_lt_one_iff (x : ℚ_[p]) : Padic.mulValuation x < 1 ↔ ‖x‖ < 1 := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [Padic.norm_eq_zpow_neg_valuation hx]
    have h1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
    rw [zpow_lt_one_iff_right₀ h1, mulValuation_of_ne_zero hx, ← exp_zero, exp_lt_exp]

/-- The ring of integers of `Padic.mulValuation` is `ℤ_p`. -/
def valuationSubringEquiv :
    (Padic.mulValuation (p := p)).valuationSubring ≃+* ℤ_[p] :=
  RingEquiv.subringCongr (s := (Padic.mulValuation (p := p)).valuationSubring.toSubring)
    (t := PadicInt.subring p) (by ext x; exact mulValuation_le_one_iff x)

theorem natCard_residueField :
    Nat.card (ResidueField (Padic.mulValuation (p := p)).valuationSubring) = p := by
  rw [Nat.card_congr ((ResidueField.mapEquiv valuationSubringEquiv).trans
    PadicInt.residueField).toEquiv, Nat.card_zmod]

/-- `ℚ_p` as a central division algebra over itself (the class `0` of `Br(ℚ_p)`), with its
normalised valuation: `L = ℚ_p`, `γ = 1`; the Frobenius condition is Fermat's `x^p ≡ x` on `ℤ_p`.
-/
def hasseDatumPadic : Valuation.HasseDatum ℚ_[p] (Padic.mulValuation (p := p)) where
  L := ⊥
  γ := 1
  mul_comm x _ y _ := mul_comm x y
  finrank_sq := by rw [Subalgebra.finrank_bot, finrank_self, one_pow]
  unramified x _ _ := ⟨x, by simp [Algebra.norm_self]⟩
  conj_mem x hx := by simp
  frobenius x _ hx := by
    rw [natCard_residueField]
    simp only [Algebra.norm_self, MonoidHom.id_apply, Units.val_one, one_mul, inv_one,
      mul_one] at hx ⊢
    rw [mulValuation_le_one_iff] at hx
    rw [mulValuation_lt_one_iff]
    set z : ℤ_[p] := ⟨x, hx⟩
    have hmem : z - z ^ p ∈ maximalIdeal ℤ_[p] := by
      rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, map_pow, ZMod.pow_card, sub_self]
    have h := PadicInt.mem_nonunits.1 hmem
    rwa [PadicInt.norm_def, PadicInt.coe_sub, PadicInt.coe_pow] at h

theorem nonempty_hasseDatumPadic :
    Nonempty (Valuation.HasseDatum ℚ_[p] (Padic.mulValuation (p := p))) :=
  ⟨hasseDatumPadic⟩

/-- The Hasse datum of `hasseDatumPadic` at the concrete prime `p = 2`: `D = K = ℚ_2`, normalised
valuation, `L = ℚ_2`, `γ = 1`. -/
def hasseQ2 : Valuation.HasseDatum ℚ_[2] (Padic.mulValuation (p := 2)) :=
  hasseDatumPadic

end HT.Witnesses.NumberTheory.LocalField.DivisionAlgebra
