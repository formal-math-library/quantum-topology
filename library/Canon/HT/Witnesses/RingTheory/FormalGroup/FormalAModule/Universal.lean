import Canon.RingTheory.FormalGroup.FormalAModule.Universal
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.MvPowerSeries.Expand

noncomputable section

open MvPowerSeries TensorProduct

namespace HT.Witnesses.RingTheory.FormalGroup.FormalAModule.Universal

open _root_.FormalGroup

section prime

variable (p : ℕ) [hp : Fact p.Prime]

/-- `a ≡ aᵖ mod p` in `ℤ_p`. -/
theorem exists_sub_pow_eq_mul (a : ℤ_[p]) : ∃ b : ℤ_[p], a - a ^ p = p * b := by
  have h : a - a ^ p ∈ RingHom.ker (PadicInt.toZMod : ℤ_[p] →+* ZMod p) := by
    rw [RingHom.mem_ker, map_sub, map_pow, ZMod.pow_card, sub_self]
  rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton'] at h
  obtain ⟨b, hb⟩ := h
  exact ⟨b, by rw [← hb, mul_comm]⟩

/-- The functional equation data of (25.9.1)(a) on `ℤ_p ⊂ ℚ_p`: `π = p = q`, `σ = id`. -/
def padicData : TwistedLubinTate.Data ℤ_[p] ℚ_[p] where
  injective x y h := Subtype.ext h
  π := p
  isUnit_π := by
    rw [isUnit_iff_ne_zero, map_natCast]
    exact_mod_cast hp.out.ne_zero
  σ := RingHom.id ℚ_[p]
  p := p
  q := p
  p_prime := hp.out
  exists_q_eq := ⟨1, one_pos, (pow_one p).symm⟩
  frobenius a := by
    obtain ⟨b, hb⟩ := exists_sub_pow_eq_mul p a
    exact ⟨b, by rw [RingHom.id_apply, ← map_pow, ← map_sub, hb]⟩
  p_mem := Ideal.mem_span_singleton_self _

/-- `π⁻¹ = p⁻¹` in `ℚ_p`. -/
theorem inv_unit_padicData :
    (((padicData p).isUnit_π.unit⁻¹ : ℚ_[p]ˣ) : ℚ_[p]) = (p : ℚ_[p])⁻¹ := by
  rw [Units.val_inv_eq_inv_val, IsUnit.unit_spec]
  simp [padicData]

/-- The coefficient `cₙ = 1/n` if `n` is a power of `p`, else `0`, of `Σ X^{pᵏ}/pᵏ`. -/
def logCoeff (n : ℕ) : ℚ_[p] := if p ^ Nat.log p n = n then (n : ℚ_[p])⁻¹ else 0

theorem pow_log_mul_iff (m : ℕ) : p ^ Nat.log p (p * m) = p * m ↔ p ^ Nat.log p m = m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [mul_comm p m, Nat.log_mul_base hp.out.one_lt hm.ne', pow_succ]
    exact ⟨fun h ↦ Nat.eq_of_mul_eq_mul_right hp.out.pos h, fun h ↦ by rw [h]⟩

omit hp in
theorem pow_log_iff_of_not_dvd {n : ℕ} (h : ¬ p ∣ n) : p ^ Nat.log p n = n ↔ n = 1 := by
  constructor
  · intro hn
    rcases Nat.eq_zero_or_pos (Nat.log p n) with h0 | h0
    · rw [h0, pow_zero] at hn
      exact hn.symm
    · exact absurd (hn ▸ dvd_pow_self p h0.ne') h
  · rintro rfl
    simp

theorem logCoeff_zero : logCoeff p 0 = 0 := by simp [logCoeff]

theorem logCoeff_one : logCoeff p 1 = 1 := by simp [logCoeff]

/-- The functional equation `f(X) − p⁻¹ f(X^p) = X`, coefficientwise. -/
theorem logCoeff_sub (n : ℕ) :
    logCoeff p n - (p : ℚ_[p])⁻¹ * (if p ∣ n then logCoeff p (n / p) else 0) =
      if n = 1 then 1 else 0 := by
  by_cases h : p ∣ n
  · obtain ⟨m, rfl⟩ := h
    have hn1 : p * m ≠ 1 := fun h1 ↦ hp.out.one_lt.ne' (Nat.eq_one_of_mul_eq_one_right h1)
    rw [if_pos (dvd_mul_right p m), Nat.mul_div_cancel_left m hp.out.pos, if_neg hn1, logCoeff,
      logCoeff]
    simp only [pow_log_mul_iff]
    split_ifs
    · push_cast
      rw [mul_inv, sub_self]
    · simp
  · rw [if_neg h, mul_zero, sub_zero, logCoeff]
    simp only [pow_log_iff_of_not_dvd p h]
    split_ifs with h1 <;> simp_all

/-- The `p`-typical logarithm `f(X) = Σ_{k ≥ 0} X^{pᵏ}/pᵏ` over `ℚ_p`. -/
def padicLog : PowerSeries ℚ_[p] := PowerSeries.mk (logCoeff p)

/-- The twisted Lubin–Tate logarithm `f(X) = Σ X^{pᵏ}/pᵏ` over `ℤ_p ⊂ ℚ_p`,
`f(X) − p⁻¹ f(X^p) = X`. -/
def padicTwistedLubinTate : TwistedLubinTate (padicData p) where
  log := padicLog p
  constantCoeff_log := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, padicLog, PowerSeries.coeff_mk,
      logCoeff_zero]
  coeff_one_log := by rw [padicLog, PowerSeries.coeff_mk, logCoeff_one]
  funEq n := ⟨if n = 1 then 1 else 0, by
    rw [inv_unit_padicData]
    have := logCoeff_sub p n
    simp only [padicData, RingHom.id_apply, padicLog, PowerSeries.coeff_mk] at this ⊢
    rw [this]
    split_ifs <;> simp⟩

/-- `f(X) = Σ X^{pᵏ}/pᵏ` as a one-variable `MvPowerSeries` over `ℤ_p ⊗ ℚ_p`. -/
def tensorLog : MvPowerSeries (Fin 1) (ℤ_[p] ⊗[ℤ_[p]] ℚ_[p]) :=
  fun n ↦ 1 ⊗ₜ logCoeff p (n 0)

theorem coeff_tensorLog (k : ℕ) :
    coeff (Finsupp.single 0 k) (tensorLog p) = 1 ⊗ₜ logCoeff p k := by
  simp [tensorLog, coeff_apply]

/-- The coefficients of `f(X^p)`. -/
theorem coeff_expand_tensorLog (k : ℕ) :
    coeff (Finsupp.single 0 k) (expand p hp.out.ne_zero (tensorLog p)) =
      1 ⊗ₜ (if p ∣ k then logCoeff p (k / p) else 0) := by
  by_cases h : p ∣ k
  · obtain ⟨m, rfl⟩ := h
    rw [if_pos (dvd_mul_right p m), Nat.mul_div_cancel_left m hp.out.pos,
      show Finsupp.single (0 : Fin 1) (p * m) = p • Finsupp.single 0 m by simp,
      coeff_expand_smul]
    simp [tensorLog, coeff_apply]
  · rw [if_neg h, tmul_zero]
    exact coeff_expand_of_not_dvd p hp.out.ne_zero _ (i := 0) (by simpa using h)

/-- The datum of (25.10.3) over `B = ℤ_p`, `m = 1`: `σ_B = id`, `b₁ = 1`, `bᵢ = 0` (`i ≥ 2`),
`f(X) = Σ X^{pᵏ}/pᵏ`. -/
def padicTwistedMatrixLog : TwistedMatrixLog (padicData p) ℤ_[p] 1 where
  σB := RingHom.id _
  σB_tmul _ := rfl
  σB_frobenius b := by
    obtain ⟨c, hc⟩ := exists_sub_pow_eq_mul p b
    refine ⟨c, ?_⟩
    change b ⊗ₜ 1 - (b ⊗ₜ[ℤ_[p]] (1 : ℚ_[p])) ^ p = ((p : ℤ_[p]) • c) ⊗ₜ 1
    rw [Algebra.TensorProduct.tmul_pow, one_pow, ← sub_tmul, hc, smul_eq_mul]
  b k := if k = 1 then 1 else 0
  log _ := tensorLog p
  log_linear i n hn := by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain ⟨k, rfl⟩ : ∃ k, n = Finsupp.single 0 k := ⟨n 0, Finsupp.unique_single n⟩
    rw [Finsupp.degree_single] at hn
    interval_cases k
    · simp [tensorLog, coeff_apply, logCoeff_zero]
      intro h
      exact absurd (congrArg (· (0 : Fin 1)) h) (by simp)
    · simp [tensorLog, coeff_apply, logCoeff_one, Algebra.TensorProduct.one_def]
  funEq i n := by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain ⟨k, rfl⟩ : ∃ k, n = Finsupp.single 0 k := ⟨n 0, Finsupp.unique_single n⟩
    refine ⟨if k = 1 then 1 else 0, ?_⟩
    have hexp : (tensorLog p).subst (fun l ↦ (X l : MvPowerSeries (Fin 1)
        (ℤ_[p] ⊗[ℤ_[p]] ℚ_[p])) ^ p) = expand p hp.out.ne_zero (tensorLog p) := by
      rw [expand, coe_substAlgHom]
    have hq : (padicData p).q = p := rfl
    rw [Finsupp.degree_single, inv_unit_padicData, Finset.sum_eq_single (s := Finset.Icc 1 k) 1]
    · simp only [Fin.sum_univ_one, if_true, Matrix.one_apply_eq, pow_one, MvPowerSeries.map_id,
        RingHom.id_apply, hq, hexp, coeff_expand_tensorLog, mul_one,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, coeff_tensorLog, ← tmul_sub,
        logCoeff_sub]
      split_ifs <;> simp
    · intro x _ hx
      simp [hx]
    · intro h1
      obtain rfl : k = 0 := by simp at h1; omega
      simp only [Fin.sum_univ_one, pow_one, MvPowerSeries.map_id, RingHom.id_apply, hq, hexp,
        coeff_expand_tensorLog, dvd_zero, if_true, Nat.zero_div, logCoeff_zero, tmul_zero,
        mul_zero]

end prime

/-- The functional equation data of (25.9.1)(a) on `ℤ₂ ⊂ ℚ₂`: `π = p = q = 2`, `σ = id`. -/
def padicDataTwo : TwistedLubinTate.Data ℤ_[2] ℚ_[2] := padicData 2

/-- The twisted Lubin–Tate logarithm `f(X) = Σ X^{2ᵏ}/2ᵏ` over `ℤ₂ ⊂ ℚ₂` (25.9.2). -/
def twistedLubinTateTwo : TwistedLubinTate padicDataTwo := padicTwistedLubinTate 2

/-- The datum of (25.10.3) over `B = ℤ₂`, `m = 1`, `b₁ = 1`, `f(X) = Σ X^{2ᵏ}/2ᵏ`. -/
def twistedMatrixLogTwo : TwistedMatrixLog padicDataTwo ℤ_[2] 1 := padicTwistedMatrixLog 2

end HT.Witnesses.RingTheory.FormalGroup.FormalAModule.Universal
