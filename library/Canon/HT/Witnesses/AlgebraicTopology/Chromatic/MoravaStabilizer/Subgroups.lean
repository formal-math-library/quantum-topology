import Canon.AlgebraicTopology.Chromatic.MoravaStabilizer.Subgroups
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.RingTheory.WittVector.Domain

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Chromatic.MoravaStabilizer.Subgroups

open FormalGroup

local notation "𝔽₄" => GaloisField 2 2
local notation "W₂" => WittVector 2 (GaloisField 2 2)
local notation "σ₂" => WittVector.map (frobenius (GaloisField 2 2) 2)

/-- `𝔽₄` contains a primitive cube root of unity: `ζ² + ζ + 1 = 0`. -/
theorem exists_zeta : ∃ ζ : 𝔽₄, ζ ^ 2 + ζ + 1 = 0 := by
  have hcard : Nat.card (𝔽₄)ˣ = 3 := by
    rw [Nat.card_units, GaloisField.card 2 2 (by norm_num)]
    rfl
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' 3 (by rw [hcard])
  have h3 : (g : 𝔽₄) ^ 3 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← hg, pow_orderOf_eq_one, Units.val_one]
  have h1 : (g : 𝔽₄) ≠ 1 := by
    intro h
    have : g = 1 := Units.ext h
    rw [this, orderOf_one] at hg
    norm_num at hg
  refine ⟨g, ?_⟩
  have : ((g : 𝔽₄) - 1) * ((g : 𝔽₄) ^ 2 + g + 1) = 0 := by linear_combination h3
  exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h1)

/-- The chosen cube root of unity `ζ ∈ 𝔽₄`. -/
def zeta : 𝔽₄ := exists_zeta.choose

theorem zeta_sq_add : zeta ^ 2 + zeta + 1 = 0 := exists_zeta.choose_spec

/-- `τ = ζ̃`, the Teichmüller lift of `ζ` in `W(𝔽₄)`. -/
def tau : W₂ := WittVector.teichmuller 2 zeta

theorem tau_pow_three : tau ^ 3 = 1 := by
  have hz : zeta ^ 3 = 1 := by linear_combination (zeta - 1) * zeta_sq_add
  rw [tau, ← map_pow, hz, map_one]

theorem tau_ne_one : tau ≠ 1 := by
  intro h
  have h0 := congrArg (fun w : W₂ ↦ w.coeff 0) h
  simp only [tau, WittVector.teichmuller_coeff_zero, WittVector.one_coeff_zero] at h0
  have hz := zeta_sq_add
  rw [h0] at hz
  have h3 : (3 : 𝔽₄) = 0 := by linear_combination hz
  have h1 : (1 : 𝔽₄) = 0 := by
    have h2 : (2 : 𝔽₄) = 0 := CharP.ofNat_eq_zero' 𝔽₄ 2 2 (by norm_num)
    linear_combination h3 - h2
  exact one_ne_zero h1

theorem tau_sq_add : tau ^ 2 + tau + 1 = 0 := by
  have : (tau - 1) * (tau ^ 2 + tau + 1) = 0 := by linear_combination tau_pow_three
  exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr tau_ne_one)

theorem sigma_tau : σ₂ tau = tau ^ 2 := by
  rw [tau, WittVector.map_teichmuller, frobenius_def, map_pow]

/-- `ℤ₂ = W(𝔽₂) → W(𝔽₄)`. -/
def iota : ℤ_[2] →+* W₂ :=
  (WittVector.map (algebraMap (ZMod 2) 𝔽₄)).comp (WittVector.equiv 2).symm.toRingHom

theorem sigma_iota (z : ℤ_[2]) : σ₂ (iota z) = iota z := by
  ext k
  simp only [iota, RingHom.comp_apply, WittVector.map_coeff, frobenius_def, ← map_pow,
    ZMod.pow_card]

theorem norm_three : ‖(3 : ℤ_[2])‖ = 1 := by
  have : ‖((3 : ℕ) : ℤ_[2])‖ = 1 := PadicInt.norm_natCast_eq_one_iff.mpr (by norm_num)
  simpa using this

/-- `1/3 ∈ ℤ₂`. -/
theorem exists_third : ∃ u : ℤ_[2], 3 * u = 1 := by
  obtain ⟨v, hv⟩ := isUnit_iff_dvd_one.mp (PadicInt.isUnit_iff.mpr norm_three)
  exact ⟨v, hv.symm⟩

/-- The Hensel root `x ∈ ℤ₂` of `3x² - 3x + 4` (reduction `x ≡ 0`; `F'(0) = -3` a unit). -/
theorem exists_x : ∃ x : ℤ_[2], 3 * x ^ 2 - 3 * x + 4 = 0 := by
  let F : Polynomial ℤ := 3 * Polynomial.X ^ 2 - 3 * Polynomial.X + 4
  have hnorm : ‖Polynomial.aeval (0 : ℤ_[2]) F‖ <
      ‖Polynomial.aeval (0 : ℤ_[2]) (Polynomial.derivative F)‖ ^ 2 := by
    have h4 : ‖((4 : ℕ) : ℤ_[2])‖ < 1 := PadicInt.norm_natCast_lt_one_iff.mpr (by norm_num)
    simp [F, map_ofNat]
    rw [norm_three]
    simpa using h4
  obtain ⟨z, hz, -⟩ := hensels_lemma hnorm
  refine ⟨z, ?_⟩
  simpa [F, map_ofNat] using hz

/-- `u = 1/3` in `W(𝔽₄)`. -/
def third : W₂ := iota exists_third.choose

/-- `x` in `W(𝔽₄)`. -/
def xW : W₂ := iota exists_x.choose

theorem three_mul_third : 3 * third = 1 := by
  rw [third, ← map_ofNat iota 3, ← map_mul, exists_third.choose_spec, map_one]

theorem xW_eq : 3 * xW ^ 2 - 3 * xW + 4 = 0 := by
  rw [xW, ← map_ofNat iota 3, ← map_ofNat iota 4, ← map_pow, ← map_mul, ← map_mul, ← map_sub,
    ← map_add, exists_x.choose_spec, map_zero]

/-- `a = (1 + 2τ)/3`. -/
def fa : W₂ := (1 + 2 * tau) * third

/-- `b = x + τ`. -/
def fb : W₂ := xW + tau

theorem sigma_fa : σ₂ fa = -fa := by
  have ht : σ₂ third = third := sigma_iota _
  rw [fa, map_mul, map_add, map_one, map_mul, map_ofNat, sigma_tau, ht]
  linear_combination 2 * third * tau_sq_add

theorem sigma_fb : σ₂ fb = xW + tau ^ 2 := by
  have hs : σ₂ xW = xW := sigma_iota _
  rw [fb, map_add, hs, sigma_tau]

theorem fa_sq : fa * fa = -third := by
  rw [fa]
  linear_combination (4 * third ^ 2) * tau_sq_add - third * three_mul_third

theorem norm_fb : fb * σ₂ fb = -third := by
  rw [sigma_fb, fb]
  linear_combination (xW + tau - 1) * tau_sq_add + third * xW_eq
    - (xW ^ 2 - xW + 1) * three_mul_third

/-- `i = ω(a) + ω(b) Π ∈ O_{D₂}`. -/
def frameI : Matrix (Fin 2) (Fin 2) W₂ :=
  hondaFrobeniusDiag 2 2 fa + hondaFrobeniusDiag 2 2 fb * hondaUniformizer 2 2

theorem frameI_eq : frameI = !![fa, fb; 2 * σ₂ fb, -fa] := by
  ext k l
  fin_cases k <;> fin_cases l <;>
    simp [frameI, hondaFrobeniusDiag, hondaUniformizer, Matrix.mul_apply, Fin.sum_univ_two,
      sigma_fa, mul_comm]

theorem omega_eq : hondaFrobeniusDiag 2 2 tau = !![tau, 0; 0, tau ^ 2] := by
  ext k l
  fin_cases k <;> fin_cases l <;> simp [hondaFrobeniusDiag, sigma_tau]

theorem frameI_mem : frameI ∈ hondaMaximalOrder 2 2 :=
  add_mem (Subring.subset_closure (Or.inl ⟨fa, rfl⟩))
    (mul_mem (Subring.subset_closure (Or.inl ⟨fb, rfl⟩)) (Subring.subset_closure (Or.inr rfl)))

theorem frameI_mul_self : frameI * frameI = -1 := by
  rw [frameI_eq]
  refine Matrix.ext fun k l ↦ ?_
  fin_cases k <;> fin_cases l <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination fa_sq + 2 * norm_fb - three_mul_third
  · ring
  · ring
  · linear_combination fa_sq + 2 * norm_fb - three_mul_third

/-- `j = ω i ω² = [[a, τ²b], [2τ·σb, -a]]`. -/
theorem frameJ_eq :
    hondaFrobeniusDiag 2 2 tau * frameI * hondaFrobeniusDiag 2 2 tau ^ 2 =
      !![fa, tau ^ 2 * fb; 2 * tau * σ₂ fb, -fa] := by
  rw [omega_eq, frameI_eq]
  refine Matrix.ext fun k l ↦ ?_
  fin_cases k <;> fin_cases l <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination fa * tau_pow_three
  · linear_combination fb * tau ^ 2 * tau_pow_three
  · linear_combination 2 * σ₂ fb * tau * tau_pow_three
  · linear_combination fa * (tau ^ 3 + 1) * tau_pow_three

theorem frameI_mul_j :
    frameI * (hondaFrobeniusDiag 2 2 tau * frameI * hondaFrobeniusDiag 2 2 tau ^ 2) =
      -(hondaFrobeniusDiag 2 2 tau * frameI * hondaFrobeniusDiag 2 2 tau ^ 2 * frameI) := by
  rw [frameJ_eq, frameI_eq]
  refine Matrix.ext fun k l ↦ ?_
  fin_cases k <;> fin_cases l <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination 2 * fa_sq + 2 * (tau + tau ^ 2) * norm_fb - 2 * third * tau_sq_add
  · ring
  · ring
  · linear_combination 2 * fa_sq + 2 * (tau + tau ^ 2) * norm_fb - 2 * third * tau_sq_add
/-- The standard quaternion frame of `O_{D₂}` at `p = 2`: `ζ ∈ 𝔽₄` a primitive cube root of
unity and `i = ω((1 + 2τ)/3) + ω(x + τ) Π` (`τ = ζ̃`, `3x² - 3x + 4 = 0` in `ℤ₂`), with `i² = -1`
and `ij = -ji` for `j = ω i ω²`; `⟨ω, i⟩ ≅ T₂₄`.
See more: Barthel–…, Chromatic structures in stable homotopy theory, Notation 5.15(3). -/
def standardFrame : HondaQuaternionFrame where
  zeta := zeta
  zeta_sq_add := zeta_sq_add
  i := frameI
  i_mem := frameI_mem
  i_mul_self := frameI_mul_self
  i_mul_j := frameI_mul_j

end HT.Witnesses.AlgebraicTopology.Chromatic.MoravaStabilizer.Subgroups
