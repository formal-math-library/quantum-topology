import Canon.Lemmas.ComplementaryLemmas.Majorana.Weights
import Canon.Lemmas.ComplementaryLemmas.SpinField.Field

/-!
# The spin field of the Ising model

The coefficients of the chiral spin field `σ(z) = ∑ S_n z ^ n + (-z) ^ (1 / 2) ∑ T_n z ^ n` on the
Neveu-Schwarz sector of a free Majorana fermion. It takes values in the even states of the Ramond
sector, is primary of weight `1 / 16` and creates the Ramond ground state from the vacuum. The
integral powers occur on the even states and the half-integral powers on the odd states.

## Main results

* `ComplementaryLemmas.Majorana.virasoroMode_spinMode`, `ComplementaryLemmas.Majorana.virasoroMode_spinHalfMode`:
  the spin field is primary of weight `1 / 16`.
* `ComplementaryLemmas.Majorana.spinMode_vacuum`: it creates `exp (z L_{-1}) |0⟩` from the vacuum.
* `ComplementaryLemmas.Majorana.spinHalfMode_mode_smul_vacuum`: its value on one fermion.
-/

open MajoranaFermion FermionSector

noncomputable section

namespace ComplementaryLemmas.Majorana

/-- The coefficient of `z ^ n` in the chiral spin field of the Ising model. -/
def spinMode (n : ℤ) : SectorSpace neveuSchwarz →ₗ[ℂ] SectorSpace ramond :=
  SpinField.coefficient (isFock ramond) (isVirasoro ramond) n

/-- **The spin field is primary of weight `1 / 16`.** -/
theorem virasoroMode_spinMode (m n : ℤ) (v : SectorSpace neveuSchwarz) :
    virasoroMode ramond m (spinMode n v) - spinMode n (virasoroMode neveuSchwarz m v) =
      ((n : ℂ) - m + (m + 1) / 16) • spinMode (n - m) v :=
  SpinField.virasoro_coefficient (isFock ramond) (isVirasoro ramond) m n v

/-- The spin field creates the translated Ramond ground state from the vacuum. -/
theorem spinMode_vacuum (n : ℕ) : spinMode n (vacuum neveuSchwarz) =
    ((n.factorial : ℂ)⁻¹) • (virasoroMode ramond (-1) ^ n) (vacuum ramond) :=
  (SpinField.coefficient_vacuum (isFock ramond) (isVirasoro ramond) n).trans
    (SpinField.coeff_translate_natCast n)

/-- The spin field is regular at the origin on the vacuum. -/
theorem spinMode_vacuum_of_neg {n : ℤ} (hn : n < 0) : spinMode n (vacuum neveuSchwarz) = 0 :=
  (SpinField.coefficient_vacuum (isFock ramond) (isVirasoro ramond) n).trans
    (SpinField.coeff_translate_of_neg hn)

/-- The spin field creates the Ramond ground state at the origin. -/
theorem spinMode_zero_vacuum : spinMode 0 (vacuum neveuSchwarz) = vacuum ramond :=
  (SpinField.coefficient_vacuum (isFock ramond) (isVirasoro ramond) 0).trans
    SpinField.coeff_translate_zero

/-- On a given state only finitely many negative powers of `z` occur. -/
theorem exists_spinMode_eq_zero (v : SectorSpace neveuSchwarz) :
    ∃ N : ℤ, ∀ n < N, spinMode n v = 0 :=
  ⟨_, fun _ hn => HahnSeries.coeff_eq_zero_of_lt_order hn⟩

/-- The integral powers occur on the even states. -/
theorem spinMode_parity (n : ℤ) (v : SectorSpace neveuSchwarz) :
    spinMode n (parity neveuSchwarz v) = spinMode n v :=
  SpinField.coefficient_parity (isFock ramond) (isVirasoro ramond) n v

/-- The parity anticommutes with the modes. -/
theorem parity_mul_op (s : FermionSector) (k : ℤ) :
    parity s * op s k = -(op s k * parity s) :=
  LinearMap.ext fun w => parity_mode_smul k w

/-- **The values of the spin field are even.** -/
theorem spinMode_mem_evenStates (n : ℤ) (v : SectorSpace neveuSchwarz) :
    spinMode n v ∈ evenStates ramond := by
  rw [evenStates, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
  exact SpinField.apply_coefficient (isFock ramond) (isVirasoro ramond) (parity_mul_op ramond)
    (parity_mul_virasoroMode ramond (-1)) (parity_vacuum ramond) n v

section OddGroundState

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {ψ : ℤ → Module.End ℂ V} {Ω : V}

/-- The second ground state of a fermion with a zero mode. -/
def oddGroundState (ψ : ℤ → Module.End ℂ V) (Ω : V) : V := ((√2 : ℝ) : ℂ) • ψ 0 Ω

/-- The zero mode exchanges the two ground states. -/
theorem apply_oddGroundState (H : IsFock 0 ψ Ω) :
    ψ 0 (oddGroundState ψ Ω) = ((√2 : ℝ) : ℂ)⁻¹ • Ω := by
  have h := H.apply_apply_vacuum 0
  have h1 : ((√2 : ℝ) : ℂ) * (√2 : ℝ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two, Complex.ofReal_ofNat]
  have h0 : ((√2 : ℝ) : ℂ) ≠ 0 := fun h => by simp [h] at h1
  rw [neg_zero, sub_zero, occupation, if_neg (by norm_num), if_pos (by norm_num)] at h
  rw [oddGroundState, map_smul, h, smul_smul, ← h1, mul_inv_rev, mul_inv_cancel_left₀ h0]

/-- The second ground state generates the space. -/
theorem isFock_oddGroundState (H : IsFock 0 ψ Ω) : IsFock 0 ψ (oddGroundState ψ Ω) where
  anticomm := H.anticomm
  apply_vacuum k hk := by
    rw [oddGroundState, map_smul, SpinField.apply_apply_swap H (by omega), H.apply_vacuum k hk,
      map_zero, neg_zero, smul_zero]
  eq_top W h0 h := by
    refine H.eq_top W ?_ h
    have h1 := h 0 _ h0
    rw [apply_oddGroundState H] at h1
    exact (W.smul_mem_iff (by simp)).1 h1

/-- The second ground state has the other parity. -/
theorem apply_neg_oddGroundState {P : Module.End ℂ V} (hP : P * ψ 0 = -(ψ 0 * P)) (hΩ : P Ω = Ω) :
    (-P) (oddGroundState ψ Ω) = oddGroundState ψ Ω := by
  have h := LinearMap.congr_fun hP Ω
  rw [Module.End.mul_apply, LinearMap.neg_apply, Module.End.mul_apply, hΩ] at h
  rw [LinearMap.neg_apply, oddGroundState, map_smul, h, smul_neg, neg_neg]

/-- The opposite of an operator that anticommutes with another. -/
theorem neg_mul_of_anticomm {P T : Module.End ℂ V} (h : P * T = -(T * P)) :
    -P * T = -(T * -P) := by
  rw [neg_mul, h, mul_neg]

/-- The opposite of an operator that commutes with another. -/
theorem neg_mul_of_comm {P T : Module.End ℂ V} (h : P * T = T * P) : -P * T = T * -P := by
  rw [neg_mul, h, mul_neg]

end OddGroundState

/-- The coefficient of `(-z) ^ (1 / 2) z ^ n` in the chiral spin field of the Ising model. -/
def spinHalfMode (n : ℤ) : SectorSpace neveuSchwarz →ₗ[ℂ] SectorSpace ramond :=
  SpinField.halfCoefficient (isFock_oddGroundState (isFock ramond)) (isVirasoro ramond) n

/-- **The half-integral powers of the spin field are primary of weight `1 / 16`.** -/
theorem virasoroMode_spinHalfMode (m n : ℤ) (v : SectorSpace neveuSchwarz) :
    virasoroMode ramond m (spinHalfMode n v) - spinHalfMode n (virasoroMode neveuSchwarz m v) =
      ((n : ℂ) + 1 / 2 - m + (m + 1) / 16) • spinHalfMode (n - m) v :=
  SpinField.virasoro_halfCoefficient (isFock_oddGroundState (isFock ramond)) (isVirasoro ramond) m
    n v

/-- The half-integral powers occur on the odd states. -/
theorem spinHalfMode_parity (n : ℤ) (v : SectorSpace neveuSchwarz) :
    spinHalfMode n (parity neveuSchwarz v) = -spinHalfMode n v :=
  SpinField.halfCoefficient_parity (isFock_oddGroundState (isFock ramond)) (isVirasoro ramond) n v

/-- **The values of the half-integral powers are even.** -/
theorem spinHalfMode_mem_evenStates (n : ℤ) (v : SectorSpace neveuSchwarz) :
    spinHalfMode n v ∈ evenStates ramond := by
  have h := SpinField.apply_halfCoefficient (isFock_oddGroundState (isFock ramond))
    (isVirasoro ramond) (P := -parity ramond)
    (fun k => neg_mul_of_anticomm (parity_mul_op ramond k))
    (neg_mul_of_comm (parity_mul_virasoroMode ramond (-1)))
    (apply_neg_oddGroundState (parity_mul_op ramond 0) (parity_vacuum ramond)) n v
  rw [evenStates, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
  exact neg_injective h

/-- **The spin field on the state of one fermion** begins with a multiple of the Ramond ground
state. -/
theorem spinHalfMode_mode_smul_vacuum : spinHalfMode (-1) (mode neveuSchwarz (-1) •
    vacuum neveuSchwarz) = -(((√2 : ℝ) : ℂ)⁻¹ • vacuum ramond) :=
  (SpinField.halfCoefficient_mode_smul_vacuum _ _).trans
    (congrArg Neg.neg (apply_oddGroundState (isFock ramond)))

end ComplementaryLemmas.Majorana
