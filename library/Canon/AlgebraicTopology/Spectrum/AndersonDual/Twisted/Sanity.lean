import Canon.AlgebraicTopology.Spectrum.AndersonDual.Twisted
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Tests for the Tate twist of the integers

The group `ℤ(1)` is the kernel of the exponential, it is infinite cyclic, it meets the real numbers
in zero only, and it is stable under complex conjugation.
-/

noncomputable section

namespace AndersonDualTwistedSanity

/-- Characterisation: `Z(1)` is the kernel of `exp : ℂ → ℂˣ`. -/
theorem mem_tateTwist_iff (z : ℂ) : z ∈ Complex.tateTwist ↔ Complex.exp z = 1 := by
  rw [Complex.exp_eq_one_iff, Complex.tateTwist, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [← hk, zsmul_eq_mul]⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [hk, zsmul_eq_mul]⟩

/-- Non-instance: `Z(1) ∩ ℝ = 0` (the twist is imaginary, not the real lattice `2πℤ`). -/
theorem ofReal_mem_tateTwist_iff (x : ℝ) : (x : ℂ) ∈ Complex.tateTwist ↔ x = 0 := by
  constructor
  · intro hx
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
    rw [zsmul_eq_mul] at hk
    have h := congrArg Complex.re hk
    simp at h
    linarith
  · rintro rfl
    rw [Complex.ofReal_zero]
    exact zero_mem _

/-- Example: the generator `2π√−1` is an element of `Z(1)`. -/
theorem two_pi_I_mem_tateTwist : 2 * Real.pi * Complex.I ∈ Complex.tateTwist :=
  AddSubgroup.mem_zmultiples _

/-- Value: the elements of `Z(1)` are exactly the integer multiples `2π√−1·n`. -/
theorem mem_tateTwist_iff_exists_int (z : ℂ) :
    z ∈ Complex.tateTwist ↔ ∃ n : ℤ, z = 2 * Real.pi * Complex.I * n := by
  rw [Complex.tateTwist, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k, by rw [zsmul_eq_mul, mul_comm]⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, by rw [zsmul_eq_mul, mul_comm]⟩

/-- Property (no choice of a square root of `−1` is needed): the other root `−√−1` generates
the same subgroup. -/
theorem zmultiples_neg_I_eq_tateTwist :
    AddSubgroup.zmultiples (2 * Real.pi * (-Complex.I)) = Complex.tateTwist := by
  rw [Complex.tateTwist, mul_neg, AddSubgroup.zmultiples_neg]

/-- Property: `Z(1)` is carried to itself by complex conjugation, which exchanges the two
square roots of `−1`. -/
theorem conj_mem_tateTwist_iff (z : ℂ) :
    (starRingEnd ℂ) z ∈ Complex.tateTwist ↔ z ∈ Complex.tateTwist := by
  have key : ∀ w : ℂ, w ∈ Complex.tateTwist → (starRingEnd ℂ) w ∈ Complex.tateTwist := by
    intro w hw
    obtain ⟨n, rfl⟩ := (mem_tateTwist_iff_exists_int w).mp hw
    refine (mem_tateTwist_iff_exists_int _).mpr ⟨-n, ?_⟩
    simp [map_ofNat]
  exact ⟨fun h => by simpa using key _ h, key z⟩

/-- Non-example: `π√−1`, half of the generator, is not in `Z(1)`. -/
theorem pi_I_not_mem_tateTwist : Real.pi * Complex.I ∉ Complex.tateTwist := by
  rw [mem_tateTwist_iff, Complex.exp_pi_mul_I]
  norm_num

/-- Non-example: the real number `2π` is not in `Z(1)`. -/
theorem two_pi_not_mem_tateTwist : ((2 * Real.pi : ℝ) : ℂ) ∉ Complex.tateTwist := by
  rw [ofReal_mem_tateTwist_iff]
  positivity

/-- Structure: `n ↦ 2π√−1·n` is injective, so `Z(1)` is an infinite cyclic group. -/
theorem tateTwist_generator_injective :
    Function.Injective fun n : ℤ => (n : ℂ) * (2 * Real.pi * Complex.I) := by
  intro m n h
  have hne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  exact_mod_cast mul_right_cancel₀ hne h

end AndersonDualTwistedSanity
