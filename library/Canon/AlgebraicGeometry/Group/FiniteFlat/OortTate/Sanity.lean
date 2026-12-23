import Canon.AlgebraicGeometry.Group.FiniteFlat.OortTate
import Mathlib.NumberTheory.Padics.Hensel

namespace Padic

/-- `5` is prime, so that `ℚ_[5]` and `ℤ_[5]` can be written. -/
instance fact_prime_five : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- `4` is a unit of `ℤ_5`: `‖4‖ = 1`. -/
theorem norm_four_padicInt_five : ‖(4 : ℤ_[5])‖ = 1 := by
  have h := (PadicInt.norm_intCast_eq_one_iff (p := 5) (z := 4)).2 ⟨-1, 1, by norm_num⟩
  exact_mod_cast h

/-- Hensel's lemma for `X^2 + 1` at `a = 2` in `ℤ_5`: a square root `z` of `-1` with
`z ≡ 2 mod 5`. -/
theorem exists_sq_add_one_eq_zero_padicInt_five :
    ∃ z : ℤ_[5], z ^ 2 + 1 = 0 ∧ ‖z - 2‖ < 1 := by
  have e1 : Polynomial.aeval (2 : ℤ_[5]) (Polynomial.X ^ 2 + 1 : Polynomial ℤ) = 5 := by
    norm_num
  have e2 : Polynomial.aeval (2 : ℤ_[5])
      (Polynomial.derivative (Polynomial.X ^ 2 + 1 : Polynomial ℤ)) = 4 := by
    norm_num [Polynomial.derivative_X_sq, map_ofNat]
  have h5 : ‖(5 : ℤ_[5])‖ = (5 : ℝ)⁻¹ := by exact_mod_cast PadicInt.norm_p (p := 5)
  obtain ⟨z, hz, hlt, -, -⟩ := hensels_lemma (p := 5)
    (F := (Polynomial.X ^ 2 + 1 : Polynomial ℤ)) (a := 2)
    (by rw [e1, e2, h5, norm_four_padicInt_five]; norm_num)
  rw [e2, norm_four_padicInt_five] at hlt
  exact ⟨z, by simpa using hz, hlt⟩

/-- At `p = 3`: `Λ_3 = ℤ[1/2]` contains `1/2` and does not contain `1/3`. -/
theorem inv_two_mem_oortTateRing_three_and_inv_three_not_mem :
    (2 : ℚ_[3])⁻¹ ∈ oortTateRing 3 ∧ (3 : ℚ_[3])⁻¹ ∉ oortTateRing 3 := by
  refine ⟨Subring.mem_inf.2 ⟨?_, ?_⟩, fun h => ?_⟩
  · rw [PadicInt.mem_subring_iff, norm_inv]
    have h2 : ‖((2 : ℕ) : ℚ_[3])‖ = 1 := Padic.norm_natCast_eq_one_iff.2 (by norm_num)
    rw [Nat.cast_ofNat] at h2
    rw [h2, inv_one]
  · have e : (2 : ℚ_[3])⁻¹ = ((3 : ℕ) : ℚ_[3]) * ((3 * (3 - 1) : ℕ) : ℚ_[3])⁻¹ := by
      norm_num
    rw [e]
    exact Subring.mul_mem _ (natCast_mem _ 3) (Subring.subset_closure (Or.inr rfl))
  · have h1 := (Subring.mem_inf.1 h).1
    rw [PadicInt.mem_subring_iff, norm_inv] at h1
    have h3 : ‖(3 : ℚ_[3])‖ = (3 : ℝ)⁻¹ := by exact_mod_cast Padic.norm_p (p := 3)
    rw [h3, inv_inv] at h1
    norm_num at h1

/-- Degenerate case `p = 2`: `ζ = 1` and `Λ_2 = ℤ[1/2] ∩ ℤ_2 = ℤ`. -/
theorem oortTateRing_two : oortTateRing 2 = ⊥ := by
  refine le_antisymm (fun x hx => ?_) bot_le
  have hx2 := (Subring.mem_inf.1 hx).2
  have hx1 := (Subring.mem_inf.1 hx).1
  have h2ne : ∀ k : ℕ, (2 : ℚ_[2]) ^ k ≠ 0 := fun k => pow_ne_zero _ two_ne_zero
  obtain ⟨n, k, rfl⟩ : ∃ n : ℤ, ∃ k : ℕ, x = n / 2 ^ k := by
    clear hx hx1
    induction hx2 using Subring.closure_induction with
    | mem y hy =>
      rcases hy with hy | hy
      · have hy1 : y = 1 := by simpa using hy
        exact ⟨1, 0, by rw [hy1]; simp⟩
      · rw [Set.mem_singleton_iff] at hy
        exact ⟨1, 1, by rw [hy]; norm_num⟩
    | zero => exact ⟨0, 0, by simp⟩
    | one => exact ⟨1, 0, by simp⟩
    | add y₁ y₂ _ _ h₁ h₂ =>
      obtain ⟨n₁, k₁, rfl⟩ := h₁
      obtain ⟨n₂, k₂, rfl⟩ := h₂
      refine ⟨n₁ * 2 ^ k₂ + n₂ * 2 ^ k₁, k₁ + k₂, ?_⟩
      push_cast
      rw [div_add_div _ _ (h2ne _) (h2ne _), pow_add]
      ring
    | neg y _ h =>
      obtain ⟨n, k, rfl⟩ := h
      exact ⟨-n, k, by push_cast; ring⟩
    | mul y₁ y₂ _ _ h₁ h₂ =>
      obtain ⟨n₁, k₁, rfl⟩ := h₁
      obtain ⟨n₂, k₂, rfl⟩ := h₂
      exact ⟨n₁ * n₂, k₁ + k₂, by push_cast; rw [div_mul_div_comm, pow_add]⟩
  rw [PadicInt.mem_subring_iff, norm_div, norm_pow] at hx1
  have h2 : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := by exact_mod_cast Padic.norm_p (p := 2)
  rw [h2, div_le_one (by positivity)] at hx1
  have hle : ‖(n : ℚ_[2])‖ ≤ ((2 : ℕ) : ℝ) ^ (-(k : ℤ)) := by
    rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact_mod_cast hx1
  obtain ⟨m, hm⟩ := (Padic.norm_int_le_pow_iff_dvd n k).1 hle
  refine Subring.mem_bot.2 ⟨m, ?_⟩
  rw [hm]
  push_cast
  rw [mul_div_cancel_left₀ _ (h2ne _)]

/-- At `p = 5`: there is a square root `i` of `-1` in `ℚ_5` with `1/(2 + i) ∈ Λ_5`. So `Λ_5`
contains an element outside `ℚ` (the `4`-th roots of unity are adjoined) and outside `ℤ[i, 1/2]`
(`1/5` is adjoined before cutting back to `ℤ_5`). -/
theorem exists_sq_eq_neg_one_inv_two_add_mem_oortTateRing_five :
    ∃ w : ℚ_[5], w ^ 2 = -1 ∧ (2 + w)⁻¹ ∈ oortTateRing 5 := by
  obtain ⟨z, hz, hlt⟩ := exists_sq_add_one_eq_zero_padicInt_five
  have hw : (z : ℚ_[5]) ^ 2 = -1 := by
    have h := congrArg (fun x : ℤ_[5] => (x : ℚ_[5])) hz
    push_cast at h
    linear_combination h
  have hu : ‖(2 + z : ℤ_[5])‖ = 1 := by
    refine le_antisymm (PadicInt.norm_le_one _) (not_lt.1 fun h => ?_)
    have h4 := PadicInt.nonarchimedean (2 + z) (-(z - 2))
    rw [show (2 + z) + -(z - 2) = (4 : ℤ_[5]) by ring, norm_neg, norm_four_padicInt_five] at h4
    exact absurd h4 (not_le.2 (max_lt h hlt))
  refine ⟨z, hw, Subring.mem_inf.2 ⟨?_, ?_⟩⟩
  · rw [PadicInt.mem_subring_iff, norm_inv]
    have h2 : ((2 : ℤ_[5]) : ℚ_[5]) = 2 := by simpa using PadicInt.coe_natCast (p := 5) 2
    rw [PadicInt.norm_def, PadicInt.coe_add, h2] at hu
    rw [hu, inv_one]
  · have e : (2 + (z : ℚ_[5]))⁻¹ =
        (((2 : ℕ) : ℚ_[5]) - z) * ((4 : ℕ) : ℚ_[5]) * ((5 * (5 - 1) : ℕ) : ℚ_[5])⁻¹ := by
      apply inv_eq_of_mul_eq_one_right
      rw [show ((5 * (5 - 1) : ℕ) : ℚ_[5]) = 20 by norm_num]
      push_cast
      have h20 : (2 + (z : ℚ_[5])) * ((2 - z) * 4) = 20 := by linear_combination (-4) * hw
      rw [← mul_assoc, h20]
      norm_num
    rw [e]
    refine Subring.mul_mem _ (Subring.mul_mem _ (Subring.sub_mem _ (natCast_mem _ 2)
      (Subring.subset_closure (Or.inl ?_))) (natCast_mem _ 4))
      (Subring.subset_closure (Or.inr rfl))
    show (z : ℚ_[5]) ^ (5 - 1) = 1
    rw [show (5 - 1 : ℕ) = 2 * 2 from rfl, pow_mul, hw]
    norm_num

end Padic
