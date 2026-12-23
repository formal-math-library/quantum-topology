/-
Cusp data in another basis of the lattices.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.CoreCoverExists

/-!
# Another basis of a cusp

Any basis of the lattice of a cusp serves as meridian and longitude: the frame is turned and scaled
so that the new meridian translates by one, and the horoballs stay.

## Main results

* `LowDimensionalTopology.Tower.exists_isCuspData_basis`
-/

noncomputable section

open Canon Canon.UpperHalfSpace3
open scoped MatrixGroups

namespace LowDimensionalTopology.Tower

variable {ι : Type*} {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {g : ι → SL(2, ℂ)}
  {h : ι → ℝ} {m l : ι → Γ} {τ : ι → ℂ}

/-- A nonzero vector of the lattice is a nonzero number. -/
theorem lattice_ne_zero {t : ℂ} (ht : t.im ≠ 0) {a b c d : ℤ}
    (hdet : a * d - b * c = 1 ∨ a * d - b * c = -1) : (a : ℂ) + b * t ≠ 0 := by
  intro h0
  obtain ⟨hre, him⟩ := Complex.ext_iff.1 h0
  simp only [Complex.add_im, Complex.intCast_im, zero_add, Complex.mul_im, Complex.intCast_re,
    zero_mul, add_zero, Complex.zero_im, mul_eq_zero, ht, or_false, Int.cast_eq_zero] at him
  simp [him] at hre
  rcases hdet with hdet | hdet <;> simp [him, hre] at hdet

/-- The new parameter is not real. -/
theorem im_lattice_div_ne_zero {t : ℂ} (ht : t.im ≠ 0) {a b c d : ℤ}
    (hdet : a * d - b * c = 1 ∨ a * d - b * c = -1) :
    (((c : ℂ) + d * t) / ((a : ℂ) + b * t)).im ≠ 0 := by
  have hne := lattice_ne_zero ht hdet
  rw [Complex.div_im, ← sub_div, div_ne_zero_iff]
  refine ⟨?_, (Complex.normSq_pos.2 hne).ne'⟩
  simp only [Complex.add_im, Complex.intCast_im, zero_add, Complex.mul_im, Complex.intCast_re,
    zero_mul, add_zero, Complex.add_re, Complex.mul_re, sub_zero]
  rw [show (d : ℝ) * t.im * (a + b * t.re) - (c + d * t.re) * (b * t.im) =
    ((a * d - b * c : ℤ) : ℝ) * t.im by push_cast; ring]
  exact mul_ne_zero (by exact_mod_cast (by omega : a * d - b * c ≠ 0)) ht

/-- **Another basis.**  Cusp data for another basis of each lattice, with the same horoballs. -/
theorem exists_isCuspData_basis (hD : IsCuspData Γ g h m l τ) (a b c d : ι → ℤ)
    (hdet : ∀ i, a i * d i - b i * c i = 1 ∨ a i * d i - b i * c i = -1) :
    ∃ (g' : ι → SL(2, ℂ)) (h' : ι → ℝ),
      IsCuspData Γ g' h' (fun i => m i ^ a i * l i ^ b i) (fun i => m i ^ c i * l i ^ d i)
        (fun i => ((c i : ℂ) + d i * τ i) / ((a i : ℂ) + b i * τ i)) ∧
      ∀ i (p : UpperHalfSpace3), (h' i ≤ ((g' i)⁻¹ • p).height ↔ h i ≤ ((g i)⁻¹ • p).height) := by
  set e : ι → ℂ := fun i => (a i : ℂ) + b i * τ i
  have he : ∀ i, e i ≠ 0 := fun i => lattice_ne_zero (hD.tau_im_ne_zero i) (hdet i)
  choose s hs using fun i => IsAlgClosed.exists_pow_nat_eq (e i) two_pos
  have hs0 : ∀ i, s i ≠ 0 := fun i hsi => he i (by rw [← hs i, hsi, zero_pow two_ne_zero])
  set E : ι → SL(2, ℂ) := fun i => dilationMatrix (Units.mk0 (s i) (hs0 i))
  have hEv : ∀ i (v : ℂ) (p : UpperHalfSpace3),
      E i • translationMatrix v • p = translationMatrix (e i * v) • E i • p := by
    intro i v p
    refine UpperHalfSpace3.ext ?_ ?_
    · simp only [E, dilationMatrix_smul_base, translationMatrix_smul_base, Units.val_mk0, hs]
      ring
    · simp only [E, dilationMatrix_smul_height, translationMatrix_smul_height]
  have hN : ∀ i, 0 < Complex.normSq (s i) := fun i => Complex.normSq_pos.2 (hs0 i)
  have hheight : ∀ i (q : UpperHalfSpace3),
      ((g i * E i)⁻¹ • q).height = ((g i)⁻¹ • q).height / Complex.normSq (s i) := by
    intro i q
    rw [eq_div_iff (hN i).ne', show (g i)⁻¹ • q = E i • (g i * E i)⁻¹ • q by
      rw [mul_inv_rev, mul_smul, smul_inv_smul], dilationMatrix_smul_height,
      Units.val_mk0, mul_comm]
  have htrans : ∀ i (x y : ℤ) (w : ℂ) (p : UpperHalfSpace3), e i * w = y * τ i + x →
      (m i ^ x * l i ^ y) • (g i * E i) • p = (g i * E i) • translationMatrix w • p := by
    intro i x y w p hw
    rw [mul_smul (g i) (E i) p, mul_smul (g i) (E i) (translationMatrix w • p), hEv, hw,
      ← inv_smul_eq_iff, hD.lattice_smul, mul_one, inv_smul_smul]
  have hmer : ∀ i p, (m i ^ a i * l i ^ b i) • (g i * E i) • p =
      (g i * E i) • translationMatrix 1 • p := fun i p => htrans i _ _ 1 p (by simp [e]; ring)
  have hlon : ∀ i p, (m i ^ c i * l i ^ d i) • (g i * E i) • p =
      (g i * E i) • translationMatrix (((c i : ℂ) + d i * τ i) / e i) • p :=
    fun i p => htrans i _ _ _ p (by rw [mul_div_cancel₀ _ (he i), add_comm])
  refine ⟨fun i => g i * E i, fun i => h i / Complex.normSq (s i),
    ⟨hD.properlyDiscontinuous, hD.eq_one_of_smul_eq, fun i => div_pos (hD.height_pos i) (hN i),
      fun i => im_lattice_div_ne_zero (hD.tau_im_ne_zero i) (hdet i), hmer, hlon,
      fun i j γ p hi hj => ?_, ?_⟩,
    fun i p => by rw [hheight, div_le_div_iff_of_pos_right (hN i)]⟩
  · rw [hheight, div_le_div_iff_of_pos_right (hN i)] at hi
    rw [hheight, div_le_div_iff_of_pos_right (hN j)] at hj
    obtain ⟨rfl, x, y, hxy⟩ := hD.eq_of_height_le i j γ p hi hj
    obtain ⟨u, v, hu, hv⟩ : ∃ u v : ℤ, a i * u + c i * v = x ∧ b i * u + d i * v = y := by
      rcases hdet i with hd | hd
      · exact ⟨d i * x - c i * y, a i * y - b i * x, by linear_combination x * hd,
          by linear_combination y * hd⟩
      · exact ⟨c i * y - d i * x, b i * x - a i * y, by linear_combination -x * hd,
          by linear_combination -y * hd⟩
    refine ⟨rfl, u, v, ?_⟩
    rw [← inv_mul_eq_one]
    refine hD.eq_one_of_smul_eq _ ((g i * E i) • default) ?_
    rw [mul_smul, inv_smul_eq_iff, hxy, mul_smul _ ((m i ^ c i * l i ^ d i) ^ v),
      zpow_smul_of_translation (hlon i), zpow_smul_of_translation (hmer i)]
    refine Eq.trans ?_
      (htrans i x y ((u : ℂ) + v * (((c i : ℂ) + d i * τ i) / e i)) default ?_).symm
    · refine congrArg ((g i * E i) • ·) (UpperHalfSpace3.ext ?_ (by simp))
      simp only [translationMatrix_smul_base]
      ring
    · rw [mul_add, mul_left_comm _ (v : ℂ), mul_div_cancel₀ _ (he i), ← hu, ← hv]
      simp only [e]
      push_cast
      ring
  · obtain ⟨C, hC, hcov⟩ := hD.exists_isCompact
    refine ⟨C, hC, fun p => ?_⟩
    obtain ⟨γ, hγ | ⟨i, hi⟩⟩ := hcov p
    · exact ⟨γ, Or.inl hγ⟩
    · refine ⟨γ, Or.inr ⟨i, ?_⟩⟩
      rw [hheight]
      exact div_lt_div_of_pos_right hi (hN i)

end LowDimensionalTopology.Tower

end
