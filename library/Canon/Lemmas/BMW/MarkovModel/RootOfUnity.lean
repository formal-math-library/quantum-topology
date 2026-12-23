import Canon.BMW.RootOfUnity
import Canon.Lemmas.BMW.FusionGraph
import Canon.Lemmas.BMW.MarkovModel.Orthogonal
import Canon.Lemmas.BMW.MarkovModel.Symplectic

/-!
# The parameters of the classical groups at roots of unity

At `q = exp (π i / ℓ)` the parameters of the orthogonal and symplectic groups have modulus one, the
value of a loop is real, and the fusion graph is a walk graph for the algebras.

## Main results

* `BWMAlgebra.exists_walkGraph`: the walk graph with the facts about the parameters.
-/

open scoped ComplexConjugate

namespace BWMAlgebra

open BMW BMW.Residues

variable {ℓ : ℕ} {q r : ℂˣ}

/-- The root of unity `exp (π i / ℓ)` by its angle. -/
theorem exp_pi_mul_I_div (ℓ : ℕ) :
    Complex.exp (Real.pi * Complex.I / ℓ) = Complex.exp ((Real.pi / ℓ : ℝ) * Complex.I) := by
  push_cast
  ring_nf

/-- The root of unity lies on the unit circle. -/
theorem conj_of_eq_exp (hq : (q : ℂ) = Complex.exp ((Real.pi / ℓ : ℝ) * Complex.I)) :
    conj (q : ℂ) = (q : ℂ)⁻¹ := by
  rw [hq, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg,
    Complex.exp_neg]

/-- A power of the root of unity less its inverse is twice `i` times a sine. -/
theorem pow_sub_inv_eq (hq : (q : ℂ) = Complex.exp ((Real.pi / ℓ : ℝ) * Complex.I)) (j : ℕ) :
    (q : ℂ) ^ j - ((q : ℂ) ^ j)⁻¹ =
      2 * Complex.I * (Real.sin (Real.pi / ℓ * (j : ℕ)) : ℂ) := by
  rw [← phase_sub_phase_neg, ← zpow_natCast, ← zpow_neg, zpow_eq_phase hq, zpow_eq_phase hq]
  push_cast
  rfl

/-- The difference `q - q⁻¹` at the root of unity. -/
theorem sub_inv_ne_zero (hℓ : 2 ≤ ℓ)
    (hq : (q : ℂ) = Complex.exp ((Real.pi / ℓ : ℝ) * Complex.I)) :
    (q : ℂ) - (q : ℂ)⁻¹ ≠ 0 := by
  have h := pow_sub_inv_eq hq 1
  rw [pow_one, Nat.cast_one, mul_one] at h
  have hℓ' : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hs : 0 < Real.sin (Real.pi / ℓ) := Real.sin_pos_of_pos_of_lt_pi (by positivity)
    (div_lt_self Real.pi_pos (by linarith))
  rw [h]
  exact mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) (Complex.ofReal_ne_zero.2 hs.ne')

/-- The ratio `sin (j π / ℓ) / sin (π / ℓ)` exceeds `2` when `3 ≤ j ≤ ℓ - 3`, and is positive for
`1 ≤ j < ℓ`. -/
theorem sine_ratio_facts {j : ℕ} (hj : 1 ≤ j) (hjℓ : j < ℓ) :
    0 < Real.sin (Real.pi / ℓ * j) / Real.sin (Real.pi / ℓ) ∧
      (3 ≤ j → j + 3 ≤ ℓ → 7 ≤ ℓ → 2 < Real.sin (Real.pi / ℓ * j) / Real.sin (Real.pi / ℓ)) := by
  have hℓ : (0 : ℝ) < ℓ := by exact_mod_cast (by omega : 0 < ℓ)
  set θ := Real.pi / ℓ with hθ
  have hθ0 : 0 < θ := by positivity
  have hπ : θ * ℓ = Real.pi := div_mul_cancel₀ _ hℓ.ne'
  have hpos : ∀ k : ℕ, 1 ≤ k → k < ℓ → 0 < Real.sin (θ * k) := fun k h1 h2 => by
    have h1' : (1 : ℝ) ≤ k := by exact_mod_cast h1
    have h2' : (k : ℝ) < ℓ := by exact_mod_cast h2
    exact Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (by rw [← hπ]; exact mul_lt_mul_of_pos_left h2' hθ0)
  have hs : 0 < Real.sin θ := by simpa using hpos 1 le_rfl (by omega)
  refine ⟨div_pos (hpos j hj hjℓ) hs, fun h3 hj3 h7 => ?_⟩
  rw [lt_div_iff₀ hs]
  have h3' : (3 : ℝ) ≤ j := by exact_mod_cast h3
  have hj3' : (j : ℝ) + 3 ≤ ℓ := by exact_mod_cast hj3
  have h7' : (7 : ℝ) ≤ ℓ := by exact_mod_cast h7
  have hθ7 : θ * 7 ≤ Real.pi := by rw [← hπ]; exact mul_le_mul_of_nonneg_left h7' hθ0.le
  have hsmall : 2 * Real.sin θ < 1 := by
    have h := Real.sin_lt_sin_of_lt_of_le_pi_div_two (x := θ) (y := Real.pi / 6)
      (by linarith) (by linarith) (by linarith)
    rw [Real.sin_pi_div_six] at h
    linarith
  have htriple : Real.sin (θ * 3) ≤ Real.sin (θ * j) := by
    have hlast : θ * j + θ * 3 ≤ Real.pi := by
      rw [← hπ, ← mul_add]
      exact mul_le_mul_of_nonneg_left hj3' hθ0.le
    have h3j : θ * 3 ≤ θ * j := mul_le_mul_of_nonneg_left h3' hθ0.le
    rcases le_total (θ * j) (Real.pi / 2) with h | h
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h h3j
    · rw [← Real.sin_pi_sub (θ * j)]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  rw [mul_comm θ 3, Real.sin_three_mul] at htriple
  nlinarith [mul_pos hs (show (0 : ℝ) < 1 - 4 * Real.sin θ ^ 2 by nlinarith)]

/-- The walk graph with the facts about the parameters that the proof uses. -/
theorem exists_walkGraph (t : ClassicalGroup) (m : ℕ) (hm : 3 ≤ m)
    (ht : t = .orthogonal m ∨ ∃ k, m = 2 * k ∧ t = .symplectic (2 * k)) (hℓ : 2 * m + 6 < ℓ)
    (heven : t.isSymplectic = true → Even ℓ)
    (hq : (q : ℂ) = Complex.exp ((Real.pi / ℓ : ℝ) * Complex.I)) (hr : r = t.parameter q) :
    conj (r : ℂ) = (r : ℂ)⁻¹ ∧ loopValue (r : ℂ) q ≠ 0 ∧ loopValue (r : ℂ) q ^ 2 ≠ 1 ∧
      ∃ (Γ : WalkGraph r q) (φ : Γ.V → YoungDiagram), Γ.IsPositive ∧ Function.Injective φ ∧
        φ Γ.root = ⊥ ∧
        ∀ lam mu, FusionAdj t ℓ lam mu ↔ ∃ a b, b ∈ Γ.nbr a ∧ φ a = lam ∧ φ b = mu := by
  have hqc := conj_of_eq_exp hq
  have hden := pow_sub_inv_eq hq 1
  rw [pow_one, Nat.cast_one, mul_one] at hden
  have hloop : ∀ j : ℕ,
      ((q : ℂ) ^ j - ((q : ℂ) ^ j)⁻¹) / ((q : ℂ) - (q : ℂ)⁻¹) =
        ((Real.sin (Real.pi / ℓ * j) / Real.sin (Real.pi / ℓ) : ℝ) : ℂ) := fun j => by
    rw [pow_sub_inv_eq hq, hden, mul_div_mul_left _ _ (mul_ne_zero two_ne_zero Complex.I_ne_zero),
      Complex.ofReal_div]
  rcases ht with rfl | ⟨k, rfl, rfl⟩
  · have hr' : (r : ℂ) = (q : ℂ) ^ (m - 1) := by
      rw [hr, ← Units.val_pow_eq_pow_val]
      rfl
    have hm1 : m + 1 ≤ ℓ := by omega
    have hgt := (sine_ratio_facts (ℓ := ℓ) (j := m - 1) (by omega) (by omega)).1
    have hx : loopValue (r : ℂ) q =
        ((Real.sin (Real.pi / ℓ * (m - 1 : ℕ)) / Real.sin (Real.pi / ℓ) + 1 : ℝ) : ℂ) := by
      rw [loopValue, hr', hloop, Complex.ofReal_add, Complex.ofReal_one]
    refine ⟨by rw [hr', map_pow, hqc, inv_pow], ?_, ?_,
      BMW.Orthogonal.walkGraph hm hm1 hq hr', vertexDiagram _,
      BMW.Orthogonal.isPositive_walkGraph hm hm1 hq hr', vertexDiagram_injective _,
      rowsDiagram_zero _, fusionAdj_orthogonal hm hm1⟩
    · rw [hx]
      exact Complex.ofReal_ne_zero.2 (by linarith)
    · rw [hx, ← Complex.ofReal_pow, Ne, Complex.ofReal_eq_one]
      intro h
      nlinarith
  · have hr' : (r : ℂ) = -(q : ℂ) ^ (2 * k + 1) := by
      rw [hr, ← Units.val_pow_eq_pow_val, ← Units.val_neg]
      rfl
    have hk : 1 ≤ k := by omega
    have hkl : 2 * k + 4 ≤ ℓ := by omega
    have hev := heven rfl
    have hgt := (sine_ratio_facts (ℓ := ℓ) (j := 2 * k + 1) (by omega) (by omega)).2 (by omega)
      (by omega) (by omega)
    have hx : loopValue (r : ℂ) q = ((-(Real.sin (Real.pi / ℓ * (2 * k + 1 : ℕ)) /
        Real.sin (Real.pi / ℓ)) + 1 : ℝ) : ℂ) := by
      rw [loopValue, hr', inv_neg, neg_sub_neg, Complex.ofReal_add, Complex.ofReal_neg,
        Complex.ofReal_one, ← hloop, ← neg_div, neg_sub]
    refine ⟨by rw [hr', map_neg, map_pow, hqc, inv_pow, inv_neg], ?_, ?_,
      BMW.Symplectic.walkGraph hk hkl hev hq hr', vertexDiagram _,
      BMW.Symplectic.isPositive_walkGraph hk hkl hev hq hr', vertexDiagram_injective _,
      rowsDiagram_zero _, ?_⟩
    · rw [hx]
      exact Complex.ofReal_ne_zero.2 (by linarith)
    · rw [hx, ← Complex.ofReal_pow, Ne, Complex.ofReal_eq_one]
      intro h
      nlinarith
    · exact fusionAdj_symplectic hk (by omega) hev

end BWMAlgebra
