/-
The radial limits of the trefoil give Kashaev's invariant only up to a root of unity.
-/
import Canon.QuantumModular.Form.Proofs.TorusKnot

/-!
# The framing factor in the radial limits of torus knots

Kashaev's invariant of a torus knot `T(s,t)` with framing `0` is a radial limit of an Eichler
integral only after a multiplication with the root of unity `ζ ^ ((s - 1) * (t - 1) / 2)`.  For the
right-handed trefoil and `N = 2` this root of unity is `-1`: the invariant is `-3` and the radial
limit gives `3`.

## Main results

* `QuantumModular.ofLink_torusKnot_two_three_two`: the invariant of the trefoil at `N = 2`.
* `QuantumModular.not_forall_ofLink_torusKnot_eq_radialLimit`: the formula without the root of unity
  is false.
-/

open Filter Topology Complex

namespace QuantumModular

/-- Kashaev's invariant of the right-handed trefoil at `N = 2` is `-3`. -/
theorem ofLink_torusKnot_two_three_two (h : Int.gcd ((2 : ℕ) : ℤ) ((3 : ℕ) : ℤ) = 1) :
    Kashaev.ofLink (Knot.torusKnot (2 : ℕ) (3 : ℕ) h) 2 = -3 := by
  have hζ : exp (2 * Real.pi * I / (2 : ℕ)) = -1 := by
    rw [show 2 * (Real.pi : ℂ) * I / (2 : ℕ) = Real.pi * I by push_cast; ring, exp_pi_mul_I]
  rw [ofLink_torusKnot_two_three h 2 one_le_two, hζ]
  norm_num [Finset.sum_range_succ, Finset.prod_range_succ]

/-- **Kashaev's invariant of a torus knot is not the radial limit itself.**  The formula of Hikami
and Kirillov fails for the invariant with framing `0` if the root of unity
`ζ ^ ((s - 1) * (t - 1) / 2)` is left out, as the right-handed trefoil shows at `N = 2`. -/
theorem not_forall_ofLink_torusKnot_eq_radialLimit :
    ¬ ∀ (s t : ℕ) (h : Int.gcd (s : ℤ) (t : ℤ) = 1), 2 ≤ s → 2 ≤ t → ∃ f : ℚ → ℂ,
      (∀ x : ℚ, Tendsto (fun y : ℝ => ∑' n : ℕ, (n : ℂ) * minimalModelSign s t (s - 1) 1 n *
          exp (2 * Real.pi * I * ((x : ℂ) + y * I) * n ^ 2 / (4 * s * t))) (𝓝[>] 0) (𝓝 (f x))) ∧
        ∀ N : ℕ, 1 ≤ N → Kashaev.ofLink (Knot.torusKnot s t h) N =
          -(1 / 2) * exp (-(2 * Real.pi * I * (s * t - s - t : ℕ) ^ 2) / (4 * s * t * N)) *
            f (1 / N) := by
  intro H
  have h : Int.gcd ((2 : ℕ) : ℤ) ((3 : ℕ) : ℤ) = 1 := by decide
  obtain ⟨f, hf, hN⟩ := H 2 3 h le_rfl (by norm_num)
  obtain ⟨-, -, -, -, -, f', hf', hN', -⟩ :=
    kashaev_torusKnot_radialLimit_proved 2 3 le_rfl (by norm_num) h
  have hff : f (1 / (2 : ℕ)) = f' (1 / (2 : ℕ)) := tendsto_nhds_unique (hf _) (hf' _)
  have hζ : exp (2 * Real.pi * I / (2 : ℕ)) = -1 := by
    rw [show 2 * (Real.pi : ℂ) * I / (2 : ℕ) = Real.pi * I by push_cast; ring, exp_pi_mul_I]
  have h1 := hN 2 one_le_two
  have h2 := (hN' 2 one_le_two).1
  rw [hff] at h1
  rw [← h1, hζ, ofLink_torusKnot_two_three_two] at h2
  norm_num at h2

end QuantumModular
