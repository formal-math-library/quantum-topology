import Canon.JonesApproximation.AdditiveProblem
import Canon.Braid.Plat.Sanity
import Canon.Lemmas.JonesApproximation.Values

/-!
# Tests for the additive approximation problem for the Jones polynomial

* The point of evaluation: the square root of the variable takes the value `A⁻² = -e^{πi/k}`,
  whose square is `e^{2πi/k}`, and `d = -A² - A⁻² = 2 cos(π/k)`, which is positive from `k = 3`
  on and equals `-2` and `0` at `k = 1` and `k = 2`.
* Values: the unlinks, as closures of words without letters, have the value `d ^ (c - 1)` for `c`
  components; the right-handed trefoil has the value `t + t³ - t⁴`, which is `√3 i` at `k = 6`,
  and the left-handed trefoil `-√3 i`; the two Hopf links have the values `i` and `-i` at `k = 6`.
* Trace closures: the window of the unknot on one strand is the disc of radius `ε` around `1`;
  for the unlink on `n` strands it is the disc of radius `ε d ^ (n - 1)` around `d ^ (n - 1)`, so
  that with `ε = 1` the number `0` is not a valid output; for the trefoil at `k = 6` the window
  is the disc of radius `√3 ε` around `√3 i`, and the three variables of the polynomial are told
  apart; the number `i` is a valid output for the right-handed trefoil and not for the
  left-handed one.
* Plat closures: the window in closed form, of radius `ε d ^ n / sin(π/k)` on `2n` strands;
  the unknot at `k = 4`; the Hopf link at `k = 6`, where the orientation that is part of the
  input decides whether `i` is a valid output; reversing every component changes nothing; the
  window of the statement of Theorem 1.3 of Aharonov, Jones and Landau is a case of the problem.
* For both closures: for `k ≥ 3` the valid outputs form an open disc around the value of the
  Jones polynomial, whose radius depends on the number of strands, on `k` and on the number of
  letters alone; there is a valid output exactly when `k ≥ 3` and the polynomial takes a
  positive value, and then the value itself is one; a larger polynomial gives fewer valid
  outputs.
-/

namespace JonesApproximation

namespace AdditiveProblemSanity

open LaurentPolynomial

/-! ### The point of evaluation -/

/-- The value of the Jones polynomial is its image under the ring homomorphism that sends the
variable, the square root of `t`, to `A⁻²`. -/
theorem jonesValue_eq (k : ℕ) (D : Diagram.PD) (o : D.Orientation) :
    jonesValue k D o = eval₂ (Int.castRingHom ℂ) (sqrtUnit k) (LinkPoly.jones D o) :=
  rfl

/-- Value. The square root of the variable is given the value `A⁻² = -e^{πi/k}`, and its square
is the point `t = e^{2πi/k}`. -/
theorem sqrtUnit_eq (k : ℕ) :
    (sqrtUnit k : ℂ) = (JonesRep.kauffmanA k)⁻¹ ^ 2 ∧
      (sqrtUnit k : ℂ) = -Complex.exp ((Real.pi / k : ℝ) * Complex.I) ∧
      (sqrtUnit k : ℂ) ^ 2 = Complex.exp (2 * Real.pi * Complex.I / k) :=
  ⟨rfl, sqrtUnit_val k, sqrtUnit_val_sq k⟩

/-- Property. The number `d = -A² - A⁻²` is `2 cos(π/k)`, and it is positive for `k ≥ 3`. -/
theorem loopValue_eq (k : ℕ) :
    -JonesRep.kauffmanA k ^ 2 - (JonesRep.kauffmanA k)⁻¹ ^ 2 =
        ((2 * Real.cos (Real.pi / k) : ℝ) : ℂ) ∧
      (3 ≤ k → 0 < 2 * Real.cos (Real.pi / k)) := by
  refine ⟨?_, two_mul_cos_pos⟩
  linear_combination -JonesRep.kauffmanA_sq_add_inv_sq k

/-- Values. `d = 1` at `k = 3`, `d = √2` at `k = 4` and `d = √3` at `k = 6`; below the range of
the problem, `d = -2` at `k = 1` and `d = 0` at `k = 2`. -/
theorem loopValue_values :
    2 * Real.cos (Real.pi / ((3 : ℕ) : ℝ)) = 1 ∧
      2 * Real.cos (Real.pi / ((4 : ℕ) : ℝ)) = Real.sqrt 2 ∧
      2 * Real.cos (Real.pi / ((6 : ℕ) : ℝ)) = Real.sqrt 3 ∧
      2 * Real.cos (Real.pi / ((1 : ℕ) : ℝ)) = -2 ∧
      2 * Real.cos (Real.pi / ((2 : ℕ) : ℝ)) = 0 := by
  refine ⟨?_, two_mul_cos_four.1, two_mul_cos_six.1, ?_, ?_⟩
  · rw [show Real.pi / ((3 : ℕ) : ℝ) = Real.pi / 3 by push_cast; ring, Real.cos_pi_div_three]
    norm_num
  · rw [show Real.pi / ((1 : ℕ) : ℝ) = Real.pi by push_cast; ring, Real.cos_pi]
    norm_num
  · rw [show Real.pi / ((2 : ℕ) : ℝ) = Real.pi / 2 by push_cast; ring, Real.cos_pi_div_two]
    norm_num

/-! ### Values of the Jones polynomial -/

/-- Value. The trace closure of the word without letters on `n + 1` strands, the unlink of
`n + 1` components, has the value `d ^ n`; for `n = 0`, the unknot, this is `1`. -/
theorem jonesValue_closureDiagram_nil (k n : ℕ) :
    jonesValue k (Braid.closureDiagram ([] : List (Fin (n + 1 - 1) × Bool)))
      (Braid.closureOrientation []) = ((2 * Real.cos (Real.pi / k) : ℝ) : ℂ) ^ n :=
  eval₂_sqrtUnit_jones_closureDiagram_nil k n

/-- Value. The plat closure of the word without letters on `2(n + 1)` strands, the unlink of
`n + 1` components, has the value `d ^ n`, whatever its orientation. -/
theorem jonesValue_platClosure_nil (k n : ℕ) (o : (Braid.platClosure (n + 1) []).Orientation) :
    jonesValue k (Braid.platClosure (n + 1) []) o =
      ((2 * Real.cos (Real.pi / k) : ℝ) : ℂ) ^ n :=
  eval₂_sqrtUnit_jones_platClosure_nil k n o

/-- Value. The right-handed trefoil, the trace closure of the cube of the generator on two
strands, has the value `t + t³ - t⁴` at `t = e^{2πi/k}`. -/
theorem jonesValue_trefoil (k : ℕ) :
    jonesValue k
        (Braid.closureDiagram ([(0, true), (0, true), (0, true)] : List (Fin (2 - 1) × Bool)))
        (Braid.closureOrientation _) =
      Complex.exp (2 * Real.pi * Complex.I / k) + Complex.exp (2 * Real.pi * Complex.I / k) ^ 3 -
        Complex.exp (2 * Real.pi * Complex.I / k) ^ 4 := by
  have h : ∀ j : ℕ, Complex.exp ((((2 * j : ℕ) : ℤ) * (Real.pi / k) : ℝ) * Complex.I) =
      Complex.exp (2 * Real.pi * Complex.I / k) ^ j := by
    intro j
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [jonesValue_eq, jones_closureDiagram_trefoil, map_sub, map_add, eval₂_sqrtUnit_T,
    eval₂_sqrtUnit_T, eval₂_sqrtUnit_T]
  have h1 := h 1
  have h3 := h 3
  have h4 := h 4
  norm_num at h1 h3 h4 ⊢
  rw [h1, h3, h4]

/-- Value. At `k = 6` the right-handed trefoil has the value `√3 i`, and the left-handed trefoil,
the trace closure of the cube of the inverse of the generator, has the value `-√3 i`. -/
theorem jonesValue_trefoil_six :
    jonesValue 6
        (Braid.closureDiagram ([(0, true), (0, true), (0, true)] : List (Fin (2 - 1) × Bool)))
        (Braid.closureOrientation _) = (Real.sqrt 3 : ℝ) * Complex.I ∧
      jonesValue 6
        (Braid.closureDiagram ([(0, false), (0, false), (0, false)] : List (Fin (2 - 1) × Bool)))
        (Braid.closureOrientation _) = -((Real.sqrt 3 : ℝ) * Complex.I) :=
  ⟨eval₂_sqrtUnit_six_jones_trefoil, eval₂_sqrtUnit_six_jones_leftTrefoil⟩

/-- Value. At `k = 6` the Hopf link, the plat closure of the square of the middle generator on
four strands, has the value `i` when both components run down through the crossings, and the
value `-i` when one component is reversed. -/
theorem jonesValue_hopf_six :
    jonesValue 6 (Braid.platClosure 2 [(1, true), (1, true)]) Braid.PlatSanity.hopfDown =
        Complex.I ∧
      jonesValue 6 (Braid.platClosure 2 [(1, true), (1, true)]) Braid.PlatSanity.hopfOpposite =
        -Complex.I := by
  constructor
  · rw [jonesValue_eq, Braid.PlatSanity.jones_platClosure.2.2.1, eval₂_sqrtUnit_six_hopf]
  · rw [jonesValue_eq, Braid.PlatSanity.jones_platClosure.2.2.2.1,
      eval₂_sqrtUnit_six_hopf_reversed]

/-! ### Trace closures -/

section Trace

variable (p : MvPolynomial (Fin 3) ℝ)

/-- Value. The trace closure of the word without letters on `n + 1` strands is the unlink of
`n + 1` components, with the value `d ^ n`: for `k ≥ 3` the valid outputs are the numbers at
distance less than `ε d ^ n` from `d ^ n`, where `ε = 1 / p(n + 1, k, 0)`. -/
theorem additiveJonesProblem_trace_nil (k n : ℕ) (r : ℂ) :
    additiveJonesProblem p k (.inl ⟨(n + 1), []⟩) r ↔
      3 ≤ k ∧ ‖r - ((2 * Real.cos (Real.pi / k) : ℝ) : ℂ) ^ n‖ <
        1 / MvPolynomial.eval ![(n : ℝ) + 1, (k : ℝ), 0] p *
          (2 * Real.cos (Real.pi / k)) ^ n := by
  simp only [additiveJonesProblem]
  rw [jonesValue_closureDiagram_nil]
  simp

/-- Value. On one strand the word without letters closes to the unknot, with `V = 1`: for
`k ≥ 3` the valid outputs are the numbers at distance less than `ε = 1 / p(1, k, 0)` from `1`. -/
theorem additiveJonesProblem_trace_unknot (k : ℕ) (r : ℂ) :
    additiveJonesProblem p k (.inl ⟨1, []⟩) r ↔
      3 ≤ k ∧ ‖r - 1‖ < 1 / MvPolynomial.eval ![1, (k : ℝ), 0] p := by
  simpa using additiveJonesProblem_trace_nil p k 0 r

/-- Example and non-example. With `ε = 1` the value `1` of the unknot is a valid output at
`k = 3`, the least `k` of the problem, and it is not one at `k = 2`. -/
theorem additiveJonesProblem_trace_unknot_three :
    additiveJonesProblem 1 3 (.inl ⟨1, []⟩) 1 ∧ ¬ additiveJonesProblem 1 2 (.inl ⟨1, []⟩) 1 := by
  rw [additiveJonesProblem_trace_unknot, additiveJonesProblem_trace_unknot]
  norm_num

/-- Example and non-example. Take `ε = 1` and `k = 4`, where `d = √2`. For the unlink of two
components on two strands the number `1` is a valid output, and `0`, at distance exactly `d`
from the value `d`, is not. On three strands the value is `d² = 2`: again `1` is a valid output
and `0` is not. -/
theorem additiveJonesProblem_trace_unlink_four :
    additiveJonesProblem 1 4 (.inl ⟨2, []⟩) 1 ∧ ¬ additiveJonesProblem 1 4 (.inl ⟨2, []⟩) 0 ∧
      additiveJonesProblem 1 4 (.inl ⟨3, []⟩) 1 ∧ ¬ additiveJonesProblem 1 4 (.inl ⟨3, []⟩) 0 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs1 : 1 < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have e1 : ∀ r : ℂ, additiveJonesProblem 1 4 (.inl ⟨2, []⟩) r ↔
      ‖r - (Real.sqrt 2 : ℝ)‖ < Real.sqrt 2 := by
    intro r
    have h := additiveJonesProblem_trace_nil 1 4 1 r
    rw [two_mul_cos_four.1] at h
    simpa using h
  have e2 : ∀ r : ℂ, additiveJonesProblem 1 4 (.inl ⟨3, []⟩) r ↔ ‖r - 2‖ < 2 := by
    intro r
    have h := additiveJonesProblem_trace_nil 1 4 2 r
    rw [two_mul_cos_four.1, ← Complex.ofReal_pow, hs] at h
    simpa using h
  rw [e1, e1, e2, e2, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, abs_of_neg (by linarith), zero_sub, norm_neg, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by linarith)]
  norm_num

/-- Value. At `k = 6`, where `d = √3`, the right-handed trefoil, the closure of a word of three
letters on two strands, has the value `√3 i`: the valid outputs are the numbers at distance less
than `√3 / p(2, 6, 3)` from `√3 i`. For the left-handed trefoil they are the numbers at the same
distance from `-√3 i`. -/
theorem additiveJonesProblem_trace_trefoil_six (r : ℂ) :
    (additiveJonesProblem p 6 (.inl ⟨2, [(0, true), (0, true), (0, true)]⟩) r ↔
        ‖r - (Real.sqrt 3 : ℝ) * Complex.I‖ <
          Real.sqrt 3 / MvPolynomial.eval ![2, 6, 3] p) ∧
      (additiveJonesProblem p 6 (.inl ⟨2, [(0, false), (0, false), (0, false)]⟩) r ↔
        ‖r + (Real.sqrt 3 : ℝ) * Complex.I‖ <
          Real.sqrt 3 / MvPolynomial.eval ![2, 6, 3] p) := by
  simp only [additiveJonesProblem]
  rw [jonesValue_trefoil_six.1, jonesValue_trefoil_six.2, two_mul_cos_six.1, sub_neg_eq_add]
  norm_num [inv_mul_eq_div]

/-- Property. The three variables of the polynomial stand for the number of strands, for `k` and
for the number of letters, in this order: for the trefoil at `k = 6` the polynomials `x₀`, `x₁`
and `x₂` give the radii `√3 / 2`, `√3 / 6` and `√3 / 3`. -/
theorem additiveJonesProblem_trace_trefoil_six_X (r : ℂ) :
    (additiveJonesProblem (MvPolynomial.X 0) 6 (.inl ⟨2, [(0, true), (0, true), (0, true)]⟩) r ↔
        ‖r - (Real.sqrt 3 : ℝ) * Complex.I‖ < Real.sqrt 3 / 2) ∧
      (additiveJonesProblem (MvPolynomial.X 1) 6 (.inl ⟨2, [(0, true), (0, true), (0, true)]⟩) r ↔
        ‖r - (Real.sqrt 3 : ℝ) * Complex.I‖ < Real.sqrt 3 / 6) ∧
      (additiveJonesProblem (MvPolynomial.X 2) 6 (.inl ⟨2, [(0, true), (0, true), (0, true)]⟩) r ↔
        ‖r - (Real.sqrt 3 : ℝ) * Complex.I‖ < Real.sqrt 3 / 3) := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [(additiveJonesProblem_trace_trefoil_six _ r).1] <;> simp

/-- Example and non-example. With `ε = 1` at `k = 6` the number `i` is a valid output for the
right-handed trefoil, whose value is `√3 i`, and it is not one for the left-handed trefoil, whose
value is `-√3 i`: the problem tells a generator from its inverse. -/
theorem additiveJonesProblem_trace_trefoil_chirality :
    additiveJonesProblem 1 6 (.inl ⟨2, [(0, true), (0, true), (0, true)]⟩) Complex.I ∧
      ¬ additiveJonesProblem 1 6 (.inl ⟨2, [(0, false), (0, false), (0, false)]⟩) Complex.I := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs1 : 1 < Real.sqrt 3 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have e1 : Complex.I - (Real.sqrt 3 : ℝ) * Complex.I =
      ((1 - Real.sqrt 3 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have e2 : Complex.I + (Real.sqrt 3 : ℝ) * Complex.I =
      ((1 + Real.sqrt 3 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [(additiveJonesProblem_trace_trefoil_six 1 Complex.I).1,
    (additiveJonesProblem_trace_trefoil_six 1 Complex.I).2, e1, e2, norm_mul, norm_mul,
    Complex.norm_I, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_neg (by linarith), abs_of_pos (by linarith)]
  constructor <;> norm_num

/-- Property. The problem has the source's domain: there is a valid output exactly when `k ≥ 3`
and the polynomial takes a positive value at `(n, k, m)`, and then the value of the Jones
polynomial itself is one. -/
theorem exists_additiveJonesProblem_trace_iff (k n : ℕ) (w : List (Fin (n - 1) × Bool)) :
    ((∃ r, additiveJonesProblem p k (.inl ⟨n, w⟩) r) ↔
        3 ≤ k ∧ 0 < MvPolynomial.eval ![(n : ℝ), (k : ℝ), (w.length : ℝ)] p) ∧
      ((∃ r, additiveJonesProblem p k (.inl ⟨n, w⟩) r) ↔
        additiveJonesProblem p k (.inl ⟨n, w⟩)
          (jonesValue k (Braid.closureDiagram w) (Braid.closureOrientation w))) := by
  have key : ∀ r, additiveJonesProblem p k (.inl ⟨n, w⟩) r →
      3 ≤ k ∧ 0 < MvPolynomial.eval ![(n : ℝ), (k : ℝ), (w.length : ℝ)] p := by
    rintro r ⟨hk, hr⟩
    refine ⟨hk, ?_⟩
    have h := (norm_nonneg _).trans_lt hr
    rwa [mul_pos_iff_of_pos_right (zpow_pos (two_mul_cos_pos hk) _), one_div_pos] at h
  have self : 3 ≤ k ∧ 0 < MvPolynomial.eval ![(n : ℝ), (k : ℝ), (w.length : ℝ)] p →
      additiveJonesProblem p k (.inl ⟨n, w⟩)
        (jonesValue k (Braid.closureDiagram w) (Braid.closureOrientation w)) := by
    rintro ⟨hk, hp⟩
    refine ⟨hk, ?_⟩
    rw [sub_self, norm_zero]
    exact mul_pos (one_div_pos.2 hp) (zpow_pos (two_mul_cos_pos hk) _)
  exact ⟨⟨fun ⟨r, hr⟩ => key r hr, fun h => ⟨_, self h⟩⟩,
    ⟨fun ⟨r, hr⟩ => self (key r hr), fun h => ⟨_, h⟩⟩⟩

/-- Property. A polynomial with larger values gives a smaller `ε` and fewer valid outputs. -/
theorem additiveJonesProblem_trace_of_eval_le (q : MvPolynomial (Fin 3) ℝ) (k n : ℕ)
    (w : List (Fin (n - 1) × Bool)) (r : ℂ)
    (h0 : 0 < MvPolynomial.eval ![(n : ℝ), (k : ℝ), (w.length : ℝ)] q)
    (hle : MvPolynomial.eval ![(n : ℝ), (k : ℝ), (w.length : ℝ)] q ≤
      MvPolynomial.eval ![(n : ℝ), (k : ℝ), (w.length : ℝ)] p)
    (h : additiveJonesProblem p k (.inl ⟨n, w⟩) r) : additiveJonesProblem q k (.inl ⟨n, w⟩) r :=
  ⟨h.1, h.2.trans_le (mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le h0 hle)
    (zpow_pos (two_mul_cos_pos h.1) _).le)⟩

/-- Property. The approximation is additive: for `k ≥ 3` the valid outputs form the open disc
around the value of the Jones polynomial whose radius `ε d ^ (n - 1)` is fixed by the number of
strands, by `k` and by the number of letters. So for two words of the same length on the same
strands, a shift of the value by `z` is a valid output for the one exactly when it is for the
other. -/
theorem additiveJonesProblem_trace_additive {k : ℕ} (hk : 3 ≤ k) (n : ℕ)
    (w w' : List (Fin (n - 1) × Bool)) (hm : w.length = w'.length) (z : ℂ) :
    {r | additiveJonesProblem p k (.inl ⟨n, w⟩) r} =
        Metric.ball (jonesValue k (Braid.closureDiagram w) (Braid.closureOrientation w))
          (1 / MvPolynomial.eval ![(n : ℝ), (k : ℝ), (w.length : ℝ)] p *
            (2 * Real.cos (Real.pi / k)) ^ ((n : ℤ) - 1)) ∧
      (additiveJonesProblem p k (.inl ⟨n, w⟩)
          (jonesValue k (Braid.closureDiagram w) (Braid.closureOrientation w) + z) ↔
        additiveJonesProblem p k (.inl ⟨n, w'⟩)
          (jonesValue k (Braid.closureDiagram w') (Braid.closureOrientation w') + z)) := by
  constructor
  · ext r
    rw [Metric.mem_ball, dist_eq_norm]
    exact and_iff_right hk
  · simp only [additiveJonesProblem]
    rw [add_sub_cancel_left, add_sub_cancel_left, hm]

end Trace

/-! ### Plat closures -/

section Plat

variable (p : MvPolynomial (Fin 3) ℝ)

/-- Property. The window in closed form. For `k ≥ 3` the renormalisation of the path model on
`2n` strands is `N = d ^ (2n) sin(π/k)`, so that the valid outputs are the numbers at distance
less than `ε d ^ n / sin(π/k)` from the value of the Jones polynomial. -/
theorem additiveJonesProblem_plat_iff (k n : ℕ) (w : List (Fin (2 * n - 1) × Bool))
    (o : (Braid.platClosure n w).Orientation) (r : ℂ) :
    additiveJonesProblem p k (.inr ⟨n, w, o⟩) r ↔
      3 ≤ k ∧ ‖r - jonesValue k (Braid.platClosure n w) o‖ <
        1 / MvPolynomial.eval ![(2 * n : ℝ), (k : ℝ), (w.length : ℝ)] p *
          ((2 * Real.cos (Real.pi / k)) ^ n / Real.sin (Real.pi / k)) := by
  simp only [additiveJonesProblem]
  refine and_congr_right fun hk => ?_
  rw [mul_div_assoc, two_mul_cos_pow_div_normFactor hk]

/-- Value. The plat closure of the word without letters on `2(n + 1)` strands is the unlink of
`n + 1` components, with the value `d ^ n` for every orientation: for `k ≥ 3` the valid outputs
are the numbers at distance less than `ε d ^ (n + 1) / sin(π/k)` from `d ^ n`, where
`ε = 1 / p(2(n + 1), k, 0)`. -/
theorem additiveJonesProblem_plat_nil (k n : ℕ) (o : (Braid.platClosure (n + 1) []).Orientation)
    (r : ℂ) :
    additiveJonesProblem p k (.inr ⟨(n + 1), [], o⟩) r ↔
      3 ≤ k ∧ ‖r - ((2 * Real.cos (Real.pi / k) : ℝ) : ℂ) ^ n‖ <
        1 / MvPolynomial.eval ![2 * ((n : ℝ) + 1), (k : ℝ), 0] p *
          ((2 * Real.cos (Real.pi / k)) ^ (n + 1) / Real.sin (Real.pi / k)) := by
  rw [additiveJonesProblem_plat_iff, jonesValue_platClosure_nil]
  simp

/-- Value. At `k = 4`, where `d = √2` and `N = √2` on two strands, the plat closure of the word
without letters on two strands is the unknot: the valid outputs are the numbers at distance less
than `2 ε = 2 / p(2, 4, 0)` from `1`. -/
theorem additiveJonesProblem_plat_unknot_four (o : (Braid.platClosure 1 []).Orientation) (r : ℂ) :
    additiveJonesProblem p 4 (.inr ⟨1, [], o⟩) r ↔
      ‖r - 1‖ < 2 / MvPolynomial.eval ![2, 4, 0] p := by
  have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have h := additiveJonesProblem_plat_nil p 4 0 o r
  rw [two_mul_cos_four.1, two_mul_cos_four.2] at h
  rw [h]
  have e : Real.sqrt 2 ^ (0 + 1) / (Real.sqrt 2 / 2) = 2 := by
    rw [zero_add, pow_one]
    field_simp
  rw [e]
  norm_num [inv_mul_eq_div]

/-- Example and non-example. With `ε = 1` at `k = 4` the window of the unknot is the open disc of
radius `2` around `1`: the number `0` is a valid output; `3` and `-1`, at distance exactly `2`,
are not. -/
theorem additiveJonesProblem_plat_unknot_four_one (o : (Braid.platClosure 1 []).Orientation) :
    additiveJonesProblem 1 4 (.inr ⟨1, [], o⟩) 0 ∧ ¬ additiveJonesProblem 1 4 (.inr ⟨1, [], o⟩) 3 ∧
      ¬ additiveJonesProblem 1 4 (.inr ⟨1, [], o⟩) (-1) := by
  rw [additiveJonesProblem_plat_unknot_four, additiveJonesProblem_plat_unknot_four,
    additiveJonesProblem_plat_unknot_four]
  norm_num

/-- Example and non-example. At `k = 3`, the least `k` of the problem, `d = 1` and
`N = sin(π/3) = √3 / 2`: with `ε = 1` the value `1` of the unknot is a valid output. It is not
one at `k = 2`. -/
theorem additiveJonesProblem_plat_unknot_three (o : (Braid.platClosure 1 []).Orientation) :
    additiveJonesProblem 1 3 (.inr ⟨1, [], o⟩) 1 ∧
      ¬ additiveJonesProblem 1 2 (.inr ⟨1, [], o⟩) 1 := by
  rw [additiveJonesProblem_plat_nil, additiveJonesProblem_plat_nil, loopValue_values.1]
  norm_num

/-- Value. At `k = 6`, where `d = √3` and `sin(π/6) = 1/2`, the Hopf link is the plat closure of
a word of two letters on four strands, and the radius of the window is `6 ε = 6 / p(4, 6, 2)`.
When both components run down through the crossings the valid outputs are the numbers at
distance less than this from `i`; when one component is reversed, from `-i`. -/
theorem additiveJonesProblem_plat_hopf_six (r : ℂ) :
    (additiveJonesProblem p 6 (.inr ⟨2, [(1, true), (1, true)], Braid.PlatSanity.hopfDown⟩) r ↔
        ‖r - Complex.I‖ < 6 / MvPolynomial.eval ![4, 6, 2] p) ∧
      (additiveJonesProblem p 6
          (.inr ⟨2, [(1, true), (1, true)], Braid.PlatSanity.hopfOpposite⟩) r ↔
        ‖r + Complex.I‖ < 6 / MvPolynomial.eval ![4, 6, 2] p) := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [additiveJonesProblem_plat_iff, additiveJonesProblem_plat_iff, jonesValue_hopf_six.1,
    jonesValue_hopf_six.2, two_mul_cos_six.1, two_mul_cos_six.2, hs, sub_neg_eq_add]
  norm_num [inv_mul_eq_div]

/-- Property. The three variables of the polynomial stand for the number of strands, for `k` and
for the number of letters, in this order: for the Hopf link at `k = 6` the polynomials `x₀`, `x₁`
and `x₂` give the radii `6 / 4`, `6 / 6` and `6 / 2`. -/
theorem additiveJonesProblem_plat_hopf_six_X (r : ℂ) :
    (additiveJonesProblem (MvPolynomial.X 0) 6
        (.inr ⟨2, [(1, true), (1, true)], Braid.PlatSanity.hopfDown⟩) r ↔ ‖r - Complex.I‖ < 3 / 2) ∧
      (additiveJonesProblem (MvPolynomial.X 1) 6
        (.inr ⟨2, [(1, true), (1, true)], Braid.PlatSanity.hopfDown⟩) r ↔ ‖r - Complex.I‖ < 1) ∧
      (additiveJonesProblem (MvPolynomial.X 2) 6
        (.inr ⟨2, [(1, true), (1, true)], Braid.PlatSanity.hopfDown⟩) r ↔ ‖r - Complex.I‖ < 3) := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [(additiveJonesProblem_plat_hopf_six _ r).1] <;>
    norm_num [Matrix.cons_val_two]

/-- Example and non-example. The orientation is a part of the input: with radius `1` at `k = 6`
the number `i` is a valid output for the Hopf link whose components both run down, and it is not
one when a component is reversed, where the value is `-i`. -/
theorem additiveJonesProblem_plat_hopf_orientation :
    additiveJonesProblem (MvPolynomial.X 1) 6
        (.inr ⟨2, [(1, true), (1, true)], Braid.PlatSanity.hopfDown⟩) Complex.I ∧
      ¬ additiveJonesProblem (MvPolynomial.X 1) 6
        (.inr ⟨2, [(1, true), (1, true)], Braid.PlatSanity.hopfOpposite⟩) Complex.I := by
  rw [(additiveJonesProblem_plat_hopf_six _ _).1, (additiveJonesProblem_plat_hopf_six _ _).2]
  norm_num [← two_mul]

/-- Property. Reversing every component of the plat closure does not change the problem. -/
theorem additiveJonesProblem_plat_reverse (k n : ℕ) (w : List (Fin (2 * n - 1) × Bool))
    (o o' : (Braid.platClosure n w).Orientation) (h : ∀ d, o'.out d = !o.out d) (r : ℂ) :
    additiveJonesProblem p k (.inr ⟨n, w, o'⟩) r ↔ additiveJonesProblem p k (.inr ⟨n, w, o⟩) r := by
  simp only [additiveJonesProblem]
  rw [jonesValue_eq, jonesValue_eq, LinkPoly.jones_eq_of_out_eq_not _ o o' h]

/-- Property. The problem has the source's domain: there is a valid output exactly when `k ≥ 3`
and the polynomial takes a positive value at `(2n, k, m)`, and then the value of the Jones
polynomial itself is one. -/
theorem exists_additiveJonesProblem_plat_iff (k n : ℕ) (w : List (Fin (2 * n - 1) × Bool))
    (o : (Braid.platClosure n w).Orientation) :
    ((∃ r, additiveJonesProblem p k (.inr ⟨n, w, o⟩) r) ↔
        3 ≤ k ∧ 0 < MvPolynomial.eval ![(2 * n : ℝ), (k : ℝ), (w.length : ℝ)] p) ∧
      ((∃ r, additiveJonesProblem p k (.inr ⟨n, w, o⟩) r) ↔
        additiveJonesProblem p k (.inr ⟨n, w, o⟩) (jonesValue k (Braid.platClosure n w) o)) := by
  have key : ∀ r, additiveJonesProblem p k (.inr ⟨n, w, o⟩) r →
      3 ≤ k ∧ 0 < MvPolynomial.eval ![(2 * n : ℝ), (k : ℝ), (w.length : ℝ)] p := by
    intro r hr
    obtain ⟨hk, hr⟩ := (additiveJonesProblem_plat_iff p k n w o r).1 hr
    refine ⟨hk, ?_⟩
    have h := (norm_nonneg _).trans_lt hr
    rwa [mul_pos_iff_of_pos_right (div_pos (pow_pos (two_mul_cos_pos hk) _) (sin_pi_div_pos hk)),
      one_div_pos] at h
  have self : 3 ≤ k ∧ 0 < MvPolynomial.eval ![(2 * n : ℝ), (k : ℝ), (w.length : ℝ)] p →
      additiveJonesProblem p k (.inr ⟨n, w, o⟩) (jonesValue k (Braid.platClosure n w) o) := by
    rintro ⟨hk, hp⟩
    refine (additiveJonesProblem_plat_iff p k n w o _).2 ⟨hk, ?_⟩
    rw [sub_self, norm_zero]
    exact mul_pos (one_div_pos.2 hp)
      (div_pos (pow_pos (two_mul_cos_pos hk) _) (sin_pi_div_pos hk))
  exact ⟨⟨fun ⟨r, hr⟩ => key r hr, fun h => ⟨_, self h⟩⟩,
    ⟨fun ⟨r, hr⟩ => self (key r hr), fun h => ⟨_, h⟩⟩⟩

/-- Property. A polynomial with larger values gives a smaller `ε` and fewer valid outputs. -/
theorem additiveJonesProblem_plat_of_eval_le (q : MvPolynomial (Fin 3) ℝ) (k n : ℕ)
    (w : List (Fin (2 * n - 1) × Bool)) (o : (Braid.platClosure n w).Orientation) (r : ℂ)
    (h0 : 0 < MvPolynomial.eval ![(2 * n : ℝ), (k : ℝ), (w.length : ℝ)] q)
    (hle : MvPolynomial.eval ![(2 * n : ℝ), (k : ℝ), (w.length : ℝ)] q ≤
      MvPolynomial.eval ![(2 * n : ℝ), (k : ℝ), (w.length : ℝ)] p)
    (h : additiveJonesProblem p k (.inr ⟨n, w, o⟩) r) :
    additiveJonesProblem q k (.inr ⟨n, w, o⟩) r := by
  rw [additiveJonesProblem_plat_iff] at h ⊢
  exact ⟨h.1, h.2.trans_le (mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le h0 hle)
    (div_pos (pow_pos (two_mul_cos_pos h.1) n) (sin_pi_div_pos h.1)).le)⟩

/-- Property. The approximation is additive: for `k ≥ 3` the valid outputs form the open disc
around the value of the Jones polynomial whose radius `ε d ^ (3n) / N` is fixed by the number of
strands, by `k` and by the number of letters. So for two words of the same length on the same
strands, with any orientations, a shift of the value by `z` is a valid output for the one
exactly when it is for the other. -/
theorem additiveJonesProblem_plat_additive {k : ℕ} (hk : 3 ≤ k) (n : ℕ)
    (w w' : List (Fin (2 * n - 1) × Bool)) (o : (Braid.platClosure n w).Orientation)
    (o' : (Braid.platClosure n w').Orientation) (hm : w.length = w'.length) (z : ℂ) :
    {r | additiveJonesProblem p k (.inr ⟨n, w, o⟩) r} =
        Metric.ball (jonesValue k (Braid.platClosure n w) o)
          (1 / MvPolynomial.eval ![(2 * n : ℝ), (k : ℝ), (w.length : ℝ)] p *
            (2 * Real.cos (Real.pi / k)) ^ (3 * n) / JonesRep.normFactor k (2 * n)) ∧
      (additiveJonesProblem p k (.inr ⟨n, w, o⟩) (jonesValue k (Braid.platClosure n w) o + z) ↔
        additiveJonesProblem p k (.inr ⟨n, w', o'⟩)
          (jonesValue k (Braid.platClosure n w') o' + z)) := by
  constructor
  · ext r
    rw [Metric.mem_ball, dist_eq_norm]
    exact and_iff_right hk
  · simp only [additiveJonesProblem]
    rw [add_sub_cancel_left, add_sub_cancel_left, hm]

/-- The window of Theorem 1.3 of Aharonov, Jones and Landau. In the statement
`JonesApproximation.isBQPHard_jones_plat_window` the integer `k` is a constant and `ε` is given by
a polynomial `q` with natural coefficients in the number of strands and the number of letters.
For `k ≥ 3` the window written there is that of the plat problem for the polynomial `q(x₀, x₂)`
in three variables. -/
theorem additiveJonesProblem_plat_rename {k : ℕ} (hk : 3 ≤ k) (q : MvPolynomial (Fin 2) ℕ) (n : ℕ)
    (w : List (Fin (2 * n - 1) × Bool)) (o : (Braid.platClosure n w).Orientation) (r : ℂ) :
    additiveJonesProblem (MvPolynomial.rename ![0, 2] (MvPolynomial.map (Nat.castRingHom ℝ) q))
        k (.inr ⟨n, w, o⟩) r ↔
      ‖r - LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
          ((Units.mk0 (JonesRep.kauffmanA k)
            (mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _)))⁻¹ ^ 2)
          (LinkPoly.jones (Braid.platClosure n w) o)‖ <
        1 / (MvPolynomial.eval ![2 * n, w.length] q : ℝ) *
            ‖-JonesRep.kauffmanA k ^ 2 - (JonesRep.kauffmanA k)⁻¹ ^ 2‖ ^ (3 * n) /
          JonesRep.normFactor k (2 * n) := by
  have hd : ‖-JonesRep.kauffmanA k ^ 2 - (JonesRep.kauffmanA k)⁻¹ ^ 2‖ =
      2 * Real.cos (Real.pi / k) := by
    rw [(loopValue_eq k).1, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (two_mul_cos_pos hk)]
  have hf : (![(2 * n : ℝ), (k : ℝ), (w.length : ℝ)] ∘ ![(0 : Fin 3), 2]) =
      (Nat.castRingHom ℝ) ∘ ![2 * n, w.length] := by
    funext i
    fin_cases i <;> simp
  have he : MvPolynomial.eval ![(2 * n : ℝ), (k : ℝ), (w.length : ℝ)]
      (MvPolynomial.rename ![0, 2] (MvPolynomial.map (Nat.castRingHom ℝ) q)) =
      (MvPolynomial.eval ![2 * n, w.length] q : ℝ) := by
    rw [MvPolynomial.eval_rename, MvPolynomial.eval_map, hf]
    exact (MvPolynomial.eval₂_comp_left (Nat.castRingHom ℝ) (RingHom.id ℕ)
      ![2 * n, w.length] q).symm
  simp only [additiveJonesProblem]
  rw [he, hd]
  exact and_iff_right hk

end Plat

end AdditiveProblemSanity

end JonesApproximation
