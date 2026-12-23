import Canon.Lemmas.Complexity.PolyTime.Nat
import Canon.Lemmas.UnitaryApprox.Bisection

/-!
# Real algebraic numbers are approximated in polynomial time

The bisection of `Canon.Lemmas.UnitaryApprox.Bisection` uses additions, multiplications and
comparisons of natural numbers only, so its numerators are computed in polynomial time from the
number of steps given in unary (`Complexity.polyTime_bisect`). Hence every real algebraic number
has dyadic approximations whose numerators are computed in polynomial time
(`Complexity.exists_polyTime_approx_of_isAlgebraic`), and so has every complex number with
algebraic real and imaginary parts, with one denominator for both parts
(`Complexity.exists_polyTime_approx_complex`).
-/

namespace Complexity

open PCode UnitaryApprox

/-- The homogeneous evaluation of a polynomial with fixed coefficients is computed in polynomial
time. -/
theorem polyTime_homEval (c : ℕ → ℕ) (d : ℕ) :
    PolyTime fun p : ℕ × ℕ => homEval c d p.1 p.2 := by
  unfold homEval
  exact PolyTime.finsetSum _ fun i _ =>
    ((polyTime_const (c i)).mul (PolyTime.pow_const PolyTime.fst' i)).mul
      (PolyTime.pow_const PolyTime.snd' (d - i))

/-- One step of the bisection is computed in polynomial time. -/
theorem polyTime_bisectStep (cp cn : ℕ → ℕ) (d : ℕ) : PolyTime (bisectStep cp cn d) := by
  have h₁ : PolyTime fun s : ℕ × ℕ => (s.1 + 1, s.2) := by fun_prop
  have hp := (polyTime_homEval cp d).comp h₁
  have hn := (polyTime_homEval cn d).comp h₁
  have h₂ : PolyTime fun s : ℕ × ℕ => 2 * s.1 + 2 := by fun_prop
  have h₃ : PolyTime fun s : ℕ × ℕ => 2 * s.1 := by fun_prop
  have h₄ : PolyTime fun s : ℕ × ℕ => 2 * s.2 := by fun_prop
  exact (PolyTime.ite (PolyTime.natLE hp hn) h₂ h₃).prodMk h₄

/-- The size of the state of the bisection after `N` steps is linear in `N`. -/
theorem size_bisect_le (cp cn : ℕ → ℕ) (d α e N : ℕ) :
    size (bisect cp cn d α e N) ≤ (α + 2).size + e + 1 + 2 * N := by
  rw [size_prod, size_nat, size_nat, bisect_snd, Nat.size_pow]
  have h₁ : (bisect cp cn d α e N).1 < 2 ^ ((α + 2).size + N) := by
    have h := bisect_fst_add_two_le cp cn d α e N
    have h' : α + 2 < 2 ^ (α + 2).size := Nat.lt_size_self _
    rw [pow_add]
    have h'' := Nat.mul_lt_mul_of_pos_right h' (Nat.two_pow_pos N)
    omega
  have h₂ := Nat.size_le.2 h₁
  omega

/-- The numerator of the bisection after `N` steps is computed in polynomial time from `N` in
unary. -/
theorem polyTime_bisect (cp cn : ℕ → ℕ) (d α e : ℕ) :
    PolyTime fun l : List Unit => (bisect cp cn d α e l.length).1 := by
  have hf : PolyTime fun p : List Unit × ℕ × ℕ => bisectStep cp cn d p.2 :=
    (polyTime_bisectStep cp cn d).comp PolyTime.snd'
  have h := PolyTime.iterate (f := fun (_ : List Unit) s => bisectStep cp cn d s)
    (init := fun _ => (α, 2 ^ e)) (n := List.length) hf (polyTime_const _) polyTime_length
    (Polynomial.C ((α + 2).size + e + 1) + 2 * Polynomial.X) fun c i hi => by
      have h₁ := size_bisect_le cp cn d α e i
      have h₂ : size c = c.length := by
        have hc : c = List.replicate c.length () :=
          List.eq_replicate_iff.2 ⟨rfl, fun _ _ => rfl⟩
        conv_lhs => rw [hc]
        exact size_replicate_unit _
      simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
        Polynomial.eval_ofNat, Polynomial.eval_X]
      change size (bisect cp cn d α e i) ≤ _
      omega
  exact PolyTime.fst h

/-- A real algebraic number has dyadic approximations with numerators computed in polynomial
time: a sign `σ`, an exponent `e` and numerators `num N`, computed in polynomial time from `N` in
unary, with `|x - σ * num N / 2 ^ (e + N)| ≤ 2 / 2 ^ (e + N)`. The exponent `e` may be any
number from some number on. -/
theorem exists_polyTime_approx_of_isAlgebraic {x : ℝ} (hx : IsAlgebraic ℤ x) :
    ∃ (σ : SignType) (e₀ : ℕ), ∀ e, e₀ ≤ e → ∃ num : ℕ → ℕ,
      PolyTime (fun l : List Unit => num l.length) ∧
        ∀ N : ℕ, |x - (σ : ℝ) * (num N : ℝ) / 2 ^ (e + N)| ≤ 2 / 2 ^ (e + N) := by
  obtain ⟨σ, cp, cn, d, e₀, h⟩ := exists_bisect_of_isAlgebraic hx
  refine ⟨σ, e₀, fun e he => ?_⟩
  obtain ⟨α, hα⟩ := h e he
  exact ⟨fun N => (bisect cp cn d α e N).1, polyTime_bisect cp cn d α e, hα⟩

/-- A complex number with algebraic real and imaginary parts has Gaussian dyadic approximations
with numerators computed in polynomial time: signs `σ`, `τ`, an exponent `e` and numerators
`a N`, `b N`, computed in polynomial time from `N` in unary, with
`‖z - (σ a N + τ b N i) / 2 ^ (e + N)‖ ≤ 4 / 2 ^ (e + N)`. -/
theorem exists_polyTime_approx_complex {z : ℂ} (hre : IsAlgebraic ℤ z.re)
    (him : IsAlgebraic ℤ z.im) :
    ∃ (σ τ : SignType) (e : ℕ) (a b : ℕ → ℕ),
      PolyTime (fun l : List Unit => (a l.length, b l.length)) ∧
        ∀ N : ℕ, ‖z - (((σ : ℝ) * (a N : ℝ) : ℝ) + ((τ : ℝ) * (b N : ℝ) : ℝ) * Complex.I) /
          2 ^ (e + N)‖ ≤ 4 / 2 ^ (e + N) := by
  obtain ⟨σ, e₁, h₁⟩ := exists_polyTime_approx_of_isAlgebraic hre
  obtain ⟨τ, e₂, h₂⟩ := exists_polyTime_approx_of_isAlgebraic him
  obtain ⟨a, ha, ha'⟩ := h₁ (max e₁ e₂) (le_max_left _ _)
  obtain ⟨b, hb, hb'⟩ := h₂ (max e₁ e₂) (le_max_right _ _)
  refine ⟨σ, τ, max e₁ e₂, a, b, ha.prodMk hb, fun N => ?_⟩
  set D : ℝ := 2 ^ (max e₁ e₂ + N) with hD
  have hD0 : 0 < D := by positivity
  set w : ℂ := z - (((σ : ℝ) * (a N : ℝ) : ℝ) + ((τ : ℝ) * (b N : ℝ) : ℝ) * Complex.I) /
    2 ^ (max e₁ e₂ + N) with hw
  have hDc : ((2 : ℂ) ^ (max e₁ e₂ + N)) = ((D : ℝ) : ℂ) := by
    rw [hD]
    push_cast
    rfl
  have hwre : w.re = z.re - (σ : ℝ) * (a N : ℝ) / D := by
    rw [hw, hDc]
    simp [Complex.div_ofReal_re]
  have hwim : w.im = z.im - (τ : ℝ) * (b N : ℝ) / D := by
    rw [hw, hDc]
    simp [Complex.div_ofReal_im]
  have h3 : ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
  have h4 := ha' N
  have h5 := hb' N
  rw [← hD] at h4 h5
  rw [hwre, hwim] at h3
  have h6 : (4 : ℝ) / D = 2 / D + 2 / D := by ring
  rw [h6]
  linarith

end Complexity
