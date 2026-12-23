/-
Tests for the logarithmic holonomy coordinates: values at special points, the order of the two
coordinates, every pair of eigenvalues has logarithms, and these are determined up to integer
multiples of `2πi`.
-/
import Canon.Geometry.Manifold.ChernSimons.PhaseSpace
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

namespace ChernSimonsPhaseSpaceSanity

open Complex ChernSimons

/-! ### Logarithmic holonomy coordinates -/

/-- The point `(u, v) = (0, 0)` is the trivial holonomy `(l, m) = (1, 1)`. -/
theorem holonomyOfLog_zero : holonomyOfLog (0, 0) = (1, 1) := by
  refine Prod.ext (Units.ext ?_) (Units.ext ?_) <;> exact exp_zero

/-- The first coordinate `u` is the logarithm of the first eigenvalue `l`, and the second
coordinate `v` that of `m`: `(u, v) = (πi, 0)` gives `(l, m) = (-1, 1)`. -/
theorem holonomyOfLog_pi_I_zero : holonomyOfLog (Real.pi * I, 0) = (-1, 1) := by
  refine Prod.ext (Units.ext ?_) (Units.ext ?_)
  · exact exp_pi_mul_I
  · exact exp_zero

/-- `(u, v) = (0, πi/2)` gives `(l, m) = (1, i)`. -/
theorem holonomyOfLog_zero_pi_div_two :
    ((holonomyOfLog (0, Real.pi / 2 * I)).1 : ℂ) = 1 ∧
      ((holonomyOfLog (0, Real.pi / 2 * I)).2 : ℂ) = I :=
  ⟨exp_zero, by
    show exp (Real.pi / 2 * I) = I
    rw [exp_mul_I]
    simp⟩

/-- For real `u, v` the eigenvalues are the positive reals `e^u, e^v`: `(log 2, log 3)` gives
`(2, 3)`. -/
theorem holonomyOfLog_log_two_three :
    ((holonomyOfLog ((Real.log 2 : ℝ), (Real.log 3 : ℝ))).1 : ℂ) = 2 ∧
      ((holonomyOfLog ((Real.log 2 : ℝ), (Real.log 3 : ℝ))).2 : ℂ) = 3 := by
  constructor
  · show exp ((Real.log 2 : ℝ) : ℂ) = 2
    rw [← ofReal_exp, Real.exp_log (by norm_num)]
    norm_num
  · show exp ((Real.log 3 : ℝ) : ℂ) = 3
    rw [← ofReal_exp, Real.exp_log (by norm_num)]
    norm_num

/-- Sums of logarithms go to products of eigenvalues. -/
theorem holonomyOfLog_add (w w' : ℂ × ℂ) :
    holonomyOfLog (w + w') = holonomyOfLog w * holonomyOfLog w' := by
  refine Prod.ext (Units.ext ?_) (Units.ext ?_)
  · exact exp_add w.1 w'.1
  · exact exp_add w.2 w'.2

/-- Every pair of nonzero eigenvalues `(l, m)` has logarithmic coordinates. -/
theorem holonomyOfLog_surjective : Function.Surjective holonomyOfLog := by
  rintro ⟨l, m⟩
  refine ⟨(log l, log m), Prod.ext (Units.ext ?_) (Units.ext ?_)⟩
  · exact exp_log l.ne_zero
  · exact exp_log m.ne_zero

/-- The logarithmic coordinates are determined exactly up to integer multiples of `2πi` in each
of them. -/
theorem holonomyOfLog_eq_iff (w w' : ℂ × ℂ) :
    holonomyOfLog w = holonomyOfLog w' ↔
      ∃ a b : ℤ, w.1 = w'.1 + a * (2 * Real.pi * I) ∧ w.2 = w'.2 + b * (2 * Real.pi * I) := by
  constructor
  · intro h
    have h1 : exp w.1 = exp w'.1 := congrArg (fun p : ℂˣ × ℂˣ => (p.1 : ℂ)) h
    have h2 : exp w.2 = exp w'.2 := congrArg (fun p : ℂˣ × ℂˣ => (p.2 : ℂ)) h
    obtain ⟨a, ha⟩ := exp_eq_exp_iff_exists_int.1 h1
    obtain ⟨b, hb⟩ := exp_eq_exp_iff_exists_int.1 h2
    exact ⟨a, b, ha, hb⟩
  · rintro ⟨a, b, ha, hb⟩
    refine Prod.ext (Units.ext ?_) (Units.ext ?_)
    · exact exp_eq_exp_iff_exists_int.2 ⟨a, ha⟩
    · exact exp_eq_exp_iff_exists_int.2 ⟨b, hb⟩

/-- The coordinates are not global: `(2πi, 0)` and `(0, 0)` are the same point of the phase
space. -/
theorem holonomyOfLog_not_injective : ¬ Function.Injective holonomyOfLog := by
  intro h
  have h1 : holonomyOfLog (2 * Real.pi * I, 0) = holonomyOfLog (0, 0) :=
    (holonomyOfLog_eq_iff _ _).2 ⟨1, 0, by simp, by simp⟩
  have h2 := congrArg Prod.fst (h h1)
  exact Complex.two_pi_I_ne_zero h2

end ChernSimonsPhaseSpaceSanity
