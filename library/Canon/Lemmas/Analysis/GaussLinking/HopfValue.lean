/-
The exact value of the Gauss linking integral of the two circles of the Hopf link.
-/
import Canon.Lemmas.Analysis.GaussLinking.Values
import Canon.Lemmas.Analysis.GaussLinking.Integrality

/-!
# The Gauss linking integral of the Hopf link

For the circles `s ↦ (cos s, sin s, 0)` and `t ↦ (1 + cos t, 0, sin t)` the Gauss linking
integral is negative and larger than `-8π` (`GaussLinking.gaussLinking_hopf_neg`,
`GaussLinking.gaussLinking_hopf_gt`).  The circles are disjoint, so it is an integer multiple of
`4π` (`GaussLinking.exists_int_gaussLinking`); hence it equals `-4π`
(`GaussLinking.gaussLinking_hopf_eq`).
-/

namespace GaussLinking

/-- The two circles of the Hopf link, `s ↦ (cos s, sin s, 0)` and `t ↦ (1 + cos t, 0, sin t)`,
do not meet. -/
theorem hopf_ne (s t : ℝ) :
    ((Real.cos s, Real.sin s, (0 : ℝ)) : ℝ × ℝ × ℝ) ≠ (1 + Real.cos t, 0, Real.sin t) := by
  intro h
  have h1 : Real.cos s = 1 + Real.cos t := congrArg Prod.fst h
  have h2 : Real.sin s = 0 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
  have h3 : (0 : ℝ) = Real.sin t := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
  have hs := Real.sin_sq_add_cos_sq s
  have ht := Real.sin_sq_add_cos_sq t
  rw [h2, h1] at hs
  rw [← h3] at ht
  nlinarith

/-- **The Gauss linking integral of the Hopf link.** For the circles `s ↦ (cos s, sin s, 0)` and
`t ↦ (1 + cos t, 0, sin t)` it equals `-4π`: it is an integer multiple of `4π` that is negative
and larger than `-8π`. -/
theorem gaussLinking_hopf_eq :
    gaussLinking (2 * Real.pi) (fun s => (Real.cos s, Real.sin s, 0))
      (fun t => (1 + Real.cos t, 0, Real.sin t)) = -(4 * Real.pi) := by
  have h₁ : ContDiff ℝ 1 fun s : ℝ => ((Real.cos s, Real.sin s, (0 : ℝ)) : ℝ × ℝ × ℝ) :=
    Real.contDiff_cos.prodMk (Real.contDiff_sin.prodMk contDiff_const)
  have h₂ : ContDiff ℝ 1 fun t : ℝ => ((1 + Real.cos t, (0 : ℝ), Real.sin t) : ℝ × ℝ × ℝ) :=
    (contDiff_const.add Real.contDiff_cos).prodMk (contDiff_const.prodMk Real.contDiff_sin)
  have hp₁ : Function.Periodic
      (fun s : ℝ => ((Real.cos s, Real.sin s, (0 : ℝ)) : ℝ × ℝ × ℝ)) (2 * Real.pi) := fun s => by
    simp only [Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hp₂ : Function.Periodic
      (fun t : ℝ => ((1 + Real.cos t, (0 : ℝ), Real.sin t) : ℝ × ℝ × ℝ)) (2 * Real.pi) :=
    fun t => by simp only [Real.cos_add_two_pi, Real.sin_add_two_pi]
  exact gaussLinking_hopf_eq_of_int (exists_int_gaussLinking h₁ h₂ hp₁ hp₂ hopf_ne)

end GaussLinking
