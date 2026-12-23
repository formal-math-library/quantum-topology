import Canon.Geometry.Manifold.ChernSimons.PhaseSpace

open Complex ContinuousLinearMap
open scoped Real

noncomputable section

namespace ChernSimonsWidening.ComplexLevelBracket

open ChernSimons

/-- `{u, v} = 4π/(k + σ)` at every level, from the body of `poissonBracket`.

See more: gukov-a-polynomial, §3.1, eqs. (3.2)-(3.6).
Catalogue: qt-con-poisson-structure-on-the-classical-phase-space-p-from-chern. -/
theorem poissonBracket_fst_snd_eq (k : ℤ) (s : ℂ) (w : ℂ × ℂ) :
    poissonBracket k s Prod.fst Prod.snd w = 4 * π / (k + sigma s) := by
  have hf : (Prod.fst : ℂ × ℂ → ℂ) = ⇑(fst ℝ ℂ ℂ) := rfl
  have hg : (Prod.snd : ℂ × ℂ → ℂ) = ⇑(snd ℝ ℂ ℂ) := rfl
  simp only [poissonBracket, hf, hg, ContinuousLinearMap.fderiv]
  simp

/-- The widened instance: at `k = 1`, `s = 1` (`σ = i`, `t = 1 + i`) the bracket is
`{u, v} = 2π(1 − i)`.
See more: gukov-a-polynomial, §3.1, eqs. (3.2)-(3.6).
Catalogue: qt-con-poisson-structure-on-the-classical-phase-space-p-from-chern. -/
theorem poissonBracket_one_one :
    poissonBracket 1 1 Prod.fst Prod.snd 0 = 2 * π * (1 - I) := by
  rw [poissonBracket_fst_snd_eq]
  have h : ((1 : ℤ) : ℂ) + sigma 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [sigma] at this
  rw [div_eq_iff h]
  simp only [sigma, Int.cast_one, mul_one]
  ring_nf
  rw [I_sq]
  ring

/-- The source's assumption fails at this instance: `t = k + σ` and `t̄ = k − σ` are real in
the source, while at `k = 1`, `s = 1` their imaginary parts are not zero (they are `1` and `−1`).
See more: gukov-a-polynomial, §3.1, eqs. (3.2)-(3.6).
Catalogue: qt-con-poisson-structure-on-the-classical-phase-space-p-from-chern. -/
theorem t_not_real : (((1 : ℤ) : ℂ) + sigma 1).im ≠ 0 ∧ (((1 : ℤ) : ℂ) - sigma 1).im ≠ 0 := by
  simp [sigma]

/-- The printed case back: at `k = 1`, `s = 0` the level `t = 1` is real and `{u, v} = 4π`.
See more: gukov-a-polynomial, §3.1, eqs. (3.2)-(3.6).
Catalogue: qt-con-poisson-structure-on-the-classical-phase-space-p-from-chern. -/
theorem poissonBracket_one_zero :
    (((1 : ℤ) : ℂ) + sigma 0).im = 0 ∧ poissonBracket 1 0 Prod.fst Prod.snd 0 = 4 * π := by
  refine ⟨by simp [sigma], ?_⟩
  rw [poissonBracket_fst_snd_eq]
  simp [sigma]

end ChernSimonsWidening.ComplexLevelBracket
