/-
The gluing signs at the first and at the last corner multiply and commute.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.GlueNested
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.GlueOpposite

/-!
# Laws of the gluing signs at the two outer corners

With orientations on the strip that multiply under gluing the signs of gluing at the first corner
multiply, so do those at the last corner, and the two kinds commute.  This is what the
normalisation of the signs needs.

## Main results

* `FarFloer.Signs.mul_incomingSign_cocycle`, `FarFloer.Signs.mul_outgoingSign_cocycle`,
  `FarFloer.Signs.mul_incomingSign_outgoingSign`: the three laws.
-/

open FloerAnalysis.Orientation

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {a'' a' a b c c' c'' : Fin d → ℝ}
  {s₁ s₂ s₃ sgn₀ sgn₁ sgn₂ : SignFunction d} {k₁ k₂ k₃ : ℤ}

/-- **Two gluings at the first corner.** -/
theorem mul_incomingSign_cocycle (ha'' : IsGeneric a'') (ha' : IsGeneric a') (ha : IsGeneric a)
    (hb : IsGeneric b) (hc : IsGeneric c) (hs₁ : IsModelSign a' a s₁)
    (hs₂ : IsModelSign a'' a' s₂) (hs₃ : IsModelSign a'' a s₃)
    (hs : IsGlueSign a'' a' a s₂ s₁ s₃ 1) (hsgn₀ : IsTriangleModelSign a b c sgn₀)
    (hsgn₂ : IsTriangleModelSign a'' b c sgn₂) (h₁ : IsIncomingSign a' a b c s₁ sgn₀ sgn₁ k₁)
    (h₂ : IsIncomingSign a'' a' b c s₂ sgn₁ sgn₂ k₂)
    (h₃ : IsIncomingSign a'' a b c s₃ sgn₀ sgn₂ k₃) : k₂ * k₁ = k₃ :=
  (IsSideSign.cocycle (σ := -1) ha'' ha' ha hc hb (by simpa using hs₁) (by simpa using hs₂)
    (by simpa using hs₃) (by simpa using hsgn₀) (by simpa using hsgn₂) (by simpa using hs)
    (isIncomingSign_iff.1 h₁) (isIncomingSign_iff.1 h₂) (isIncomingSign_iff.1 h₃)).trans
      (mul_one k₃)

/-- **Two gluings at the last corner.** -/
theorem mul_outgoingSign_cocycle (ha : IsGeneric a) (hb : IsGeneric b) (hc : IsGeneric c)
    (hc' : IsGeneric c') (hc'' : IsGeneric c'') (hs₁ : IsModelSign c c' s₁)
    (hs₂ : IsModelSign c' c'' s₂) (hs₃ : IsModelSign c c'' s₃)
    (hs : IsGlueSign c c' c'' s₁ s₂ s₃ 1) (hsgn₀ : IsTriangleModelSign a b c sgn₀)
    (hsgn₂ : IsTriangleModelSign a b c'' sgn₂) (h₁ : IsOutgoingSign a b c c' sgn₀ s₁ sgn₁ k₁)
    (h₂ : IsOutgoingSign a b c' c'' sgn₁ s₂ sgn₂ k₂)
    (h₃ : IsOutgoingSign a b c c'' sgn₀ s₃ sgn₂ k₃) : k₁ * k₂ = k₃ :=
  (mul_comm k₁ k₂).trans ((IsSideSign.cocycle (σ := 1) hc'' hc' hc ha hb (by simpa using hs₁)
    (by simpa using hs₂) (by simpa using hs₃) (by simpa using hsgn₀) (by simpa using hsgn₂)
    (by simpa using hs) (isOutgoingSign_iff.1 h₁) (isOutgoingSign_iff.1 h₂)
    (isOutgoingSign_iff.1 h₃)).trans (mul_one k₃))

variable {sin sout sgn₁₀ sgn₀₁ : SignFunction d} {kin kin' kout kout' : ℤ}

/-- **Gluings at the first and at the last corner commute.** -/
theorem mul_incomingSign_outgoingSign (ha' : IsGeneric a') (ha : IsGeneric a) (hb : IsGeneric b)
    (hc : IsGeneric c) (hc' : IsGeneric c') (hsin : IsModelSign a' a sin)
    (hsout : IsModelSign c c' sout) (hsgn₀ : IsTriangleModelSign a b c sgn₀)
    (hsgn₂ : IsTriangleModelSign a' b c' sgn₂) (h₁ : IsIncomingSign a' a b c sin sgn₀ sgn₁₀ kin)
    (h₂ : IsOutgoingSign a' b c c' sgn₁₀ sout sgn₂ kout')
    (h₃ : IsOutgoingSign a b c c' sgn₀ sout sgn₀₁ kout)
    (h₄ : IsIncomingSign a' a b c' sin sgn₀₁ sgn₂ kin') : kin * kout' = kout * kin' := by
  have h := IsSideSign.comm (σ := -1) (y' := c') (x' := c) ha' hc' ha hc hb
    (by simpa using hsin) (by simpa using hsout) (by simpa using hsgn₀) (by simpa using hsgn₂)
    (isIncomingSign_iff.1 h₁) (by simpa [neg_neg] using isOutgoingSign_iff.1 h₃)
    (isIncomingSign_iff.1 h₄) (by simpa [neg_neg] using isOutgoingSign_iff.1 h₂)
  linear_combination -h

end FarFloer.Signs
