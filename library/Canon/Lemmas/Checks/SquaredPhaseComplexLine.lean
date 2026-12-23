/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.Grading

/-!
# Planes without a squared phase

Only planes that meet their multiple by the imaginary unit in zero have a squared phase: a complex
form of top degree vanishes on every plane with a complex line in it.
-/

namespace Checks.SquaredPhaseComplexLine

open EmbeddedKahler

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ}

/-- **Complex lines have no phase.**  A plane that contains a vector and its multiple by the
imaginary unit has no squared phase, for no complex alternating form. -/
theorem not_hasSquaredPhase {η : E [⋀^Fin d]→ₗ[ℂ] ℂ} {Λ : Submodule ℝ E} {v : E} (hv : v ≠ 0)
    (h : v ∈ Λ) (h' : Complex.I • v ∈ Λ) (z : Circle) : ¬ HasSquaredPhase η Λ z := by
  rintro ⟨b, hb, -⟩
  have hl : LinearIndependent ℂ fun i => (b i : E) := by
    by_contra hl
    exact hb (η.map_linearDependent _ hl)
  have hs (w : Λ) : (w : E) = ∑ i, (b.repr w i : ℂ) • (b i : E) := by
    conv_lhs => rw [← b.sum_repr w, Submodule.coe_sum]
    exact Finset.sum_congr rfl fun i _ => (Complex.coe_smul _ _).symm
  have h0 : ∑ i, (Complex.I * b.repr ⟨v, h⟩ i - b.repr ⟨_, h'⟩ i) • (b i : E) = 0 := by
    simp only [sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, ← hs, sub_self]
  refine hv ((hs ⟨v, h⟩).trans (Finset.sum_eq_zero fun i _ => ?_))
  have hi := congrArg Complex.im (Fintype.linearIndependent_iff.1 hl _ h0 i)
  simp only [Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.zero_im, zero_mul, zero_add, one_mul, sub_zero] at hi
  rw [hi, Complex.ofReal_zero, zero_smul]

end Checks.SquaredPhaseComplexLine
