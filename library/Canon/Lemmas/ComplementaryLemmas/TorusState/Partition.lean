/-
The Gaussian sum over the momentum lattice of the boson on a circle.
-/
import Canon.Algebra.Vertex.FreeBoson.HigherGenus
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

/-!
# The Gaussian sum over the momentum lattice of the boson on a circle

The classical partition function of the torus `ℂ / (ℤ + iℤ)` is the sum of `exp (-π (p² + p̄²))` over
the momentum lattice. It converges absolutely and is not zero.

## Main results

* `ComplementaryLemmas.TorusState.summable_exp_momentumLattice`: the sum converges.
* `ComplementaryLemmas.TorusState.classicalPartitionFunction_I_ne_zero`: it is not zero.
-/

open Complex FreeBoson
open scoped Real

noncomputable section

namespace ComplementaryLemmas.TorusState

/-- The values of the Gaussian at a momentum. -/
def gaussWeight (x : ℝ × ℝ) : ℝ := Real.exp (-(π * (x.1 ^ 2 + x.2 ^ 2)))

/-- They are positive. -/
theorem gaussWeight_pos (x : ℝ × ℝ) : 0 < gaussWeight x := Real.exp_pos _

/-- **The Gaussian sum over the momentum lattice converges.** -/
theorem summable_exp_momentumLattice {R : ℝ} (hR : R ≠ 0) :
    Summable fun p : momentumLattice R => gaussWeight p := by
  have hθ (c : ℝ) (hc : 0 < c) : Summable fun n : ℤ => Real.exp (-π * n ^ 2 * c) := by
    have hc' : 0 < ((c : ℂ) * I).im := by simpa using hc
    refine (summable_norm_iff.2 ((summable_jacobiTheta₂_term_iff 0 _).2 hc')).congr fun n => ?_
    rw [norm_jacobiTheta₂_term]
    simp
  have h0 : 0 < R ^ 2 := by positivity
  have hsum : Summable fun x : ℤ × ℤ => gaussWeight (momentumWinding R x) := by
    refine ((hθ (2 / R ^ 2) (by positivity)).mul_of_nonneg (hθ (R ^ 2 / 2) (by positivity))
      (fun _ => (Real.exp_pos _).le) fun _ => (Real.exp_pos _).le).congr fun x => ?_
    rw [gaussWeight, ← Real.exp_add, momentumWinding, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    congr 1
    field_simp
    ring
  have hinj : Function.Injective (momentumWinding R) := by
    rintro ⟨n, m⟩ ⟨n', m'⟩ h
    simp only [momentumWinding, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have h3 : (n : ℝ) / R = n' / R := by linarith
    have h4 : (m : ℝ) * R = m' * R := by linarith
    exact Prod.ext (by exact_mod_cast (div_left_inj' hR).1 h3)
      (by exact_mod_cast mul_right_cancel₀ hR h4)
  exact (Equiv.ofInjective _ hinj).summable_iff.1 hsum

/-- The terms of the classical partition function of the torus. -/
theorem exp_classicalPartitionFunction_I {R : ℝ} (p : Fin 1 → momentumLattice R) :
    cexp (π * I * ∑ i, ∑ j, ((p i : ℝ × ℝ).1 : ℂ) * !![I] i j * ((p j : ℝ × ℝ).1 : ℂ) -
      π * I * ∑ i, ∑ j, ((p i : ℝ × ℝ).2 : ℂ) * starRingEnd ℂ (!![I] i j) *
        ((p j : ℝ × ℝ).2 : ℂ)) = (gaussWeight (p 0) : ℂ) := by
  rw [gaussWeight, Complex.ofReal_exp]
  congr 1
  simp
  linear_combination (π * ((p 0 : ℝ × ℝ).1 : ℂ) ^ 2 + π * ((p 0 : ℝ × ℝ).2 : ℂ) ^ 2) * I_sq

/-- The sum over the momenta of the single cycle. -/
theorem summable_gaussWeight {R : ℝ} (hR : R ≠ 0) :
    Summable fun p : Fin 1 → momentumLattice R => gaussWeight (p 0) :=
  (Equiv.funUnique (Fin 1) (momentumLattice R)).summable_iff.2 (summable_exp_momentumLattice hR)

/-- **The classical partition function of the torus** is not zero. -/
theorem classicalPartitionFunction_I_ne_zero {R : ℝ} (hR : R ≠ 0) :
    classicalPartitionFunction R !![I] ≠ 0 := by
  rw [classicalPartitionFunction, tsum_congr exp_classicalPartitionFunction_I, ← Complex.ofReal_tsum,
    Complex.ofReal_ne_zero]
  exact ((summable_gaussWeight hR).tsum_pos (fun p => (gaussWeight_pos _).le) 0
    (gaussWeight_pos _)).ne'

end ComplementaryLemmas.TorusState

end
