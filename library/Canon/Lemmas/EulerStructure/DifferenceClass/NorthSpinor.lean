/-
A pair is a spinor of the positive pole carried by its rotation.
-/
import Canon.Lemmas.EulerStructure.Vect.DiscDegree

/-!
# The rotated positive pole

A non-zero pair `s` is a spinor of the vector to which its rotation carries the positive pole, so a
family of non-zero pairs is a lift of a family of vectors without zeros.

## Main results

* `SpinorCocycle.isSpinor_spinorRotation_north`, `SpinorCocycle.spinorRotation_north_ne_zero`
-/

open PoleDegree EulerVect ComplexConjugate

noncomputable section

namespace SpinorCocycle

/-- A spinor is a spinor of the rotated positive pole. -/
theorem isSpinor_spinorRotation_north (s : ℂ × ℂ) : IsSpinor (spinorRotation s (1, 0)) s := by
  have hv : spinorRotation s (1, 0) =
      (Complex.normSq s.1 - Complex.normSq s.2, 2 * (conj s.1 * s.2)) := by
    rw [spinorRotation_apply]
    simp
  have hlen : len (spinorRotation s (1, 0)) = Complex.normSq s.1 + Complex.normSq s.2 := by
    rw [hv, len]
    simp only [norm_mul, Complex.norm_two, Complex.norm_conj, mul_pow, Complex.sq_norm]
    rw [show (Complex.normSq s.1 - Complex.normSq s.2) ^ 2 +
        2 ^ 2 * (Complex.normSq s.1 * Complex.normSq s.2) =
      (Complex.normSq s.1 + Complex.normSq s.2) ^ 2 by ring]
    exact Real.sqrt_sq (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
  unfold IsSpinor
  rw [hlen, hv]
  refine ⟨?_, ?_⟩
  · simp only [map_mul, map_ofNat, Complex.conj_conj, add_sub_sub_cancel, Complex.ofReal_add,
      Complex.normSq_eq_conj_mul_self]
    ring
  · simp only [add_add_sub_cancel, Complex.ofReal_add, Complex.normSq_eq_conj_mul_self]
    ring

/-- The rotated pole of a spinor is zero only for the zero spinor. -/
theorem spinorRotation_north_ne_zero {s : ℂ × ℂ} (hs : s ≠ 0) :
    spinorRotation s (1, 0) ≠ 0 := fun h => by
  rw [spinorRotation_apply] at h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp at h1 h2
  rcases h2 with h2 | h2 <;> rw [h2] at h1 <;>
    simp at h1 <;> exact hs (Prod.ext (by tauto) (by tauto))

end SpinorCocycle
