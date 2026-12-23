import Canon.CyclicExpansion.Proofs.Existence.ColourRule
import Canon.CyclicExpansion.Proofs.Existence.SectorValue
import Canon.Other.Proofs.Lemmas.Skein.Slide.MovedCoreMeridian
import Canon.Other.Proofs.Lemmas.Skein.Slide.ShellAlgebra

/-!
# A circle round a coloured fibre

In a solid torus a meridian about the core threaded by a polynomial is the core threaded by another
one, whose value at a colour is the combination of the values at the two neighbouring colours with
the weights of the quantum dimensions.

## Main results

* `Canon.quantumDim_mul_eval_comm`: a coloured Hopf link is symmetric.
* `Canon.quantumDim_level`: the quantum dimension of the level vanishes.
* `Canon.SolidTorus.exists_threadEach_movedCoreMeridian_eq_core`: the transform.
-/

noncomputable section

open Real Set Function Polynomial
open scoped Manifold ContDiff

namespace Canon

variable {A : ℂˣ}

/-- The quantum dimension times the difference of the squares of the variable. -/
theorem sub_mul_quantumDim (A : ℂˣ) (a : ℤ) :
    (((A ^ (2 : ℤ) : ℂˣ) : ℂ) - ((A ^ (-2 : ℤ) : ℂˣ) : ℂ)) * quantumDim A a =
      (((-1 : ℂˣ) ^ (a - 1) : ℂˣ) : ℂ) *
        (((A ^ (2 * a) : ℂˣ) : ℂ) - ((A ^ (-(2 * a)) : ℂˣ) : ℂ)) := by
  have h := ProductToSum.mul_eval_chebyshevS A (a - 1)
  rw [show 2 * (a - 1) + 2 = 2 * a by ring] at h
  rw [← h, quantumDim]
  congr 3
  rw [Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val]
  simp [zpow_neg]
  ring

/-- The value of a coloured Hopf link in closed form. -/
theorem sub_mul_quantumDim_mul_eval (A : ℂˣ) (a b : ℤ) :
    (((A ^ (2 : ℤ) : ℂˣ) : ℂ) - ((A ^ (-2 : ℤ) : ℂˣ) : ℂ)) *
        (quantumDim A a * (Chebyshev.S ℂ (b - 1)).eval (colourEigen A a)) =
      (((-1 : ℂˣ) ^ (a + b) : ℂˣ) : ℂ) *
        (((A ^ (2 * a * b) : ℂˣ) : ℂ) - ((A ^ (-(2 * a * b)) : ℂˣ) : ℂ)) := by
  have h := ProductToSum.mul_eval_chebyshevS (A ^ a) (b - 1)
  simp only [← zpow_mul] at h
  rw [show a * (2 * (b - 1) + 2) = 2 * a * b by ring,
    show a * -(2 * (b - 1) + 2) = -(2 * a * b) by ring, show a * (2 : ℤ) = 2 * a by ring,
    show a * (-2 : ℤ) = -(2 * a) by ring] at h
  rw [← mul_assoc, sub_mul_quantumDim, mul_assoc, colourEigen, h, ← mul_assoc, ← Units.val_mul,
    ← zpow_add]
  congr 2
  rw [show a + b = a - 1 + (b - 1) + 2 by ring, zpow_add _ (a - 1 + (b - 1))]
  simp

/-- A coloured Hopf link is symmetric. -/
theorem quantumDim_mul_eval_comm (hA : (A : ℂ) ^ 2 - (↑A⁻¹ : ℂ) ^ 2 ≠ 0) (a b : ℤ) :
    quantumDim A a * (Chebyshev.S ℂ (b - 1)).eval (colourEigen A a) =
      quantumDim A b * (Chebyshev.S ℂ (a - 1)).eval (colourEigen A b) := by
  refine mul_left_cancel₀ ?_ (Eq.trans (sub_mul_quantumDim_mul_eval A a b) ?_)
  · simpa [Units.val_zpow_eq_zpow_val, zpow_neg, Units.val_inv_eq_inv_val, ← inv_pow] using hA
  · rw [sub_mul_quantumDim_mul_eval A b a, add_comm a b, mul_right_comm 2 a b]

/-- The quantum dimension of the level vanishes at a root of unity. -/
theorem quantumDim_level {r : ℕ} (hA : (A : ℂ) ^ (4 * r) = 1)
    (hA2 : (A : ℂ) ^ 2 - (↑A⁻¹ : ℂ) ^ 2 ≠ 0) : quantumDim A r = 0 := by
  have h1 : A ^ (2 * (r : ℤ)) = A ^ (-(2 * (r : ℤ))) := by
    rw [← mul_right_inj (A ^ (2 * (r : ℤ))), ← zpow_add, ← zpow_add, add_neg_cancel, zpow_zero,
      show 2 * (r : ℤ) + 2 * r = ((4 * r : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
    exact Units.ext (by simpa using hA)
  have h := sub_mul_quantumDim A r
  rw [h1, sub_self, mul_zero] at h
  refine (mul_eq_zero.1 h).resolve_left ?_
  simpa [Units.val_zpow_eq_zpow_val, zpow_neg, Units.val_inv_eq_inv_val, ← inv_pow] using hA2

/-- The eigenvalue of a meridian on the colour `n` of the core is that of the colour `n + 1`. -/
theorem meridianValue_eq_colourEigen (A : ℂˣ) (n : ℕ) :
    SolidTorus.meridianValue A n = colourEigen A ((n : ℤ) + 1) := by
  rw [SolidTorus.meridianValue, colourEigen, mul_add, mul_one]

namespace SolidTorus

open Skein SkeinModule

/-- A meridian about a core threaded by a polynomial is a core threaded by another polynomial,
whose values at the colours are those of the circle rule. -/
theorem exists_threadEach_movedCoreMeridian_eq_core
    (hA : (A : ℂ) ^ 2 - (↑A⁻¹ : ℂ) ^ 2 ≠ 0) (P : ℂ[X]) :
    ∃ P' : ℂ[X], (∀ s : ℤ, quantumDim A s * P'.eval (colourEigen A s) =
        quantumDim A (s + 1) * P.eval (colourEigen A (s + 1)) +
          quantumDim A (s - 1) * P.eval (colourEigen A (s - 1))) ∧
      ∀ {ρ η : ℝ} {u : ℂ} (hρ : 0 < ρ) (hu : u ≠ 0) (hη : η ≠ 0),
        threadEach orientation A
            (coverLink (isCoverLink_movedCoreMeridian (θ := 0) (w := 0) hρ hu (.inl hη)))
            ![P, Polynomial.X] =
          threadEach orientation A (coverLink (isCoverLink_parallel 0
            (r := fun _ : Fin 1 => (0 : ℝ))
            (fun _ _ _ => Subsingleton.elim _ _) (w := fun _ => u) fun _ => hu)) fun _ => P' := by
  obtain ⟨b, hb⟩ := exists_eq_sum_chebyshevS (P.natDegree + 1) (P := P) fun m hm =>
    coeff_eq_zero_of_natDegree_lt hm
  refine ⟨∑ n ∈ Finset.range (P.natDegree + 1),
    (b n * colourEigen A ((n : ℤ) + 1)) • Chebyshev.S ℂ (n : ℤ), fun s => ?_, ?_⟩
  · have hn : ∀ n : ℤ, quantumDim A s * (colourEigen A (n + 1) *
        (Chebyshev.S ℂ n).eval (colourEigen A s)) =
        quantumDim A (s + 1) * (Chebyshev.S ℂ n).eval (colourEigen A (s + 1)) +
          quantumDim A (s - 1) * (Chebyshev.S ℂ n).eval (colourEigen A (s - 1)) := fun n => by
      have h := fun t => quantumDim_mul_eval_comm hA t (n + 1)
      simp only [add_sub_cancel_right] at h
      rw [mul_left_comm, h, h, h]
      have e := congrArg (Polynomial.eval (colourEigen A (n + 1))) (Chebyshev.S_eq ℂ (s + 1 - 1))
      simp only [eval_sub, eval_mul, eval_X] at e
      rw [show s + 1 - 1 - 1 = s - 1 by ring, show s + 1 - 1 - 2 = s - 1 - 1 by ring] at e
      linear_combination -(quantumDim A (n + 1)) * e
    conv_rhs => rw [hb]
    simp only [eval_finsetSum, eval_smul, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    linear_combination b n * hn n
  · intro ρ η u hρ hu hη
    set M := coverLink (isCoverLink_movedCoreMeridian (θ := 0) (w := 0) hρ hu (.inl hη))
    set M₀ := coverLink (isCoverLink_parallel 0 (r := fun _ : Fin 1 => (0 : ℝ))
      (fun _ _ _ => Subsingleton.elim _ _) (w := fun _ => u) fun _ => hu)
    let Φ : ℂ[X] →ₗ[ℂ] SkeinModule orientation ℂ A := threadAt M ![0, Polynomial.X] (0 : Fin 2)
    let Φ₀ : ℂ[X] →ₗ[ℂ] SkeinModule orientation ℂ A := threadAt M₀ (fun _ => 0) (0 : Fin 1)
    have hΦ : ∀ Q, Φ Q = threadEach orientation A M ![Q, Polynomial.X] := fun Q =>
      congrArg (threadEach orientation A M) (funext fun i => by fin_cases i <;> rfl)
    have hΦ₀ : ∀ Q, Φ₀ Q = threadEach orientation A M₀ fun _ => Q := fun Q =>
      congrArg (threadEach orientation A M₀) (funext fun i => by
        obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        exact update_self _ _ _)
    rw [← hΦ, ← hΦ₀, map_sum]
    conv_lhs => rw [hb]
    rw [map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_smul, map_smul, hΦ, hΦ₀, threadEach_coverLink_movedCoreMeridian hρ hu hη n,
      threadEach_coverLink_core hu, smul_smul, eval_X, meridianValue_eq_colourEigen]

end SolidTorus

end Canon

end
