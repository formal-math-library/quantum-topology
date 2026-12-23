/-
Signs of the basis of a family, and what the matrices determine.
-/
import Canon.Lemmas.Dowlin.Family.Equivalence
import Mathlib.Algebra.MvPolynomial.Basic

/-!
# Signs and the data determined by the matrices

Changing the signs of the basis gives an equivalent family
(`Dowlin.Family.equivalenceTwist`).  On a nonempty index type the matrices determine the constant
and the slopes of the square (`Dowlin.Family.omega_slope_of_mat_eq`).

## Main declarations

* `Dowlin.Family.equivalenceTwist`, `Dowlin.Family.omega_slope_of_mat_eq`.
-/

open MvPolynomial Function Matrix

namespace Dowlin

namespace Family

variable {R : Type*} [CommRing R] {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Changing the signs of the basis is an equivalence.** -/
noncomputable def equivalenceTwist (F : Family R m ι) (u : ι → R) (hu : ∀ x, u x * u x = 1) :
    Equivalence F (F.twist u hu) where
  map _ := diagonal fun x => C (u x)
  omega_eq := rfl
  slope_eq := rfl
  comm c := by
    have hd : diagonal (fun x => (C (u x) : MvPolynomial (Fin m) R)) *
        diagonal (fun x => C (u x)) = 1 := by
      simp [← C_mul, hu]
    show F.mat c * _ = _ * (diagonal _ * F.mat c * diagonal _)
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hd, Matrix.one_mul]
  intertwine c i := by
    refine Matrix.ext fun x y => ?_
    rcases eq_or_ne x y with rfl | h
    · simp [mul_diagonal, Family.twist, mul_comm]
    · simp [mul_diagonal, h]
  contractible c := by
    have hd : diagonal (fun x => (C (u x) : MvPolynomial (Fin m) R)) *
        diagonal (fun x => C (u x)) = 1 := by
      simp [← C_mul, hu]
    refine ⟨fromBlocks 0 0 (diagonal fun x => C (u x)) 0, ?_⟩
    show fromBlocks (F.mat c) _ 0 (-(diagonal _ * F.mat c * diagonal _)) * _ +
      _ * fromBlocks (F.mat c) _ 0 (-(diagonal _ * F.mat c * diagonal _)) = 1
    simp only [fromBlocks_multiply, fromBlocks_add, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      zero_add, Matrix.neg_mul, hd, Matrix.mul_assoc, Matrix.mul_one, neg_add_cancel,
      fromBlocks_one]

/-- **The matrices determine the square.** -/
theorem omega_slope_of_mat_eq [Nonempty ι] {F G : Family R m ι} (h : ∀ c, F.mat c = G.mat c) :
    F.omega = G.omega ∧ F.slope = G.slope := by
  classical
  obtain ⟨x⟩ := ‹Nonempty ι›
  have key : ∀ c : Fin m → Bool, (C F.omega + ∑ i, X i * C (F.slope i (c i)) :
      MvPolynomial (Fin m) R) = C G.omega + ∑ i, X i * C (G.slope i (c i)) := by
    intro c
    have e := F.sq c
    rw [h, G.sq] at e
    simpa using (congrFun (congrFun e x) x).symm
  refine ⟨by simpa using congrArg constantCoeff (key fun _ => false),
    funext fun i => funext fun b => ?_⟩
  have hne : (0 : Fin m →₀ ℕ) ≠ Finsupp.single i 1 := fun e => by
    simpa using DFunLike.congr_fun e i
  have e := congrArg (coeff (Finsupp.single i 1)) (key fun _ => b)
  simpa [coeff_sum, coeff_C, hne, mul_comm (X _ : MvPolynomial (Fin m) R), coeff_C_mul, coeff_X,
    Finsupp.single_left_inj] using e

end Family

end Dowlin
