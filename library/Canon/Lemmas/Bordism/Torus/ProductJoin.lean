/-
The sphere cut along the squared length of some of its coordinates.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# The join cut of a sphere

The sphere in `ℝ^a × ℝ^b` is the set of `p` with `sumSq p.1 + sumSq p.2 = 1`, `sumSq` the sum of
the squares of the coordinates, and `sumSq p.1` cuts it.  The part where this is at least `1/8` is
identified by globally smooth maps, inverse to each other, with the product of the sphere in `ℝ^a`
and the part of `ℝ^b` where `sumSq ≤ 7/8`; the values in `(0, 1)` are regular.

## Main results

* `HigherBord.Torus.joinChart_joinParam`, `HigherBord.Torus.joinParam_joinChart`.
* `HigherBord.Torus.exists_tangent_joinLevel_ne`: the values in `(0, 1)` are regular.
-/

noncomputable section

open scoped ContDiff

namespace HigherBord.Torus

variable {a b : ℕ}

/-- The sum of the squares of the coordinates. -/
def sumSq (x : Fin a → ℝ) : ℝ := ∑ j, x j ^ 2

/-- The sum of the squares is smooth. -/
theorem contDiff_sumSq : ContDiff ℝ ∞ (sumSq (a := a)) :=
  ContDiff.sum fun j _ => ((contDiff_apply ℝ ℝ j).pow 2 :)

/-- The sum of the squares of a multiple. -/
theorem sumSq_smul (c : ℝ) (x : Fin a → ℝ) : sumSq (c • x) = c ^ 2 * sumSq x := by
  simp [sumSq, Finset.mul_sum, mul_pow]

/-- The sum of the squares is non-negative. -/
theorem sumSq_nonneg (x : Fin a → ℝ) : 0 ≤ sumSq x := Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- A smooth positive function equal to the identity from `1/8` on. -/
def liftPos (t : ℝ) : ℝ :=
  Real.smoothTransition (16 * t - 1) * t + (1 - Real.smoothTransition (16 * t - 1))

/-- The function is smooth. -/
theorem contDiff_liftPos : ContDiff ℝ ∞ liftPos := by
  have h : ContDiff ℝ ∞ fun t : ℝ => Real.smoothTransition (16 * t - 1) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  exact (h.mul contDiff_id).add (contDiff_const.sub h)

/-- The function is positive. -/
theorem liftPos_pos (t : ℝ) : 0 < liftPos t := by
  have h0 := Real.smoothTransition.nonneg (16 * t - 1)
  have h1 := Real.smoothTransition.le_one (16 * t - 1)
  rcases le_or_gt t (1 / 16) with ht | ht
  · simp [liftPos, Real.smoothTransition.zero_of_nonpos (show 16 * t - 1 ≤ 0 by linarith)]
  · unfold liftPos
    nlinarith

/-- The function is the identity from `1/8` on. -/
theorem liftPos_of_le {t : ℝ} (ht : 1 / 8 ≤ t) : liftPos t = t := by
  simp [liftPos, Real.smoothTransition.one_of_one_le (show 1 ≤ 16 * t - 1 by linarith)]

/-- The square root of the function is smooth. -/
theorem contDiff_sqrt_liftPos : ContDiff ℝ ∞ fun t => √(liftPos t) :=
  contDiff_liftPos.sqrt fun t => (liftPos_pos t).ne'

/-- The product coordinates of a point with first component far from zero. -/
def joinChart (p : (Fin a → ℝ) × (Fin b → ℝ)) : (Fin a → ℝ) × (Fin b → ℝ) :=
  ((√(liftPos (sumSq p.1)))⁻¹ • p.1, p.2)

/-- The point with given product coordinates. -/
def joinParam (q : (Fin a → ℝ) × (Fin b → ℝ)) : (Fin a → ℝ) × (Fin b → ℝ) :=
  (√(liftPos (1 - sumSq q.2)) • q.1, q.2)

/-- The product coordinates are smooth. -/
theorem contDiff_joinChart : ContDiff ℝ ∞ (joinChart (a := a) (b := b)) :=
  (((contDiff_sqrt_liftPos.comp (contDiff_sumSq.comp contDiff_fst)).inv fun _ =>
    Real.sqrt_ne_zero'.2 (liftPos_pos _)).smul contDiff_fst).prodMk contDiff_snd

/-- The point depends smoothly on its coordinates. -/
theorem contDiff_joinParam : ContDiff ℝ ∞ (joinParam (a := a) (b := b)) :=
  ((contDiff_sqrt_liftPos.comp (contDiff_const.sub (contDiff_sumSq.comp contDiff_snd))).smul
    contDiff_fst).prodMk contDiff_snd

variable {p q : (Fin a → ℝ) × (Fin b → ℝ)}

/-- The coordinates of a point of the sphere with first component far from zero. -/
theorem joinChart_mem (hp : sumSq p.1 + sumSq p.2 = 1) (h : 1 / 8 ≤ sumSq p.1) :
    sumSq (joinChart p).1 = 1 ∧ sumSq (joinChart p).2 = 1 - sumSq p.1 := by
  refine ⟨?_, show sumSq p.2 = 1 - sumSq p.1 by linarith⟩
  rw [joinChart, sumSq_smul, liftPos_of_le h, inv_pow, Real.sq_sqrt (by linarith),
    inv_mul_cancel₀ (by linarith)]

/-- A point with given coordinates lies on the sphere. -/
theorem joinParam_mem (h₁ : sumSq q.1 = 1) (h₂ : sumSq q.2 ≤ 7 / 8) :
    sumSq (joinParam q).1 = 1 - sumSq q.2 ∧
      sumSq (joinParam q).1 + sumSq (joinParam q).2 = 1 := by
  have e : sumSq (joinParam q).1 = 1 - sumSq q.2 := by
    rw [joinParam, sumSq_smul, liftPos_of_le (by linarith), Real.sq_sqrt (by linarith), h₁,
      mul_one]
  exact ⟨e, by rw [e]; exact sub_add_cancel 1 _⟩

/-- The coordinates of the point with given coordinates. -/
theorem joinChart_joinParam (h₁ : sumSq q.1 = 1) (h₂ : sumSq q.2 ≤ 7 / 8) :
    joinChart (joinParam q) = q := by
  have hp := (joinParam_mem h₁ h₂).1
  rw [joinChart, hp, liftPos_of_le (by linarith), joinParam, liftPos_of_le (by linarith),
    smul_smul, inv_mul_cancel₀ (Real.sqrt_ne_zero'.2 (by linarith)), one_smul]

/-- The point with the coordinates of a given point. -/
theorem joinParam_joinChart (hp : sumSq p.1 + sumSq p.2 = 1) (h : 1 / 8 ≤ sumSq p.1) :
    joinParam (joinChart p) = p := by
  rw [joinParam, (joinChart_mem hp h).2, sub_sub_cancel, joinChart, liftPos_of_le h, smul_smul,
    mul_inv_cancel₀ (Real.sqrt_ne_zero'.2 (by linarith)), one_smul]

/-- The derivative of the sum of the squares. -/
theorem hasFDerivAt_sumSq (x : Fin a → ℝ) :
    HasFDerivAt sumSq
      (∑ j, (2 * x j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin a => ℝ) j) x :=
  HasFDerivAt.fun_sum fun j _ => by
    simpa using ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin a => ℝ) j).hasFDerivAt
        (x := x)).pow 2

/-- The values strictly between `0` and `1` of the cutting function are regular on the sphere. -/
theorem exists_tangent_joinLevel_ne (hp : sumSq p.1 + sumSq p.2 = 1) (h0 : 0 < sumSq p.1)
    (h1 : sumSq p.1 < 1) :
    ∃ v : (Fin a → ℝ) × (Fin b → ℝ), ∑ j, p.1 j * v.1 j + ∑ j, p.2 j * v.2 j = 0 ∧
      fderiv ℝ (fun x : (Fin a → ℝ) × (Fin b → ℝ) => sumSq x.1) p v ≠ 0 := by
  refine ⟨(sumSq p.2 • p.1, -sumSq p.1 • p.2), ?_, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm, ← Finset.mul_sum, ← sq]
    change sumSq p.2 * sumSq p.1 + -sumSq p.1 * sumSq p.2 = 0
    ring
  · have hd : fderiv ℝ (fun x : (Fin a → ℝ) × (Fin b → ℝ) => sumSq x.1) p =
        (∑ j, (2 * p.1 j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin a => ℝ) j).comp
          (ContinuousLinearMap.fst ℝ _ _) :=
      ((hasFDerivAt_sumSq p.1).comp p hasFDerivAt_fst).fderiv
    rw [hd]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', sum_apply,
      smul_apply, ContinuousLinearMap.proj_apply, Pi.smul_apply, smul_eq_mul, mul_assoc,
      mul_left_comm _ (sumSq p.2), ← Finset.mul_sum, ← sq]
    change sumSq p.2 * (2 * sumSq p.1) ≠ 0
    exact mul_ne_zero (by linarith) (mul_ne_zero two_ne_zero h0.ne')

end HigherBord.Torus
