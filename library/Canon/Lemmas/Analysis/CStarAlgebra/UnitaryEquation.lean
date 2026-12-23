/-
Linear differential equations with skew-adjoint coefficients in a C⋆-algebra.
-/
import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.IsAlgClosed.Spectrum

/-!
# The equation `h' = h a` with skew-adjoint coefficients

In a finite-dimensional C⋆-algebra the equation `h' = h a t`, `h 0 = 1`, with skew-adjoint
continuous coefficients has a unitary solution on the whole line, and every unitary element is the
exponential of a skew-adjoint element of norm at most `2 π`.

## Main results

* `UnitaryEquation.exists_solution`: global unitary solutions.
* `UnitaryEquation.eq_exp_mul_mul_exp`: the equation `k' = k X - Y k`.
* `UnitaryEquation.exists_exp_eq`: logarithms of unitary elements.
-/

open Filter Function Set NormedSpace
open scoped Topology NNReal Real ContDiff

noncomputable section

namespace UnitaryEquation

section Banach

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- The solutions of `k' = k X - Y k` are `exp (-tY) k₀ exp (tX)`. -/
theorem eq_exp_mul_mul_exp {k : ℝ → A} {X Y : A}
    (hk : ∀ t, HasDerivAt k (k t * X - Y * k t) t) (t : ℝ) :
    k t = exp ((-t) • Y) * k 0 * exp (t • X) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  have hd : ∀ u, HasDerivAt (fun v : ℝ => exp (v • Y) * k v * exp ((-v) • X)) 0 u := fun u => by
    have h1 : HasDerivAt (fun v : ℝ => exp (v • Y)) (exp (u • Y) * Y) u :=
      hasDerivAt_exp_smul_const Y u
    have h2 : HasDerivAt (fun v : ℝ => exp ((-v) • X)) (-X * exp ((-u) • X)) u := by
      simpa [neg_smul] using hasDerivAt_exp_smul_const' (-X) u
    refine ((h1.mul (hk u)).mul h2).congr_deriv ?_
    simp only [Pi.mul_apply, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, mul_assoc]
    abel
  have h := is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt) (fun u => (hd u).deriv)
    t 0
  simp only [neg_zero, zero_smul, exp_zero, one_mul, mul_one] at h
  have hl : ∀ (u : ℝ) (Z : A), exp ((-u) • Z) * exp (u • Z) = 1 := fun u Z => by
    rw [← exp_add_of_commute (((Commute.refl Z).smul_left _).smul_right _), ← add_smul,
      neg_add_cancel, zero_smul, exp_zero]
  calc k t = exp ((-t) • Y) * exp (t • Y) * k t * (exp ((-t) • X) * exp (t • X)) := by
        rw [hl, hl, one_mul, mul_one]
    _ = exp ((-t) • Y) * (exp (t • Y) * k t * exp ((-t) • X)) * exp (t • X) := by
        simp only [mul_assoc]
    _ = exp ((-t) • Y) * k 0 * exp (t • X) := by rw [h]

end Banach

variable {A : Type*} [CStarAlgebra A] [FiniteDimensional ℝ A]

/-- One-sided inverses in a finite-dimensional algebra are two-sided. -/
theorem mul_eq_one_symm {a b : A} (h : a * b = 1) : b * a = 1 := by
  have hinj : Injective (LinearMap.mulLeft ℝ b) := fun x y hxy => by
    have := congrArg (a * ·) (show b * x = b * y from hxy)
    simpa [← mul_assoc, h] using this
  obtain ⟨c, hc⟩ := LinearMap.injective_iff_surjective.1 hinj (1 : A)
  have hc : b * c = 1 := hc
  rwa [← left_inv_eq_right_inv h hc] at hc

/-- An element with `h h⋆ = 1` is unitary. -/
theorem mem_unitary_of_mul_star_eq_one {h : A} (hh : h * star h = 1) : h ∈ unitary A :=
  Unitary.mem_iff.2 ⟨mul_eq_one_symm hh, hh⟩

omit [FiniteDimensional ℝ A] in
/-- A solution with skew-adjoint coefficients and unitary initial value has `h h⋆ = 1`. -/
theorem mul_star_eq_one {a : ℝ → A} {h : ℝ → A} {S : Set ℝ} (hS : Convex ℝ S) (h0 : (0 : ℝ) ∈ S)
    (c : ℝ → ℝ) (ha : ∀ t, star (a t) = -a t) (hh0 : h 0 = 1)
    (hd : ∀ t ∈ S, HasDerivWithinAt h (c t • (h t * a t)) S t) :
    ∀ t ∈ S, h t * star (h t) = 1 := fun t ht => by
  have hF : ∀ u ∈ S, HasDerivWithinAt (fun v => h v * star (h v)) 0 S u := fun u hu => by
    refine ((hd u hu).mul (hd u hu).star).congr_deriv ?_
    simp [star_smul, ha, mul_assoc]
  have h := hS.norm_image_sub_le_of_norm_hasDerivWithin_le hF (fun u _ => (norm_zero).le) h0 ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero, hh0] at h
  simpa using h

/-- A unitary solution on an interval around zero. -/
theorem exists_solution_Icc {a : ℝ → A} (hc : Continuous a) (ha : ∀ t, star (a t) = -a t)
    (n : ℕ) : ∃ h : ℝ → A, h 0 = 1 ∧ (∀ t ∈ Icc (-(n : ℝ)) n, h t * star (h t) = 1) ∧
      ∀ t ∈ Icc (-(n : ℝ)) n, HasDerivWithinAt h (h t * a t) (Icc (-(n : ℝ)) n) t := by
  obtain hA | hA := subsingleton_or_nontrivial A
  · exact ⟨fun _ => 1, rfl, fun _ _ => Subsingleton.elim _ _, fun t _ =>
      (hasDerivWithinAt_const t _ (1 : A)).congr_deriv (Subsingleton.elim _ _)⟩
  let b : ContDiffBump (0 : A) := ⟨2, 3, by norm_num, by norm_num⟩
  have hg : ContDiff ℝ ∞ fun x : A => b x • x := b.contDiff.smul contDiff_id
  obtain ⟨L₀, hL₀⟩ := hg.lipschitzWith_of_hasCompactSupport b.hasCompactSupport.smul_right
    (by simp)
  have hb : ∀ x : A, ‖b x • x‖ ≤ 3 := fun x => by
    rw [norm_smul, Real.norm_of_nonneg b.nonneg]
    by_cases hx : x ∈ Metric.ball (0 : A) b.rOut
    · exact (mul_le_of_le_one_left (norm_nonneg x) b.le_one).trans (mem_ball_zero_iff.1 hx).le
    · rw [← b.support_eq, notMem_support] at hx
      simp [hx]
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -(n : ℝ)) (b := n)).exists_bound_of_continuousOn
    hc.continuousOn
  set M' := M.toNNReal
  have hM' : ∀ t ∈ Icc (-(n : ℝ)) n, ‖a t‖₊ ≤ M' := fun t ht => by
    rw [← NNReal.coe_le_coe, coe_nnnorm]
    exact (hM t ht).trans (Real.le_coe_toNNReal M)
  have hpl : IsPicardLindelof (fun t x => b x • (x * a t))
      (⟨0, by simp, by simp⟩ : Icc (-(n : ℝ)) n) 1 (3 * M' * n) 0 (3 * M') (M' * L₀) := by
    refine ⟨fun t ht => ?_, fun x _ => ?_, fun t ht x _ => ?_, by simp⟩
    · refine (LipschitzWith.of_dist_le_mul fun x y => ?_).lipschitzOnWith
      simp only [dist_eq_norm, ← smul_mul_assoc, ← sub_mul]
      refine (norm_mul_le _ _).trans ?_
      rw [NNReal.coe_mul, mul_comm (M' : ℝ), mul_right_comm]
      have hxy : ‖b x • x - b y • y‖ ≤ L₀ * ‖x - y‖ := by
        simpa [dist_eq_norm] using hL₀.dist_le_mul x y
      exact mul_le_mul hxy (NNReal.coe_le_coe.2 (hM' t ht)) (norm_nonneg _) (by positivity)
    · exact ((continuous_const.mul hc).const_smul (b x)).continuousOn
    · rw [← smul_mul_assoc, NNReal.coe_mul]
      exact (norm_mul_le _ _).trans (mul_le_mul (hb x) (NNReal.coe_le_coe.2 (hM' t ht))
        (norm_nonneg _) (by norm_num))
  obtain ⟨h, hh0, hd⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hone := mul_star_eq_one (convex_Icc _ _) (by simp : (0 : ℝ) ∈ Icc (-(n : ℝ)) n)
    (fun t => b (h t)) ha hh0 hd
  refine ⟨h, hh0, hone, fun t ht => ?_⟩
  refine (hd t ht).congr_deriv ?_
  rw [b.one_of_mem_closedBall, one_smul]
  rw [mem_closedBall_zero_iff, CStarRing.norm_of_mem_unitary
    (mem_unitary_of_mul_star_eq_one (hone t ht))]
  norm_num

/-- **Global solutions.** The equation `h' = h a t` with `h 0 = 1` and skew-adjoint continuous
coefficients has a unitary solution. -/
theorem exists_solution {a : ℝ → A} (hc : Continuous a) (ha : ∀ t, star (a t) = -a t) :
    ∃ h : ℝ → A, h 0 = 1 ∧ (∀ t, h t ∈ unitary A) ∧ ∀ t, HasDerivAt h (h t * a t) t := by
  choose h h0 hone hd using exists_solution_Icc hc ha
  have hag : ∀ {m n : ℕ}, m ≤ n → EqOn (h n) (h m) (Icc (-(m : ℝ)) m) := fun {m n} hmn => by
    have hsub : Icc (-(m : ℝ)) m ⊆ Icc (-(n : ℝ)) n :=
      Icc_subset_Icc (neg_le_neg (Nat.cast_le.2 hmn)) (Nat.cast_le.2 hmn)
    intro t ht
    have hz : ∀ u ∈ Icc (-(m : ℝ)) m,
        HasDerivWithinAt (fun v => h n v * star (h m v)) 0 (Icc (-(m : ℝ)) m) u := fun u hu => by
      refine (((hd n u (hsub hu)).mono hsub).mul (hd m u hu).star).congr_deriv ?_
      simp [ha, mul_assoc]
    have := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le hz
      (fun u _ => (norm_zero).le) (by simp : (0 : ℝ) ∈ Icc (-(m : ℝ)) m) ht
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero, h0, h0, one_mul, star_one] at this
    calc h n t = h n t * (star (h m t) * h m t) := by
          rw [mul_eq_one_symm (hone m t ht), mul_one]
      _ = h m t := by rw [← mul_assoc, this, one_mul]
  let N : ℝ → ℕ := fun t => ⌈|t|⌉₊ + 1
  have hN : ∀ t, t ∈ Ioo (-(N t : ℝ)) (N t) := fun t => by
    have := abs_le.1 (Nat.le_ceil |t|)
    simp only [N, Nat.cast_add, Nat.cast_one, mem_Ioo]
    constructor <;> linarith
  refine ⟨fun t => h (N t) t, h0 _, fun t => mem_unitary_of_mul_star_eq_one
    (hone _ t (Ioo_subset_Icc_self (hN t))), fun t => ?_⟩
  refine ((hd _ t (Ioo_subset_Icc_self (hN t))).hasDerivAt
    (Icc_mem_nhds (hN t).1 (hN t).2)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds (hN t).1 (hN t).2] with u hu
  rcases le_total (N u) (N t) with hle | hle
  · exact (hag hle (Ioo_subset_Icc_self (hN u))).symm
  · exact hag hle (Ioo_subset_Icc_self hu)

omit [FiniteDimensional ℝ A] in
/-- The exponential of a skew-adjoint element is unitary. -/
theorem star_exp_mul_exp {X : A} (hX : star X = -X) (t : ℝ) :
    star (exp (t • X)) = exp ((-t) • X) := by
  rw [star_exp, star_smul, hX, star_trivial, smul_neg, neg_smul]

/-- **Logarithms.** A unitary element is the exponential of a skew-adjoint element of norm at most
`2 π`. -/
theorem exists_exp_eq {u : A} (hu : u ∈ unitary A) :
    ∃ X : A, star X = -X ∧ ‖X‖ ≤ 2 * π ∧ exp X = u := by
  obtain hA | hA := subsingleton_or_nontrivial A
  · exact ⟨0, Subsingleton.elim _ _, by simp [Real.pi_pos.le], Subsingleton.elim _ _⟩
  have : Module.Finite ℂ A := Module.Finite.of_restrictScalars_finite ℝ ℂ A
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  have hfin : (spectrum ℂ u).Finite := by
    have hp : minpoly ℂ u ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral u)
    refine ((minpoly ℂ u).roots.toFinset.finite_toSet).subset fun z hz => ?_
    have h := spectrum.subset_polynomial_aeval u (minpoly ℂ u) ⟨z, hz, rfl⟩
    rw [minpoly.aeval, spectrum.zero_eq] at h
    simpa [Polynomial.mem_roots hp] using h
  obtain ⟨w, hw, hwu⟩ : ∃ w : ℂ, ‖w‖ = 1 ∧ -w⁻¹ ∉ spectrum ℂ u := by
    have hinf : (range fun θ : Ioo (0 : ℝ) 1 => -(Complex.exp (θ * Complex.I))⁻¹).Infinite := by
      have : Infinite (Ioo (0 : ℝ) 1) := (Ioo_infinite zero_lt_one).to_subtype
      refine infinite_range_of_injective fun a b hab => Subtype.ext ?_
      have hab := congrArg Complex.arg (inv_injective (neg_injective hab))
      rwa [Complex.arg_exp_mul_I, Complex.arg_exp_mul_I,
        toIocMod_eq_self _ |>.2 ⟨by linarith [a.2.1, Real.pi_pos],
          by linarith [a.2.2, Real.two_le_pi]⟩,
        toIocMod_eq_self _ |>.2 ⟨by linarith [b.2.1, Real.pi_pos],
          by linarith [b.2.2, Real.two_le_pi]⟩] at hab
    obtain ⟨_, ⟨θ, rfl⟩, hθ⟩ := (hinf.sdiff hfin).nonempty
    exact ⟨Complex.exp ((θ : ℝ) * Complex.I), by simp [Complex.norm_exp_ofReal_mul_I], hθ⟩
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  set v := w • u with hv
  have hvu : v ∈ unitary A := by
    rw [hv]
    refine Unitary.mem_iff.2 ⟨?_, ?_⟩ <;>
      simp [smul_smul, Complex.mul_conj', Complex.conj_mul', hw, (Unitary.mem_iff.1 hu).1,
        (Unitary.mem_iff.1 hu).2]
  have hlt : ‖(⟨v, hvu⟩ : unitary A).1 - 1‖ < 2 := by
    refine (Unitary.spectrum_subset_slitPlane_iff_norm_lt_two hvu).1 ?_
    refine (Complex.subset_slitPlane_iff_of_subset_sphere
      (spectrum.subset_circle_of_unitary hvu)).2 fun h => hwu ?_
    rw [hv, ← Units.smul_mk0 hw0, spectrum.unit_smul_eq_smul, Set.mem_smul_set_iff_inv_smul_mem]
      at h
    simpa [Units.smul_def, div_eq_mul_inv, mul_comm] using h
  set x : selfAdjoint A := Unitary.argSelfAdjoint ⟨v, hvu⟩
  have hx : exp (Complex.I • (x : A)) = v := by
    have h := congrArg Subtype.val (expUnitary_argSelfAdjoint (u := ⟨v, hvu⟩) hlt)
    rwa [selfAdjoint.expUnitary_coe] at h
  refine ⟨Complex.I • (x : A) + (-((w.arg : ℂ) * Complex.I)) • (1 : A), ?_, ?_, ?_⟩
  · simp [star_smul, x.2.star_eq, Complex.conj_ofReal, neg_add_rev, add_comm]
  · refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Complex.norm_I, one_mul, norm_neg, norm_mul, Complex.norm_I,
      Complex.norm_real, norm_one, mul_one, mul_one, two_mul]
    exact add_le_add (Unitary.norm_argSelfAdjoint_le_pi _) (Complex.abs_arg_le_pi w)
  · rw [exp_add_of_commute ((Commute.one_right _).smul_right _), hx,
      ← Algebra.algebraMap_eq_smul_one,
      ← algebraMap_exp_comm, ← Complex.exp_eq_exp_ℂ, ← Algebra.commutes, ← Algebra.smul_def, hv,
      smul_smul]
    have hwe : Complex.exp ((w.arg : ℂ) * Complex.I) = w := by
      simpa [hw] using Complex.norm_mul_exp_arg_mul_I w
    rw [Complex.exp_neg, hwe, inv_mul_cancel₀ hw0, one_smul]

end UnitaryEquation
