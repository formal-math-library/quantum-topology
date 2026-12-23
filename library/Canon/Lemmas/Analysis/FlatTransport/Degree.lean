/-
The degrees of the transport: membership in graded pieces and the term of degree one.
-/
import Canon.Lemmas.Analysis.FlatTransport.GroupLike
import Mathlib.Algebra.GradedMonoid

/-!
# The degrees of the transport

When the coefficients have degree one the term of degree `k` of the transport has degree `k`.
The term of degree one is additive along polygons: on a path on which the forms have primitives
piece by piece it is the sum of the increments of the primitives times the coefficients.

## Main results

* `FlatTransport.coeff_algTransport_mem`.
* `FlatTransport.coeff_one_algPolyProd`.
-/

open Set MeasureTheory

noncomputable section

namespace FlatTransport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {P : Type*} [Fintype P]
  {A : Type*} [Ring A] [Algebra ℂ A]

/-- With coefficients of degree one the term of degree `k` of the transport has degree `k`. -/
theorem coeff_algTransport_mem (𝒜 : ℕ → Submodule ℂ A) [SetLike.GradedMonoid 𝒜]
    (η : P → E → E →L[ℂ] ℂ) {T : P → A} (hT : ∀ p, T p ∈ 𝒜 1) (X : Set E) (f : ℝ → E) (k : ℕ) :
    PowerSeries.coeff k (algTransport η T X f) ∈ 𝒜 k := by
  have hone : ∀ k, PowerSeries.coeff k (1 : PowerSeries A) ∈ 𝒜 k := fun k => by
    rw [PowerSeries.coeff_one]
    split_ifs with h
    · exact h ▸ SetLike.one_mem_graded 𝒜
    · exact zero_mem _
  have hword : ∀ (k : ℕ) (w : Fin k → P), wordProd T w ∈ 𝒜 k := fun k => by
    induction k with
    | zero => exact fun w => by simpa [wordProd] using SetLike.one_mem_graded 𝒜
    | succ k ih =>
      intro w
      rw [wordProd_succ]
      exact SetLike.mul_mem_graded (ih _) (hT _)
  have hpoly : ∀ (z : ℕ → E) (i k : ℕ), PowerSeries.coeff k (algPolyProd η T z i) ∈ 𝒜 k := by
    intro z i
    induction i with
    | zero => exact hone
    | succ i ih =>
      intro k
      rw [algPolyProd, PowerSeries.coeff_mul]
      refine Submodule.sum_mem _ fun p hp => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      refine hp ▸ SetLike.mul_mem_graded (ih p.1) ?_
      rw [algSeries, PowerSeries.coeff_mk]
      exact Submodule.sum_mem _ fun w _ => Submodule.smul_mem _ _ (hword _ w)
  rw [algTransport]
  split_ifs
  · exact hpoly _ _ _
  · exact hone k

/-- The term of degree one of a product over a polygon adds up over the sides. -/
theorem coeff_one_algPolyProd (η : P → E → E →L[ℂ] ℂ) (T : P → A) (z : ℕ → E) (i : ℕ) :
    PowerSeries.coeff 1 (algPolyProd η T z i) = ∑ j ∈ Finset.range i, ∑ p,
      (∫ s in (0 : ℝ)..1, η p (AffineMap.lineMap (z j) (z (j + 1)) s) (z (j + 1) - z j)) •
        T p := by
  induction i with
  | zero => simp [algPolyProd]
  | succ i ih =>
    have h0 : PowerSeries.coeff 0 (algPolyProd η T z i) = 1 := by
      clear ih
      induction i with
      | zero => simp [algPolyProd]
      | succ i ih =>
        rw [algPolyProd, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
          ih, algSeries, PowerSeries.coeff_mk]
        simp [wordProd]
    rw [algPolyProd, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.antidiagonal_zero, Finset.sum_singleton, h0, one_mul, zero_add, ih,
      Finset.sum_range_succ, algSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk, add_comm]
    congr 1
    · simp [wordProd]
    · rw [← (Equiv.funUnique (Fin 1) P).symm.sum_comp]
      refine Finset.sum_congr rfl fun p _ => ?_
      congr 1
      · rw [wordInt_succ]
        refine intervalIntegral.integral_congr fun s _ => ?_
        have hd : deriv (fun t : ℝ => AffineMap.lineMap (z i) (z (i + 1)) t) s = z (i + 1) - z i :=
          AffineMap.hasDerivAt_lineMap.deriv
        simp [hd]
      · simp [wordProd]

end FlatTransport

end
