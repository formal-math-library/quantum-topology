/-
Natural solutions of integral linear equations with a real nonnegative solution.
-/
import Mathlib.Algebra.Algebra.Rat
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Integral weights

A finite system of homogeneous linear equations with integer coefficients that has a nonnegative
real solution has a solution in natural numbers with the same support. This turns a measure that
solves gluing equations into numbers of copies of the pieces to be glued.
-/

open scoped Topology

namespace CubeComplex.Agol

variable {I J : Type*} [Fintype I]

/-- A nonnegative real solution of integral homogeneous equations can be replaced by a natural
one with the same support. -/
theorem exists_nat_solution_same_support (A : J → I → ℤ) (w : I → ℝ) (h0 : ∀ i, 0 ≤ w i)
    (hA : ∀ j, ∑ i, (A j i : ℝ) * w i = 0) :
    ∃ N : I → ℕ, (∀ j, ∑ i, A j i * (N i : ℤ) = 0) ∧ ∀ i, 0 < N i ↔ 0 < w i := by
  classical
  let W : Submodule ℚ ℝ := Submodule.span ℚ (Set.range w)
  have hfin : Module.Finite ℚ W :=
    Module.Finite.iff_fg.2 (Submodule.fg_span (Set.finite_range w))
  let B := Module.finBasis ℚ W
  let q : I → Fin (Module.finrank ℚ W) → ℚ :=
    fun i => B.repr ⟨w i, Submodule.subset_span ⟨i, rfl⟩⟩
  let s : Fin (Module.finrank ℚ W) → ℝ := fun t => (B t : ℝ)
  have hw : ∀ i, w i = ∑ t, (q i t : ℝ) * s t := fun i => by
    have h := congrArg (Subtype.val : W → ℝ)
      (B.sum_repr ⟨w i, Submodule.subset_span ⟨i, rfl⟩⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Rat.smul_def] at h
    exact h.symm
  have hq : ∀ j t, ∑ i, (A j i : ℚ) * q i t = 0 := fun j t => by
    have hzero : ∑ i, (A j i : ℚ) •
        (⟨w i, Submodule.subset_span ⟨i, rfl⟩⟩ : W) = 0 := by
      apply Subtype.ext
      simpa [Submodule.coe_sum, Rat.smul_def] using hA j
    have h := congrArg (fun x => B.repr x t) hzero
    simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul,
      map_zero, Finsupp.zero_apply] at h
    exact h
  -- rationals near the basis vectors keep every positive weight positive
  have hopen : IsOpen {x : Fin (Module.finrank ℚ W) → ℝ |
      ∀ i, 0 < w i → 0 < ∑ t, (q i t : ℝ) * x t} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ =>
      isOpen_lt continuous_const (by fun_prop)
  obtain ⟨x, hx⟩ := (DenseRange.piMap fun _ : Fin (Module.finrank ℚ W) =>
    (Rat.denseRange_cast (𝕜 := ℝ))).exists_mem_open hopen
      ⟨s, fun i hi => by rwa [← hw i]⟩
  let y : I → ℚ := fun i => if 0 < w i then ∑ t, q i t * x t else 0
  have hy0 : ∀ i, w i = 0 → ∀ t, q i t = 0 := fun i hi t => by
    have hzero : (⟨w i, Submodule.subset_span ⟨i, rfl⟩⟩ : W) = 0 := Subtype.ext hi
    simp [q, hzero]
  have hy : ∀ i, y i = ∑ t, q i t * x t := fun i => by
    by_cases hi : 0 < w i
    · simp [y, hi]
    · simp [y, hi, hy0 i (le_antisymm (not_lt.1 hi) (h0 i))]
  have hypos : ∀ i, 0 < w i → 0 < y i := fun i hi => by
    have h := hx i hi
    rw [hy]
    simp only [Pi.map_apply] at h
    exact_mod_cast h
  have hyzero : ∀ i, ¬0 < w i → y i = 0 := fun i hi => by simp [y, hi]
  have hAy : ∀ j, ∑ i, (A j i : ℚ) * y i = 0 := fun j => by
    simp only [hy, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp [← Finset.sum_mul, hq]
  -- clear the denominators
  let D : ℕ := ∏ i, (y i).den
  have hDpos : 0 < D := Finset.prod_pos fun i _ => (y i).den_pos
  have hint : ∀ i, ∃ n : ℤ, (n : ℚ) = D * y i := fun i => by
    obtain ⟨m, hm⟩ : (y i).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    refine ⟨(y i).num * m, ?_⟩
    rw [hm, Int.cast_mul, Nat.cast_mul, mul_right_comm, Int.cast_natCast, Rat.den_mul_eq_num]
  choose n hn using hint
  have hn0 : ∀ i, 0 ≤ n i := fun i => by
    by_cases hi : 0 < w i
    · have : (0 : ℚ) ≤ n i := by rw [hn]; exact mul_nonneg (by positivity) (hypos i hi).le
      exact_mod_cast this
    · have : (n i : ℚ) = 0 := by rw [hn, hyzero i hi, mul_zero]
      exact le_of_eq (by exact_mod_cast this.symm)
  refine ⟨fun i => (n i).toNat, fun j => ?_, fun i => ?_⟩
  · simp only [Int.toNat_of_nonneg (hn0 _)]
    have : (∑ i, (A j i : ℚ) * n i) = 0 := by
      simp only [hn, mul_left_comm _ (D : ℚ), ← Finset.mul_sum, hAy, mul_zero]
    exact_mod_cast this
  · have hiff : 0 < (n i).toNat ↔ (0 : ℚ) < n i := by
      rw [Int.cast_pos]; omega
    rw [hiff, hn, mul_pos_iff_of_pos_left (by exact_mod_cast hDpos)]
    refine ⟨fun hpos => ?_, hypos i⟩
    by_contra hi
    exact absurd hpos (by simp [hyzero i hi])

end CubeComplex.Agol
