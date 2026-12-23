/-
Cables and threadings of bands listed in another order, and colours times scalars.
-/
import Canon.Lemmas.Skein.CableClass
import Canon.Skein.Threading

/-!
# Reordered bands and scaled colours

The cable of a family of bands does not depend on the order in which the bands are listed, and a
scalar in front of the colour of a band comes out of the combination of the cables.

## Main results

* `Export.cable_comp_equiv`
* `Export.threadSum_C_mul`
-/

open scoped Manifold ContDiff
open Polynomial

noncomputable section

namespace Export

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

/-- The cable does not depend on the order of the bands. -/
theorem cable_comp_equiv {m n : ℕ} (e : Fin m ≃ Fin n) (b : Fin n → ℝ × ℝ → M) (k : Fin n → ℕ) :
    Skein.cable I (fun i => b (e i)) (fun i => k (e i)) = Skein.cable I b k :=
  congrArg (Skein.FramedLink.ofSet I) (Set.ext fun _ => e.exists_congr_left.trans (by simp))

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommSemiring R] {V : Type*}
  [AddCommMonoid V] [Module R V]

/-- Scalars in front of the colours come out as their product. -/
theorem threadSum_C_mul (a : ι → R) (P : ι → R[X]) (g : (ι → ℕ) → V) :
    Skein.threadSum (fun i => C (a i) * P i) g = (∏ i, a i) • Skein.threadSum P g := by
  rw [Skein.threadSum_eq_sum_of_subset _ g (fun i => (P i).support) fun i j hj => ?_,
    Skein.threadSum, Finset.smul_sum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp only [coeff_C_mul, Finset.prod_mul_distrib, smul_smul]
  · rw [Polynomial.mem_support_iff, coeff_C_mul] at hj
    exact Polynomial.mem_support_iff.2 (right_ne_zero_of_mul hj)

end Export
