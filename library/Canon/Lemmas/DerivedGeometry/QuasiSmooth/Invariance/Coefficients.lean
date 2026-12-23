import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Matrices acting on chains with coefficients in a module

Rows `f i` of finitely many scalars act on finitely supported chains with coefficients in any
module, compatibly with composition.

* `DerivedGeometry.coefficientMap`: the action;
* `DerivedGeometry.coefficientMap_comp`: composition.
-/

universe u v w

namespace DerivedGeometry

variable {R : Type u} [CommRing R] (N : Type v) [AddCommGroup N] [Module R N]
  {ι κ θ : Type w} (f : ι → κ →₀ R)

/-- The action of a matrix on chains with coefficients. -/
noncomputable def coefficientMap : (ι →₀ N) →ₗ[R] (κ →₀ N) :=
  Finsupp.lsum R fun i => (f i).sum fun j h => h • Finsupp.lsingle j

/-- A basis chain goes to its row. -/
theorem coefficientMap_single (i : ι) (y : N) :
    coefficientMap N f (Finsupp.single i y) =
      Finsupp.mapRange.linearMap (LinearMap.toSpanSingleton R N y) (f i) := by
  classical
  refine Finsupp.ext fun j => ?_
  rw [coefficientMap, Finsupp.lsum_single]
  simp only [Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply, Finsupp.lsingle_apply,
    Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.mapRange.linearMap_apply,
    Finsupp.mapRange_apply, LinearMap.toSpanSingleton_apply]
  rw [Finset.sum_eq_single j (fun l _ hl => by rw [Finsupp.single_eq_of_ne hl.symm, smul_zero])
    (fun hj => by rw [Finsupp.notMem_support_iff.1 hj, zero_smul]), Finsupp.single_eq_same]

theorem coefficientMap_comp (g : κ → θ →₀ R) (x : ι →₀ N) :
    coefficientMap N g (coefficientMap N f x) =
      coefficientMap N (fun i => Finsupp.linearCombination R g (f i)) x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | single i y =>
    rw [coefficientMap_single, coefficientMap_single]
    induction f i using Finsupp.induction_linear with
    | zero => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | single j c =>
      rw [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single, coefficientMap_single,
        Finsupp.linearCombination_single, map_smul, LinearMap.toSpanSingleton_apply]
      refine Finsupp.ext fun l => ?_
      simp [smul_smul, mul_comm]

theorem coefficientMap_add (g : ι → κ →₀ R) (x : ι →₀ N) :
    coefficientMap N (fun i => f i + g i) x = coefficientMap N f x + coefficientMap N g x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq]; rw [add_add_add_comm]
  | single i y => simp only [coefficientMap_single, map_add]

theorem coefficientMap_single_one (x : ι →₀ N) :
    coefficientMap N (fun i => Finsupp.single i (1 : R)) x = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | single i y => simp [coefficientMap_single, LinearMap.toSpanSingleton_apply]

/-- Entries outside the rows of the support vanish. -/
theorem coefficientMap_apply_eq_zero (x : ι →₀ N) (l : κ) (h : ∀ i, x i = 0 ∨ f i l = 0) :
    coefficientMap N f x l = 0 := by
  rw [← x.sum_single, map_finsuppSum, Finsupp.sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rcases h i with hi | hi
  · rw [hi]; simp
  · rw [coefficientMap_single, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply, hi,
      map_zero]

end DerivedGeometry
