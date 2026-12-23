import Mathlib.GroupTheory.Coxeter.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing

/-!
# Cartan matrices with a finite Weyl group are symmetrizable

Let `A` be a Cartan matrix whose Coxeter matrix gives a finite group `W`.  The group acts on the
root lattice by the simple reflections, and the sum over `W` of the translates of the standard form
is an invariant positive definite form.  So `A` has symmetrizers, the square lengths of the simple
roots.

## Main result

* `AdditionalLemmas.exists_symmetrizer`: the symmetrizers.
-/

open Matrix

namespace AdditionalLemmas

variable {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℤ)

/-- The simple reflection `s_i x = x - ⟨x, α_i^∨⟩ α_i` of the root lattice, for the Cartan matrix
`a_ij = ⟨α_j, α_i^∨⟩`. -/
def latticeReflection (i : I) : Module.End ℤ (I → ℤ) :=
  1 - (LinearMap.toSpanSingleton ℤ (I → ℤ) (Pi.single i 1)).comp
    ((LinearMap.proj i).comp A.mulVecLin)

theorem latticeReflection_apply (i : I) (x : I → ℤ) :
    latticeReflection A i x = x - (A *ᵥ x) i • Pi.single i 1 := rfl

theorem latticeReflection_single (i j : I) :
    latticeReflection A i (Pi.single j 1) = Pi.single j 1 - A i j • Pi.single i 1 := by
  rw [latticeReflection_apply, mulVec_single_one, col_apply]

variable {A}

/-- A simple reflection is an involution. -/
theorem latticeReflection_mul_self (h : ∀ i, A i i = 2) (i : I) :
    latticeReflection A i * latticeReflection A i = 1 := by
  refine LinearMap.ext fun x => ?_
  rw [Module.End.mul_apply, latticeReflection_apply A i x, map_sub, map_smul,
    latticeReflection_single, latticeReflection_apply, h, Module.End.one_apply]
  module

/-- The quadratic relation of the product of two simple reflections on the plane of their roots. -/
theorem latticeReflection_quadratic (h : ∀ i, A i i = 2) (i j : I) :
    let T := latticeReflection A i * latticeReflection A j
    (T * T - (A i j * A j i - 2) • T + 1) * (T - 1) = 0 := by
  intro T
  have hi : T (Pi.single i 1) =
      (A i j * A j i - 1) • Pi.single i 1 - A j i • (Pi.single j 1 : I → ℤ) := by
    simp only [T, Module.End.mul_apply, latticeReflection_single, map_sub, map_smul, h]
    module
  have hj : T (Pi.single j 1) = A i j • Pi.single i 1 - (Pi.single j 1 : I → ℤ) := by
    simp only [T, Module.End.mul_apply, latticeReflection_single, map_sub, map_smul, h]
    module
  refine LinearMap.ext fun x => ?_
  have hx : (T - 1) x = -((A *ᵥ x) i - (A *ᵥ x) j * A i j) • Pi.single i 1 -
      (A *ᵥ x) j • (Pi.single j 1 : I → ℤ) := by
    simp only [T, LinearMap.sub_apply, Module.End.mul_apply, Module.End.one_apply,
      latticeReflection_apply A j x, map_sub, map_smul, latticeReflection_single]
    rw [latticeReflection_apply]
    module
  rw [Module.End.mul_apply, hx]
  simp only [LinearMap.add_apply, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply,
    Module.End.one_apply, map_sub, map_smul, hi, hj, LinearMap.zero_apply]
  module

/-- The simple reflections satisfy the relations of the Coxeter matrix. -/
theorem isLiftable_latticeReflection {M : CoxeterMatrix I} (h : ∀ i, A i i = 2)
    (h0 : ∀ i j, i ≠ j → (A i j = 0 ↔ A j i = 0))
    (hM : ∀ i j, i ≠ j →
      (A i j * A j i, M i j) ∈ [(0, 2), (1, 3), (2, 4), (3, 6)]) :
    M.IsLiftable (latticeReflection A) := by
  intro i j
  obtain rfl | hij := eq_or_ne i j
  · rw [M.diagonal, pow_one, latticeReflection_mul_self h]
  have hT := latticeReflection_quadratic h i j
  have hm := hM i j hij
  set T := latticeReflection A i * latticeReflection A j with hTdef
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨hc, hm⟩ | ⟨hc, hm⟩ | ⟨hc, hm⟩ | ⟨hc, hm⟩ <;> rw [hm]
  · have hz : A i j = 0 ∧ A j i = 0 := by
      rcases mul_eq_zero.mp hc with h1 | h1
      · exact ⟨h1, (h0 i j hij).mp h1⟩
      · exact ⟨(h0 i j hij).mpr h1, h1⟩
    have hcomm : latticeReflection A i * latticeReflection A j =
        latticeReflection A j * latticeReflection A i := by
      refine LinearMap.ext fun x => ?_
      simp only [Module.End.mul_apply, latticeReflection_apply A _ x, map_sub, map_smul,
        latticeReflection_single, hz.1, hz.2]
      module
    rw [hTdef, pow_two]
    nth_rw 2 [hcomm]
    rw [mul_assoc, ← mul_assoc (latticeReflection A j), latticeReflection_mul_self h, one_mul,
      latticeReflection_mul_self h]
  all_goals
    rw [hc] at hT
    rw [← sub_eq_zero]
  · rw [← hT]
    noncomm_ring
  · have := congrArg (· * (T + 1)) hT
    simp only [zero_mul] at this
    rw [← this]
    noncomm_ring
  · have := congrArg (· * ((T + 1) * (T * T + T + 1))) hT
    simp only [zero_mul] at this
    rw [← this]
    noncomm_ring

/-- **A Cartan matrix with a finite Weyl group is symmetrizable**, and the symmetrized matrix is
positive definite. -/
theorem exists_symmetrizer {M : CoxeterMatrix I} [Finite M.Group] (h : ∀ i, A i i = 2)
    (h0 : ∀ i j, i ≠ j → (A i j = 0 ↔ A j i = 0))
    (hM : ∀ i j, i ≠ j →
      (A i j * A j i, M i j) ∈ [(0, 2), (1, 3), (2, 4), (3, 6)]) :
    ∃ d : I → ℕ, (∀ i, 0 < d i) ∧ (∀ i j, (d i : ℤ) * A i j = d j * A j i) ∧
      ∀ β : I → ℤ, β ≠ 0 → 0 < ∑ i, β i * (d i * (A *ᵥ β) i) := by
  have := Fintype.ofFinite M.Group
  let ρ : M.Group →* Module.End ℤ (I → ℤ) :=
    M.toCoxeterSystem.lift ⟨latticeReflection A, isLiftable_latticeReflection h h0 hM⟩
  let B : LinearMap.BilinForm ℤ (I → ℤ) := ∑ w, (dotProductBilin ℤ ℤ).compl₁₂ (ρ w) (ρ w)
  have hB (x y : I → ℤ) : B x y = ∑ w, ρ w x ⬝ᵥ ρ w y := by
    simp only [B, LinearMap.sum_apply, LinearMap.compl₁₂_apply, dotProductBilin_apply_apply]
  have hinv (i : I) (x y : I → ℤ) :
      B (latticeReflection A i x) (latticeReflection A i y) = B x y := by
    have hi : ρ (M.toCoxeterSystem.simple i) = latticeReflection A i :=
      M.toCoxeterSystem.lift_apply_simple _ i
    rw [hB, hB, ← hi]
    refine Fintype.sum_equiv (Equiv.mulRight (M.toCoxeterSystem.simple i)) _ _ fun w => ?_
    simp only [Equiv.coe_mulRight, map_mul, Module.End.mul_apply]
  have hcomm (x y : I → ℤ) : B x y = B y x := by
    simp only [hB, dotProduct_comm]
  have hpos (x : I → ℤ) (hx : x ≠ 0) : 0 < B x x := by
    rw [hB]
    refine Finset.sum_pos' (fun w _ => ?_) ⟨1, Finset.mem_univ _, ?_⟩
    · exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    · rw [map_one, Module.End.one_apply]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
      exact Finset.sum_pos' (fun i _ => mul_self_nonneg _)
        ⟨i, Finset.mem_univ _, mul_self_pos.mpr hi⟩
  have hne (i : I) : (Pi.single i 1 : I → ℤ) ≠ 0 := by simp
  have hroot (i : I) (x : I → ℤ) :
      2 * B (Pi.single i 1) x = B (Pi.single i 1) (Pi.single i 1) * (A *ᵥ x) i := by
    have := hinv i (Pi.single i 1) x
    rw [latticeReflection_single, latticeReflection_apply, h] at this
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at this
    linear_combination -this
  have hd (i : I) : ((B (Pi.single i 1) (Pi.single i 1)).toNat : ℤ) =
      B (Pi.single i 1) (Pi.single i 1) := Int.toNat_of_nonneg (hpos _ (hne i)).le
  have hcol (i j : I) : (A *ᵥ Pi.single j 1) i = A i j := by rw [mulVec_single_one, col_apply]
  refine ⟨fun i => (B (Pi.single i 1) (Pi.single i 1)).toNat,
    fun i => Int.lt_toNat.mpr (hpos _ (hne i)), fun i j => ?_, fun β hβ => ?_⟩
  · rw [hd, hd, ← hcol i j, ← hcol j i, ← hroot, ← hroot, hcomm]
  · have hsum (f : (I → ℤ) →ₗ[ℤ] ℤ) : f β = ∑ i, β i * f (Pi.single i 1) := by
      conv_lhs => rw [← Finset.univ_sum_single β, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← smul_eq_mul, ← map_smul, ← Pi.single_smul', smul_eq_mul, mul_one]
    refine (mul_pos two_pos (hpos β hβ)).trans_eq ?_
    rw [← LinearMap.flip_apply, hsum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [LinearMap.flip_apply, mul_left_comm, hroot, hd]

end AdditionalLemmas
