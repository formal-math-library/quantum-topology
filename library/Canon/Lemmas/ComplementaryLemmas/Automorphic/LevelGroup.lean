import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.Topology.Algebra.Group.Matrix

/-!
# The level groups `K₀(N)` of `GL₂` over the finite adèles of the rational numbers

The invertible matrices over the finite adèles of `ℚ` which, like their inverses, have integral
entries with lower left entry divisible by `N` make up an open subgroup. A rational matrix in it has
integral entries.

## Main results

* `ComplementaryLemmas.levelGroup`: the group `K₀(N)`.
* `ComplementaryLemmas.isOpen_levelGroup`: it is open.
* `ComplementaryLemmas.exists_int_of_mem_levelGroup`: the rational matrices in it are integral, of
  determinant `±1`, with lower left entry divisible by `N`.
-/

open IsDedekindDomain
open scoped RestrictedProduct

noncomputable section

namespace ComplementaryLemmas

/-- The finite adèles of `ℚ` which are integral at every prime. -/
def integralSubring : Subring (FiniteAdeleRing ℤ ℚ) where
  carrier := {x | ∀ v, x v ∈ v.adicCompletionIntegers ℚ}
  zero_mem' _ := zero_mem _
  one_mem' _ := one_mem _
  add_mem' hx hy v := add_mem (hx v) (hy v)
  mul_mem' hx hy v := mul_mem (hx v) (hy v)
  neg_mem' hx v := neg_mem (hx v)

/-- The integral finite adèles of `ℚ` are open. -/
theorem isOpen_integralSubring : IsOpen (integralSubring : Set (FiniteAdeleRing ℤ ℚ)) :=
  RestrictedProduct.isOpen_forall_mem fun _ => Valued.isOpen_valuationSubring _

/-- A rational number which is integral at every prime is an integer. -/
theorem exists_int_of_mem_integralSubring {q : ℚ}
    (hq : algebraMap ℚ (FiniteAdeleRing ℤ ℚ) q ∈ integralSubring) : ∃ n : ℤ, (n : ℚ) = q := by
  obtain ⟨n, hn⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := ℤ) ℚ q fun v => by
    have h := hq v
    exact (v.valuedAdicCompletion_eq_valuation' q).symm.le.trans h
  exact ⟨n, by simpa using hn⟩

variable (N : ℕ)

/-- The matrices over the finite adèles with integral entries and lower left entry divisible by
`N`. -/
def levelOrder : Submonoid (Matrix (Fin 2) (Fin 2) (FiniteAdeleRing ℤ ℚ)) where
  carrier := {A | (∀ i j, A i j ∈ integralSubring) ∧
    algebraMap ℚ (FiniteAdeleRing ℤ ℚ) (N : ℚ)⁻¹ * A 1 0 ∈ integralSubring}
  one_mem' := ⟨fun i j => by
    rw [Matrix.one_apply]
    split_ifs
    exacts [one_mem _, zero_mem _], by simp [zero_mem]⟩
  mul_mem' {A B} hA hB := by
    refine ⟨fun i j => ?_, ?_⟩
    · rw [Matrix.mul_apply]
      exact sum_mem fun k _ => mul_mem (hA.1 i k) (hB.1 k j)
    · rw [Matrix.mul_apply, Fin.sum_univ_two, mul_add, ← mul_assoc, mul_left_comm]
      exact add_mem (mul_mem hA.2 (hB.1 0 0)) (mul_mem (hA.1 1 1) hB.2)

/-- The group `K₀(N)`. -/
def levelGroup : Subgroup (GL (Fin 2) (FiniteAdeleRing ℤ ℚ)) := (levelOrder N).units

/-- The group `K₀(N)` is open. -/
theorem isOpen_levelGroup :
    IsOpen (levelGroup N : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))) := by
  have h : IsOpen (levelOrder N : Set (Matrix (Fin 2) (Fin 2) (FiniteAdeleRing ℤ ℚ))) := by
    have he : ∀ i j, Continuous fun A : Matrix (Fin 2) (Fin 2) (FiniteAdeleRing ℤ ℚ) => A i j :=
      fun i j => continuous_id.matrix_elem i j
    have h1 : IsOpen {A : Matrix (Fin 2) (Fin 2) (FiniteAdeleRing ℤ ℚ) |
        ∀ i j, A i j ∈ integralSubring} := by
      simp only [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
        isOpen_integralSubring.preimage (he i j)
    exact h1.inter (isOpen_integralSubring.preimage ((he 1 0).const_mul _))
  exact (h.preimage Units.continuous_val).inter (h.preimage Units.continuous_coe_inv)

variable [NeZero N]

/-- The rational matrices in `K₀(N)` are integral, of determinant `±1`, with lower left entry
divisible by `N`. -/
theorem exists_int_of_mem_levelGroup {γ : GL (Fin 2) ℚ}
    (hγ : Matrix.GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) γ ∈ levelGroup N) :
    ∃ A : Matrix (Fin 2) (Fin 2) ℤ, A.map (Int.cast : ℤ → ℚ) = γ ∧ (A.det = 1 ∨ A.det = -1) ∧
      (N : ℤ) ∣ A 1 0 := by
  obtain ⟨⟨h1, h2⟩, h3, -⟩ := hγ
  choose A hA using fun i j => exists_int_of_mem_integralSubring (h1 i j)
  choose B hB using fun i j => exists_int_of_mem_integralSubring (q := (γ⁻¹ : GL (Fin 2) ℚ) i j)
    (by
      have h := h3 i j
      rw [← map_inv] at h
      exact h)
  have hA' : (Matrix.of A).map (Int.cast : ℤ → ℚ) = γ := Matrix.ext hA
  have hB' : (Matrix.of B).map (Int.cast : ℤ → ℚ) = (γ⁻¹ : GL (Fin 2) ℚ) := Matrix.ext hB
  have hAB : Matrix.of A * Matrix.of B = 1 := by
    refine Matrix.map_injective (Int.cast_injective (α := ℚ)) ?_
    have h := (Int.castRingHom ℚ).mapMatrix.map_mul (Matrix.of A) (Matrix.of B)
    simp only [RingHom.mapMatrix_apply, Int.coe_castRingHom, hA', hB', Units.mul_inv] at h
    exact h.trans (Matrix.map_one _ Int.cast_zero Int.cast_one).symm
  refine ⟨Matrix.of A, hA', Int.eq_one_or_neg_one_of_mul_eq_one
    (by rw [← Matrix.det_mul, hAB, Matrix.det_one]), ?_⟩
  have h4 : algebraMap ℚ (FiniteAdeleRing ℤ ℚ) ((N : ℚ)⁻¹ * γ 1 0) ∈ integralSubring := by
    rw [map_mul]
    exact h2
  obtain ⟨c, hc⟩ := exists_int_of_mem_integralSubring h4
  refine ⟨c, Int.cast_injective (α := ℚ) ?_⟩
  rw [eq_inv_mul_iff_mul_eq₀ (mod_cast NeZero.ne N)] at hc
  push_cast
  rw [hc]
  exact hA 1 0

end ComplementaryLemmas
