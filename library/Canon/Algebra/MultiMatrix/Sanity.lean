import Canon.Algebra.MultiMatrix
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.RingTheory.SimpleModule.IsAlgClosed

/-!
# Tests for finite direct sums of matrix algebras

The dimension is the sum of the squares of the sizes; blocks of size one give the commutative
algebra `ℂ^m`, a block of size two does not commute; products and stars are blockwise, the star
of a block being the conjugate transpose, so the star is conjugate-linear.

These algebras are the source's: each sits in one matrix algebra as block diagonal matrices and
with the operator norm satisfies the C*-identity, a single block is the algebra of operators of a
Hilbert space of that dimension, every finite-dimensional semisimple complex algebra is one with
all sizes positive, each of them is semisimple, and blocks of size zero can be left out.
-/

namespace MultiMatrixSanity

open Matrix

variable {m : ℕ} {d : Fin m → ℕ}

/-- The dimension is `∑ (d i)²`. -/
theorem finrank : Module.finrank ℂ (MultiMatrixAlgebra d) = ∑ i, d i * d i := by
  rw [Module.finrank_pi_fintype]
  simp [Module.finrank_matrix]

/-- Two blocks of sizes `2` and `1` give dimension `5`. -/
theorem finrank_two_one : Module.finrank ℂ (MultiMatrixAlgebra ![2, 1]) = 5 := by
  rw [finrank]
  simp [Fin.sum_univ_two]

/-- Blocks of size one commute: the algebra is `ℂ^m`. -/
theorem mul_comm_of_ones (a b : MultiMatrixAlgebra (fun _ : Fin m => 1)) : a * b = b * a := by
  funext i
  ext j l
  simp only [Pi.mul_apply, Matrix.mul_apply, Fin.sum_univ_one]
  rw [Fin.fin_one_eq_zero j, Fin.fin_one_eq_zero l, mul_comm]

/-- A block of size zero is the zero algebra. -/
theorem subsingleton_of_zero : Subsingleton (MultiMatrixAlgebra (fun _ : Fin 1 => 0)) :=
  ⟨fun _ _ => funext fun _ => Matrix.ext fun j => j.elim0⟩

/-- A block of size one is not the zero algebra. -/
theorem nontrivial_of_one : Nontrivial (MultiMatrixAlgebra (fun _ : Fin 1 => 1)) :=
  ⟨0, 1, fun h => zero_ne_one (congrFun (congrFun (congrFun h 0) 0) 0)⟩

/-- A block of size two is not commutative. -/
theorem exists_mul_ne : ∃ a b : MultiMatrixAlgebra (fun _ : Fin 1 => 2), a * b ≠ b * a := by
  refine ⟨fun _ => !![0, 1; 0, 0], fun _ => !![0, 0; 1, 0], fun h => ?_⟩
  have := congrFun (congrFun (congrFun h 0) (0 : Fin 2)) (0 : Fin 2)
  simp at this

/-- The star is taken blockwise and is the conjugate transpose of each block. -/
theorem star_apply (a : MultiMatrixAlgebra d) (i : Fin m) (j l : Fin (d i)) :
    star a i j l = starRingEnd ℂ (a i l j) := rfl

/-- The star of `i · 1` is `-i · 1`. -/
theorem star_I_smul_one :
    star (Complex.I • (1 : MultiMatrixAlgebra d)) = (-Complex.I) • (1 : MultiMatrixAlgebra d) := by
  rw [star_smul, star_one, Complex.star_def, Complex.conj_I]

/-- The star reverses products. -/
theorem star_mul' (a b : MultiMatrixAlgebra d) : star (a * b) = star b * star a :=
  star_mul a b

/-- The block embedding: the algebra is a unital `*`-subalgebra of the matrices whose size is the
sum of the sizes, an element going to the block diagonal matrix of its blocks. -/
theorem exists_blockEmbedding :
    ∃ f : MultiMatrixAlgebra d →⋆ₐ[ℂ] Matrix (Fin (∑ i, d i)) (Fin (∑ i, d i)) ℂ,
      Function.Injective f ∧
        ∀ a, f a = reindex finSigmaFinEquiv finSigmaFinEquiv (blockDiagonal' a) := by
  let e := Matrix.reindexAlgEquiv ℂ ℂ (finSigmaFinEquiv (m := m) (n := d))
  refine ⟨{ toFun := fun a => e (blockDiagonal' a)
            map_one' := by rw [blockDiagonal'_one, map_one]
            map_mul' := fun a b => by
              rw [← map_mul, ← blockDiagonal'_mul]
              rfl
            map_zero' := by rw [blockDiagonal'_zero, map_zero]
            map_add' := fun a b => by rw [blockDiagonal'_add, map_add]
            commutes' := fun r => ?_
            map_star' := fun a => ?_ },
    fun a b h => blockDiagonal'_injective (e.injective h), fun a => rfl⟩
  · rw [Algebra.algebraMap_eq_smul_one, blockDiagonal'_smul, map_smul, blockDiagonal'_one, map_one,
      Algebra.algebraMap_eq_smul_one]
  · simp only [e, coe_reindexAlgEquiv, star_eq_conjTranspose, conjTranspose_reindex,
      blockDiagonal'_conjTranspose]
    rfl

open scoped Matrix.Norms.L2Operator in
/-- With the operator norm on each block and their maximum on the sum it is a C*-algebra. -/
theorem norm_star_mul_self (a : MultiMatrixAlgebra d) : ‖star a * a‖ = ‖a‖ * ‖a‖ :=
  CStarRing.norm_star_mul_self

/-- A single block of size `n` is the algebra of operators of the Hilbert space `ℂⁿ`, the star
being the adjoint. -/
theorem exists_single_block_equiv (n : ℕ) :
    Nonempty (MultiMatrixAlgebra (fun _ : Fin 1 => n) ≃⋆ₐ[ℂ]
      (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))) :=
  ⟨(StarAlgEquiv.ofBijective
    (Pi.evalStarAlgHom ℂ (fun _ : Fin 1 => Matrix (Fin n) (Fin n) ℂ) 0)
    ⟨fun a b h => funext fun i => by rw [Fin.fin_one_eq_zero i]; exact h,
      fun M => ⟨fun _ => M, rfl⟩⟩).trans Matrix.toEuclideanCLM⟩

/-- Every finite-dimensional semisimple complex algebra is one of these, with all sizes
positive. -/
theorem exists_algEquiv_of_isSemisimpleRing (A : Type) [Ring A] [Algebra ℂ A]
    [FiniteDimensional ℂ A] [IsSemisimpleRing A] :
    ∃ (k : ℕ) (n : Fin k → ℕ), (∀ i, 0 < n i) ∧ Nonempty (A ≃ₐ[ℂ] MultiMatrixAlgebra n) := by
  obtain ⟨k, n, hn, he⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed ℂ A
  exact ⟨k, n, fun i => Nat.pos_of_ne_zero (hn i).out, he⟩

/-- Conversely each of them is semisimple. -/
theorem isSemisimpleRing : IsSemisimpleRing (MultiMatrixAlgebra d) := inferInstance

/-- **Blocks of size zero are harmless**: leaving them out gives a `*`-isomorphic algebra all
whose sizes are positive. -/
theorem exists_positive_sizes :
    ∃ (k : ℕ) (n : Fin k → ℕ), (∀ i, 0 < n i) ∧
      Nonempty (MultiMatrixAlgebra d ≃⋆ₐ[ℂ] MultiMatrixAlgebra n) := by
  classical
  let ι := {i : Fin m // 0 < d i}
  let e := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, fun j => d (e j), fun j => (e j).2, ?_⟩
  let F : MultiMatrixAlgebra d →⋆ₐ[ℂ] MultiMatrixAlgebra (fun j => d (e j)) :=
    { toFun := fun a j => a (e j)
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl
      map_star' := fun _ => rfl }
  have hF : Function.Injective F := fun a b h => funext fun i => by
    rcases Nat.eq_zero_or_pos (d i) with hi | hi
    · exact Matrix.ext fun j => (Fin.cast hi j).elim0
    · obtain ⟨j, hj⟩ := e.surjective ⟨i, hi⟩
      have := congrFun h j
      rw [show i = (e j).1 from (congrArg Subtype.val hj).symm]
      exact this
  refine ⟨StarAlgEquiv.ofBijective F ⟨hF,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := F.toAlgHom.toLinearMap) ?_).1 hF⟩⟩
  rw [finrank, finrank, e.sum_comp (fun i : ι => d i * d i),
    ← Finset.sum_subtype (Finset.univ.filter fun i => 0 < d i) (by simp) fun i => d i * d i,
    Finset.sum_filter_of_ne fun i _ h => Nat.pos_of_ne_zero fun h0 => h (by simp [h0])]

end MultiMatrixSanity
